//! Mainnet maps each account's data as its own region (`virtual_address_space_adjustments`, active
//! since slot 473472000) and checks every access. Each case must end the same way on real `litesvm`.

use lean_svm_jit::crypto::murmur3_32;
use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Agave;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

/// A tiny sBPF v3 assembler.
#[derive(Default)]
struct Asm(Vec<u8>);

impl Asm {
    fn op(&mut self, opc: u8, dst: u8, src: u8, off: i16, imm: i32) {
        self.0.extend([opc, dst | (src << 4)]);
        self.0.extend(off.to_le_bytes());
        self.0.extend(imm.to_le_bytes());
    }
    /// `dst = src + imm`
    fn addr(&mut self, dst: u8, src: u8, imm: i32) {
        self.op(0xbf, dst, src, 0, 0);
        self.op(0x07, dst, 0, 0, imm);
    }
    fn syscall(&mut self, name: &str) {
        self.op(0x85, 0, 0, 0, murmur3_32(name.as_bytes()) as i32);
    }
    /// Return success and wrap the text in a minimal ELF.
    fn finish(mut self) -> Vec<u8> {
        self.op(0xb7, 0, 0, 0, 0);
        self.op(0x95, 0, 0, 0, 0);
        let text = self.0;
        let mut elf = vec![0u8; 120];
        elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        let mut put = |at: usize, v: u64, n: usize| elf[at..at + n].copy_from_slice(&v.to_le_bytes()[..n]);
        put(16, 3, 2); // ET_DYN
        put(18, 247, 2); // EM_BPF
        put(20, 1, 4);
        put(24, 0x1_0000_0000, 8); // entry
        put(32, 64, 8); // program header offset
        put(48, 3, 4); // sBPF v3
        put(52, 64, 2);
        put(54, 56, 2);
        put(56, 1, 2);
        put(64, 1, 4); // PT_LOAD
        put(68, 1, 4); // execute
        put(72, 120, 8);
        put(80, 0x1_0000_0000, 8);
        put(88, 0x1_0000_0000, 8);
        put(96, text.len() as u64, 8);
        put(104, text.len() as u64, 8);
        put(112, 8, 8);
        elf.extend(text);
        elf
    }
}

/// Three accounts with 64 zero bytes each. The program owns `OWN` and `READONLY`, not `FOREIGN`.
const OWN: i32 = 8;
const FOREIGN: i32 = 10408;
const READONLY: i32 = 20808;
/// Offsets inside an account's record.
const LAMPORTS: i32 = 72;
const DATA_LEN: i32 = 80;
const DATA: i32 = 88;
const END: i32 = DATA + 64;

const PROGRAM: [u8; 32] = [0xAA; 32];

macro_rules! run_on {
    ($svm:expr, $program:expr) => {{
        let mut svm = $svm;
        let payer = Keypair::new();
        let addr = Address::new_from_array;
        svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
        svm.add_program(addr(PROGRAM), $program).unwrap();
        for (key, owner) in [(1, PROGRAM), (2, [0xDD; 32]), (3, PROGRAM)] {
            let account = Account {
                lamports: 10_000_000,
                data: vec![0; 64],
                owner: addr(owner),
                executable: false,
                rent_epoch: u64::MAX,
            };
            svm.set_account(addr([key; 32]), account).unwrap();
        }
        let ix = Instruction {
            program_id: addr(PROGRAM),
            accounts: vec![
                AccountMeta::new(addr([1; 32]), false),
                AccountMeta::new(addr([2; 32]), false),
                AccountMeta::new_readonly(addr([3; 32]), false),
            ],
            data: vec![],
        };
        let msg = Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &svm.latest_blockhash());
        let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[&payer]).unwrap();
        match svm.send_transaction(tx) {
            Ok(m) => format!("Ok, {} CU", m.compute_units_consumed),
            Err(e) => format!("{:?}, {} CU", e.err, e.meta.compute_units_consumed),
        }
    }};
}

fn store(p: &mut Asm, at: i32, value: i32) {
    p.addr(2, 6, at);
    p.op(0x7a, 2, 0, 0, value);
}

fn load(p: &mut Asm, at: i32) {
    p.addr(2, 6, at);
    p.op(0x79, 3, 2, 0, 0);
}

fn memcpy(p: &mut Asm, to: i32, from: i32, len: i32) {
    p.addr(1, 6, to);
    p.addr(2, 6, from);
    p.op(0xb7, 3, 0, 0, len);
    p.syscall("sol_memcpy_");
}

fn memcmp(p: &mut Asm, a: i32, b: i32, len: i32) {
    p.addr(1, 6, a);
    p.addr(2, 6, b);
    p.op(0xb7, 3, 0, 0, len);
    p.addr(4, 10, -16);
    p.syscall("sol_memcmp_");
}

fn memset_zero(p: &mut Asm, at: i32, len: i32) {
    p.addr(1, 6, at);
    p.op(0xb7, 2, 0, 0, 0);
    p.op(0xb7, 3, 0, 0, len);
    p.syscall("sol_memset_");
}

/// A syscall that takes an address and a length.
fn slice(p: &mut Asm, name: &str, at: i32, len: i32) {
    p.addr(1, 6, at);
    p.op(0xb7, 2, 0, 0, len);
    p.syscall(name);
}

#[test]
fn account_data_is_its_own_region() {
    let cases: &[(&str, fn(&mut Asm))] = &[
        // these succeed on both
        ("own: write", |p| store(p, OWN + DATA, 5)),
        ("own: write past the end", |p| store(p, OWN + END, 5)),
        ("own: grow, then write there", |p| {
            store(p, OWN + DATA_LEN, 128);
            store(p, OWN + DATA + 100, 5);
        }),
        // these fail on mainnet
        ("foreign: write the value it already has", |p| store(p, FOREIGN + DATA, 0)),
        ("foreign: write, then undo", |p| {
            store(p, FOREIGN + DATA, 5);
            store(p, FOREIGN + DATA, 0);
        }),
        ("foreign: memcpy the same bytes", |p| memcpy(p, FOREIGN + DATA, OWN + DATA, 8)),
        ("foreign: write past the end", |p| store(p, FOREIGN + END, 0)),
        ("foreign: read past the end", |p| load(p, FOREIGN + END)),
        ("read-only: write the value it already has", |p| store(p, READONLY + DATA, 0)),
        ("read-only: memset to the same value", |p| memset_zero(p, READONLY + DATA, 8)),
        ("read-only: read past the end", |p| load(p, READONLY + END)),
        ("read-only: log past the end", |p| slice(p, "sol_log_", READONLY + DATA, 100)),
        ("own: read past the end", |p| load(p, OWN + END)),
        ("own: load across the end", |p| load(p, OWN + END - 4)),
        ("own: return data past the end", |p| slice(p, "sol_set_return_data", OWN + DATA, 100)),
        ("load across header and data", |p| load(p, OWN + DATA - 4)),
        ("memcpy across header and data", |p| memcpy(p, OWN + LAMPORTS, READONLY + LAMPORTS, 40)),
        ("memcmp across header and data", |p| memcmp(p, OWN + LAMPORTS, READONLY + LAMPORTS, 40)),
    ];
    let mut different = vec![];
    for (name, build) in cases {
        let mut p = Asm::default();
        p.op(0xbf, 6, 1, 0, 0); // r6 = input
        build(&mut p);
        let program = p.finish();
        let agave = run_on!(Agave::new(), &program);
        for mode in [JitMode::Eager, JitMode::OnTheFly] {
            let jit = run_on!(Jit::new().with_jit_mode(mode), &program);
            if jit != agave {
                different.push(format!("{name} ({mode:?})\n    agave: {agave}\n    jit:   {jit}"));
            }
        }
    }
    assert!(different.is_empty(), "{} runs differ:\n{}", different.len(), different.join("\n"));
}
