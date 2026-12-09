//! One private byte selects A or B. The guest writes that byte to the public-values
//! descriptor and declares its SHA-256 digest through the eight SP1 COMMIT calls.

#![no_std]
#![no_main]

use core::arch::{asm, global_asm};
use core::panic::PanicInfo;
use core::ptr::{read_volatile, write_volatile};

global_asm!(
    r#"
.section .text.start,"ax",@progbits
.globl _start
_start:
  lui sp, 0x76000
  tail guest
"#
);

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

unsafe fn syscall(id: usize, x: usize, y: usize, n: usize) {
    asm!("ecall", inlateout("t0") id => _, inlateout("a0") x => _,
         inlateout("a1") y => _, inlateout("a2") n => _, options(nostack));
}

// SHA-256 of A and B in the little-endian words accepted by COMMIT.
const DIGESTS: [[u32; 8]; 2] = [
    [
        0xd0ea9a55, 0x79d56482, 0x7109395d, 0xab05dd8c, 0xe87295d4, 0x9055e54f, 0x881af3ee,
        0xfddf8fa0,
    ],
    [
        0xe5707edf, 0xf4441502, 0xe6be4b83, 0x89379e4a, 0xe84bbcfe, 0x62df7014, 0xdb6dad9c,
        0x5c0a3203,
    ],
];

#[no_mangle]
pub unsafe extern "C" fn guest() -> ! {
    let input = 0x120000 as *const u8;
    let output = 0x120010 as *mut u8;
    syscall(0xf1, input as usize, 1, 0);
    let choice = (read_volatile(input) != 0) as usize;
    write_volatile(output, b'A' + choice as u8);
    syscall(2, 13, output as usize, 1);
    for (i, word) in DIGESTS[choice].iter().enumerate() {
        syscall(0x10, i, *word as usize, 0);
    }
    // The stock shutdown sequence publishes the empty deferred-proof digest too.
    for i in 0..8 {
        syscall(0x1a, i, 0, 0);
    }
    syscall(0, 0, 0, 0);
    loop {}
}
