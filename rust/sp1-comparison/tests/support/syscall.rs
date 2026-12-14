use crate::export_support::Ledger;

/// The mprotect feature inserts a trap code into each raw Syscall message.
pub fn normalize_supervisor_syscalls(entries: &mut Ledger) {
    for (channel, _, message) in entries {
        if channel == "SP1Syscall" {
            assert_eq!(
                message.len(),
                if cfg!(feature = "mprotect") { 10 } else { 9 }
            );
            if cfg!(feature = "mprotect") {
                assert_eq!(
                    message.remove(3),
                    0,
                    "supervisor trap code must be zero, even on padding"
                );
            }
        }
    }
}
