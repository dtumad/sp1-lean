//! Clean component modules used by more than one installed assembly fixture.

#[cfg(feature = "assembly-export")]
extern crate alloc;

#[cfg(feature = "assembly-export")]
pub mod generated {
    include!(concat!(
        env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
        "/shared_assemblies.rs"
    ));
}
