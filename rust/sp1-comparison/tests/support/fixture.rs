//! Pair a built-in export with its native reference.

macro_rules! fixture {
    ($name:ident, $stem:ident) => {
        #[allow(dead_code, unused_imports, unused_variables, unused_parens)]
        mod $name {
            use sp1_clean_comparison::generated as shared;
            include!(concat!(
                env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
                "/",
                stringify!($stem),
                ".rs"
            ));
            pub fn reference() -> serde_json::Value {
                serde_json::from_str(include_str!(concat!(
                    env!("CLEAN_ENSEMBLE_EXPORT_DIR"),
                    "/",
                    stringify!($stem),
                    ".reference.json"
                )))
                .unwrap()
            }
        }
    };
}

pub(crate) use fixture;
