//! On WebAssembly, the module's constructors exported by name
//! (`__wasm_call_ctors`), which `web/fixpt.js` calls once after
//! instantiating it, as a WASI reactor's `_initialize` would: Rust's
//! `cdylib` for wasm32-wasip1 exports no `_initialize` of its own.
fn main() {
    if std::env::var("CARGO_CFG_TARGET_FAMILY").is_ok_and(|f| f == "wasm") {
        println!("cargo::rustc-link-arg-cdylib=--export=__wasm_call_ctors");
    }
}
