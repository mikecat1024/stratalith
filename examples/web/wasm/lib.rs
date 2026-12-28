#[cfg(target_arch = "wasm32")]
#[unsafe(no_mangle)]
extern "C" fn initialize_markdown() {
    #[cfg(feature = "theme")]
    stratalith_wasm::configure_styles(stratalith_example_markdown::styles)
        .expect("register the demo's extension styles");
    stratalith_wasm::configure_markdown(stratalith_example_markdown::dialect())
        .expect("register the demo's Markdown extensions");
}

#[cfg(target_arch = "wasm32")]
#[unsafe(no_mangle)]
extern "C" fn preview_block() -> bool {
    stratalith_wasm::convert(|bytes| {
        let input = std::str::from_utf8(bytes).map_err(|error| error.to_string())?;
        let (id, source) = input.split_once('\0').ok_or("Missing preview source")?;
        Ok(stratalith_example_markdown::preview(id, source).into_bytes())
    })
}
