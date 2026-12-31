#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
# Keep checkout and toolchain paths out of Wasm panic locations.
if [ -z "${RUSTFLAGS:-}${CARGO_ENCODED_RUSTFLAGS:-}" ]; then
    separator=$(printf '\037')
    export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$(pwd -P)=.${separator}--remap-path-prefix=$(rustc --print sysroot)=/rust"
fi
asset_dir=target/example
build_wasm() {
    filename=$1
    shift
    mkdir -p "$asset_dir"
    cargo build --frozen --profile wasm-release --target wasm32-unknown-unknown --manifest-path examples/web/wasm/Cargo.toml "$@"
    cp examples/target/wasm32-unknown-unknown/wasm-release/web_editor.wasm "$asset_dir/$filename"
}
case "${1:-}" in
    --test)
        asset_dir=target/example-test
        build_wasm stratalith.wasm
        cargo build --frozen --profile wasm-release --target wasm32-unknown-unknown -p stratalith-wasm --lib
        cp target/wasm32-unknown-unknown/wasm-release/stratalith_wasm.wasm "$asset_dir/stratalith-commonmark.wasm"
        cp examples/web/test/contracts.html "$asset_dir/contracts.html"
        set -- examples/web/test/contracts.ts
        ;;
    --cloudflare)
        asset_dir=target/cloudflare-public
        build_wasm stratalith.wasm
        cp examples/cloudflare/_headers "$asset_dir/"
        # Vite handles the TypeScript entry and CSS for the Cloudflare build.
        sed -e 's/<html lang="en">/<html lang="en" data-cloud>/' \
            -e 's|./examples/web/main.js|/web/main.ts|' \
            -e 's|./history.css|/web/history.css|' \
            -e 's|./studio.css|/web/studio.css|;s|./mark.svg|/web/mark.svg|g;s|./headland.svg|/web/headland.svg|' \
            examples/web/index.html > examples/cloudflare/index.html
        exit 0
        ;;
    --sync)
        asset_dir=target/example-sync
        build_wasm stratalith.wasm
        set --
        ;;
    '') build_wasm stratalith.wasm ;;
    *) echo "Usage: $0 [--sync|--test|--cloudflare]" >&2; exit 2 ;;
esac
node --input-type=module -e '
    import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
    import { stripTypeScriptTypes } from "node:module";
    import { dirname } from "node:path";
    const [assetDir, ...files] = process.argv.slice(1);
    for (const file of files) {
        const source = readFileSync(file, "utf8");
        const output = assetDir + "/" + file.replace(/\.ts$/, ".js");
        mkdirSync(dirname(output), { recursive: true });
        writeFileSync(output, stripTypeScriptTypes(source));
    }
' "$asset_dir" browser/src/*.ts examples/web/*.ts "$@"
cp examples/web/index.html examples/web/*.css examples/web/*.svg "$asset_dir/"
