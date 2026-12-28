#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
asset_dir=target/example
build_wasm() {
    filename=$1
    shift
    mkdir -p "$asset_dir"
    cargo build --locked --profile wasm-release --target wasm32-unknown-unknown -p stratalith-wasm --example web_editor --features theme "$@"
    cp target/wasm32-unknown-unknown/wasm-release/examples/web_editor.wasm "$asset_dir/$filename"
}
case "${1:-}" in
    --test)
        asset_dir=target/example-test
        build_wasm stratalith.wasm
        build_wasm stratalith-sync.wasm --features sync
        cargo build --locked --profile wasm-release --target wasm32-unknown-unknown -p stratalith-wasm --lib
        cp target/wasm32-unknown-unknown/wasm-release/stratalith_wasm.wasm "$asset_dir/stratalith-commonmark.wasm"
        cp examples/web/test/contracts.html "$asset_dir/contracts.html"
        set -- examples/web/test/contracts.ts
        ;;
    --sync)
        asset_dir=target/example-sync
        build_wasm stratalith.wasm --features sync
        set --
        ;;
    '') build_wasm stratalith.wasm ;;
    *) echo "Usage: $0 [--sync|--test]" >&2; exit 2 ;;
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
' "$asset_dir" packages/stratalith/browser/src/*.ts examples/web/*.ts "$@"
cp examples/web/index.html "$asset_dir/"
