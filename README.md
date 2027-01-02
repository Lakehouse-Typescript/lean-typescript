# Lean TypeScript - Explore Lean 4 tactics and check proof steps

Step through a Lean 4 proof and see which goals remain after each tactic. The TypeScript checker handles a subset of Lean 4 in Node.js and browsers. For full projects, the optional Node.js adapter runs the official Lean compiler.

Node.js 20+ · [Quick start](#quick-start) · [Install from source](#install-from-source) · [CLI](#command-line) · [Features](https://github.com/Lakehouse-Typescript/lean-typescript/blob/main/FEATURES.md) · [Guide](https://github.com/Lakehouse-Typescript/lean-typescript/blob/main/GUIDE.md) · [Ecosystem](https://github.com/Lakehouse-Typescript/lakehouse-ecosystem-docs) · [Apache 2.0](LICENSE)

<a id="try-it-locally"></a>

## Quick start

From the repository root, run the [proof examples](examples/Proofs.lean) and the [interactive session](examples/interactive.mjs).

```sh
npm ci
npm run demo
```

The checker evaluates three expressions. You’ll see `42`, the sum of the first ten positive integers (`55`) and the exact value of 2¹⁰⁰, then `Checked 12 declarations`.

The interactive session proves `P ∧ Q → Q ∧ P` two ways. Watch how `constructor` splits the proof into two goals, `Q` and `P`, before the session prints the proof term.

## Command line

After `npm run build`, use `node dist/cli.js --help` for options or `node dist/cli.js --version` to check the version. The installed command is `lean-ts`.

Run `node dist/cli.js --eval "6 * 7"` to get `42`. Run `node dist/cli.js --check "6 * 7"` to see the expression’s type.

## Install from source

### Run the local CLI

After `npm install` and `npm run build` in the repository root, use these commands to see the options and version for `lean-ts`.

```sh
npm run --silent cli -- --help
npm run --silent cli -- --version
```

### Test the npm archive

Pack the checkout and install the archive in a temporary project. The final command prints the version of `lean-ts` from that project.

```sh
npm install
app=$(mktemp -d)
npm pack --silent --pack-destination "$app"
npm --prefix "$app" install "$app"/*.tgz
"$app/node_modules/.bin/lean-ts" --version
```

## Guides

[Check a theorem](GUIDE.md#check-a-theorem) · [Explore proof goals](GUIDE.md#explore-a-proof) · [CLI options](GUIDE.md#command-line) · [Official compiler](GUIDE.md#use-the-official-compiler) · [Reference checks](reference/README.md)
