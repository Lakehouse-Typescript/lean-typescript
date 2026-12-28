# Lean TypeScript — Check Lean 4 proofs in Node.js and browsers

Check theorems, inspect goals and evaluate expressions with a standalone TypeScript implementation of a Lean 4 subset. An optional Node.js adapter runs the official compiler for complete Lean projects.

Node.js 20+ · [Quick start](#quick-start) · [Features](https://github.com/Lakehouse-Typescript/lean-typescript/blob/main/FEATURES.md) · [Guide](https://github.com/Lakehouse-Typescript/lean-typescript/blob/main/GUIDE.md) · [Ecosystem](https://github.com/Lakehouse-Typescript/lakehouse-ecosystem-docs) · [Apache 2.0](LICENSE)

<a id="try-it-locally"></a>

## Quick start

From this checkout, run the [proof examples](examples/Proofs.lean) and [interactive session](examples/interactive.mjs).

```sh
npm ci
npm run demo
```

The demo checks 12 declarations. It evaluates three expressions, including the sum of the first ten positive integers (`55`) and the exact value of 2¹⁰⁰. The interactive session proves one proposition two ways.

## Guides

[Check a theorem](GUIDE.md#check-a-theorem) · [Explore proof goals](GUIDE.md#explore-a-proof) · [CLI options](GUIDE.md#command-line) · [Official compiler](GUIDE.md#use-the-official-compiler) · [Reference checks](reference/README.md)
