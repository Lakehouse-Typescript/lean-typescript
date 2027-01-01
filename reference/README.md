# Reference checks

[Project overview](../README.md) · [Quick start](../README.md#quick-start) · [CLI](../README.md#command-line) · [Features](../FEATURES.md) · [Guide](../GUIDE.md)

The standalone checker follows the [Lean type system](https://lean-lang.org/doc/reference/latest/The-Type-System/), [universe rules](https://lean-lang.org/doc/reference/latest/The-Type-System/Universes/) and [tactic model](https://lean-lang.org/theorem_proving_in_lean4/Tactics/). The primitive signatures and natural number reductions use the [Lean 4.37.1 prelude](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/Prelude.lean) as a reference.

## Run locally

Use Node.js 20 or newer. The reference suite was exercised with Lean and Lake 4.37.1 on Linux x64. Install the tools with [Lean's setup guide](https://lean-lang.org/install/). With `lean` and `lake` on the command path, run the following from a checkout.

```sh
npm ci
npm run typecheck
npm test
npm run test:lean
npm run test:package
```

To select an existing toolchain, set both executable paths.

```sh
LEAN_BIN=/path/to/bin/lean LAKE_BIN=/path/to/bin/lake npm run test:lean
```

The reference suite checks the same [demo file](../examples/Proofs.lean) with both engines. It submits the arithmetic library inside a fresh namespace, compares 32 evaluation results and checks nine invalid examples individually. It also exercises compiler-only imports and tactics, diagnostic ranges, warning policy, cancellation, output limits and Lake.

The package check packs a tarball, installs it offline into a temporary consumer, compiles a strict TypeScript client and runs the installed CLI. All checks run locally.
