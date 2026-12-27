# Lean TypeScript

Check proofs, inspect goals and evaluate expressions in a standalone TypeScript implementation of a [Lean 4](https://lean-lang.org/) subset. The core runs in Node.js and modern browsers with zero runtime dependencies. An optional Node.js adapter runs the official compiler for complete Lean projects.

[Check a theorem](#check-a-theorem) · [Command line](#command-line) · [Language and API](FEATURES.md) · [Proofs](examples/Proofs.lean) · [Interactive session](examples/interactive.mjs) · [Reference checks](reference/README.md)

## Try it locally

Use Node.js 20 or newer. From the checkout, run the following commands.

```sh
npm ci
npm run demo
```

The [demo](examples/Proofs.lean) checks 12 declarations and computes 42, the sum of the first ten positive integers, and the exact value of 2¹⁰⁰. The interactive example then proves the same proposition two ways.

## Check a theorem

The two `exact` steps use opposite projections of the same hypothesis.
Read the result of `#eval` separately from the theorem diagnostics.

```ts
import { Lean } from "lean-typescript";

const lean = new Lean();
const result = lean.check(`
  theorem swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
    constructor
    · exact h.2
    · exact h.1

  def square (n : Nat) := n * n
  #eval square 12
`);

console.log(result.ok, result.output); // true, ["144"]
console.log(lean.infer("square"));     // Nat → Nat
console.log(lean.evaluate("square 9")); // 81
```

Reuse one `Lean` instance for a notebook or editor session. A successful submission
keeps its declarations available, so the calls to `infer` and `evaluate` above can
refer to `square`. For independent exercises, import `check` from `lean-typescript`
and call `check(source)` for each submission. Every diagnostic includes a one-based
line and column.

Use parentheses to group nested comparisons and equivalences, just as in Lean 4. For example, `#check True ↔ (True ↔ False)` prints `True ↔ (True ↔ False) : Prop`. The grouping stays visible in the output.

## Explore a proof

```ts
import { Lean } from "lean-typescript";

const start = new Lean().proof("∀ (P Q : Prop), P ∧ Q → Q ∧ P");
const introduced = start.step("intro P Q h");
const split = introduced.step("constructor");

console.log(split.goals.map(goal => goal.target)); // ["Q", "P"]
console.log(split.goals[0].observation);

const proof = split.step("exact h.2").step("exact h.1");
console.log(proof.done, proof.term);

const alternative = introduced.step("exact ⟨h.2, h.1⟩");
console.log(alternative.done); // true
```

Each step returns a fresh snapshot. Keep an earlier snapshot to try another tactic. The kernel checks the assembled proof term against the original statement before reporting completion.

## Command line

After `npm run build`, run the CLI directly.

```sh
node dist/cli.js examples/Proofs.lean
node dist/cli.js --eval '2 ^ 100'
node dist/cli.js --check 'fun (n : Nat) => n + 1'
printf '%s\n' 'example : 6 * 7 = 42 := by rfl' | node dist/cli.js --json -
```

Run `npm pack` to create a local package. In a consuming project, run `npm install /path/to/lean-typescript-0.1.0.tgz`. The installed command is `npx lean-ts`.

## Use the official compiler

Use the native checker for the [supported language](FEATURES.md). For imports, Mathlib, macros, custom inductive types and other Lean features, install [Lean 4 and Lake](https://lean-lang.org/install/) and run trusted source with the compiler adapter.

```ts
import { checkWithLean, checkFileWithLean } from "lean-typescript/node";

const result = await checkWithLean(`
  import Std
  #eval [1, 2, 3].map (· + 1)
  example (a b : Nat) : a + b = b + a := by omega
`);
console.log(result.ok, result.output); // true, ["[2, 3, 4]"]

const project = await checkFileWithLean("Main.lean", { lake: true });
console.log(project.diagnostics);
```

```sh
node dist/cli.js --lean examples/Proofs.lean
node dist/cli.js --lake --json Main.lean
```

The adapter starts a local process with your account's permissions. Use trusted files and project dependencies. It treats Lean's `hasSorry` diagnostic as an error. Compiler success is relative to the file's imports and declared axioms. For an audit, use `#print axioms` and the [Lean proof validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

## Development

```sh
npm run typecheck
npm test
npm run test:package
npm run test:lean
```

The last command uses a local Lean installation. See [reference checks](reference/README.md) for the toolchain and test details. The implementation is released under the [Apache 2.0 license](LICENSE).
