# Language and API

[Project overview](README.md) · [Quick start](README.md#quick-start) · [CLI](README.md#command-line) · [Guide](GUIDE.md)

[Standalone language](#standalone-language) · [Proofs](#proofs) · [TypeScript API](#typescript-api) · [Official compiler](#official-compiler)

## Standalone language

The TypeScript checker implements a focused fragment of Lean 4. This table describes its scope. The [compiler adapter](#official-compiler) serves projects that use the full language and libraries.

| Area | Supported forms |
| --- | --- |
| Source | Unicode identifiers, dotted names, line comments, nested block comments, `import Init` |
| Environment | `def`, `abbrev`, `theorem`, `example`, `variable`, `section`, `namespace`, `end` |
| Queries | `#check`, `#reduce`, `#eval` for closed natural numbers and booleans, `#print` for declarations |
| Types | `Prop`, `Type`, numerical `Type u` and `Sort u`, dependent functions, explicit and implicit binders |
| Terms | Application, `@f`, type annotations, `fun` and `λ`, local `let` and `have`, `if`, projections, anonymous constructors, `by` blocks |
| Logic | `True`, `False`, `¬`, `∧`, `∨`, `→`, `↔`, `∀`, `∃`, `=`, `≠`, introduction and elimination rules, `congrArg` |
| Natural numbers | Decimal literals, successor, `Nat.rec`, `+`, `-`, `*`, `/`, `%`, `^`, `<`, `≤`, `>`, `≥` |
| Booleans | `true`, `false`, `!`, `&&`, `||`, `==`, `!=`, `decide` for supported comparisons and propositions |

The parser accepts ASCII `->`, `<->`, `/\`, `\/`, `forall`, `<=` and `>=`. Supply binder types in declarations and quantifiers. Lambda parameters can take their types from the expected function type. The elaborator uses first-order matching to infer implicit arguments from the target and explicit arguments. Use `@f` to pass them directly.

The natural number implementation uses `bigint`. Subtraction saturates at zero. Division by zero yields zero, and the remainder on division by zero is the dividend. Large open arithmetic expressions stay compact. Recursion over a numeral uses iterative evaluation.

## Proofs

The kernel checks dependent function formation, application and abstraction. It tracks variables by identity and computes universe levels, with impredicative quantification into `Prop`. Conversion includes alpha, beta, definition unfolding, local definitions, function eta, proof irrelevance and computation on the supported primitives. Theorems stay opaque in conversion.

The trusted base consists of the TypeScript kernel, the primitive rules in the prelude and their reductions. Eleven arithmetic lemmas are ordinary Lean declarations checked when the standalone environment initializes. The checker expects complete proofs, reports placeholders such as `sorry` and `admit`, and reserves custom axioms for the official compiler.

| Tactics | Action |
| --- | --- |
| `intro`, `intros`, `have`, `change` | Introduce binders and local facts, or choose a definitionally equal target |
| `exact`, `apply`, `assumption` | Supply a term, generate premises or use a hypothesis |
| `constructor`, `left`, `right`, `exists` | Build conjunctions, equivalences, disjunctions and existential proofs |
| `cases`, `rcases`, `induction` | Split logical constructors or naturals and build natural number induction proofs |
| `rfl`, `symm`, `rw` | Check reflexivity, reverse a relation or transport a proof along an equality |
| `simp`, `simp only` | Rewrite by supplied equalities, with standard zero and one rules in ordinary `simp` |
| `trivial`, `contradiction`, `exfalso`, `decide` | Use local evidence, derive a contradiction or construct evidence for a decidable proposition |
| `·`, `<;>`, `all_goals` | Focus a goal or run a tactic across the generated goals |

Separate tactics with newlines or semicolons. Use `cases h with` and `induction n with` for labeled branches. The standalone `rcases` accepts a pair pattern or two alternatives. Rewriting supports forward and reverse equality lists and first-order lemma instantiation. The built-in simplifier uses `Nat.zero_add`, `Nat.add_zero`, `Nat.zero_mul`, `Nat.mul_zero`, `Nat.one_mul` and `Nat.mul_one`. Each rewrite constructs an equality transport term.

## TypeScript API

The root export uses standard JavaScript APIs. Import types such as `CheckResult`, `Diagnostic`, `ProofGoal` and `ProofState` from `lean-typescript`.

| Call | Result |
| --- | --- |
| `check(source, options?)` | Checks one submission in a fresh environment |
| `new Lean({ maxSteps })` | Creates an environment. The default budget is 250,000 kernel steps per command or interactive step |
| `lean.check(source)` | Returns `{ ok, declarations, output, diagnostics }` and commits declarations on success |
| `lean.infer(expr)` | Returns the inferred type as text |
| `lean.evaluate(expr)` | Type checks and normalizes a term, returning display text |
| `lean.isDefEq(a, b)` | Checks type compatibility and definitional equality |
| `lean.proof(statement)` | Starts a proof in the current environment |
| `state.step(tactics)` | Produces a new snapshot with `goals`, `done` and `term` |

Submission results include successfully checked declarations and query output even when another command fails. The next submission sees the last fully successful environment. A proof snapshot retains the declarations available when it started.

Each goal includes `hypotheses`, `target` and a formatted `observation`. On completion, `term` contains a human-readable rendering with implicit arguments elided. Use the original source for compiler verification. Expression and proof calls throw `LeanError` for invalid input. Source checking collects diagnostics. Lines and Unicode columns start at one.

## Official compiler

Import `checkWithLean(source, options?)` and `checkFileWithLean(file, options?)` from `lean-typescript/node`. Both return a promise of `{ ok, exitCode, output, diagnostics }`. Lean's information messages populate `output`. Warnings and errors include source positions and compiler message kinds where available.

| Option | Behavior |
| --- | --- |
| `lean` | Compiler path, defaulting to `LEAN_BIN` or `lean` |
| `lake` | Set to `true` for `lake env lean`, or provide a Lake executable path. The default executable is `LAKE_BIN` or `lake` |
| `cwd` | Working directory and base for relative file names |
| `warningsAsErrors` | Elevates warnings in the returned diagnostics. The compiler always treats `hasSorry` as an error |
| `timeoutMs`, `maxOutputBytes` | Defaults of 30 seconds and 8 MiB of combined output |
| `signal` | An `AbortSignal` for cancellation |

Use trusted source in compiler mode. Process launch failures, resource limits and cancellation reject the promise. The CLI returns exit code 0 on success, 1 for rejected source and 2 for invocation or process errors.
