import { test } from "node:test";
import assert from "node:assert/strict";
import { Lean, LeanError, check } from "lean-typescript";

test("sorts, impredicative propositions and dependent functions", () => {
  const l = new Lean();
  for (const [term, type] of [
    ["Prop", "Type"],
    ["Sort 0", "Type"],
    ["Type", "Type 1"],
    ["Sort 5", "Type 5"],
    ["∀ (A : Type 3) (x : A), x = x", "Prop"],
    ["∀ A : Type, A → A", "Type 1"],
    ["fun (α : Type) (x : α) => x", "∀ (α : Type), α → α"],
    [
      "fun (P : Nat → Prop) (x : Nat) (h : P x) => h",
      "∀ (P : Nat → Prop), ∀ (x : Nat), P x → P x",
    ],
    ["4 = 4", "Prop"],
    ["4 != 4", "Bool"],
    ["4 ≠ 4", "Prop"],
  ])
    assert.equal(l.infer(term), type, term);
  assert.equal(check("def bad : Type 1 := Nat").ok, false);
  assert.equal(check("def bad : Type := Type").ok, false);
  assert.equal(check("theorem number : Nat := 2").ok, false);
});

test("alpha, beta, delta, zeta, eta and iota conversion", () => {
  const l = new Lean();
  assert.ok(
    l.check(`
    def double (x : Nat) := x + x
    def polyId {α : Type} (x : α) := x
    def sum (n : Nat) := @Nat.rec (fun _ : Nat => Nat) 0 (fun i total => total + i + 1) n
  `).ok,
  );
  for (const [a, b] of [
    ["fun (x : Nat) => x", "fun (y : Nat) => y"],
    ["(fun x : Nat => x + 1) 8", "9"],
    ["double 7", "14"],
    ["let y := 3; y * y", "9"],
    ["fun n : Nat => Nat.succ n", "Nat.succ"],
    ["sum 10", "55"],
    ["polyId true", "true"],
    ["@polyId Nat 7", "7"],
    ["(fun (x : Nat) => fun (y : Nat) => x) 1 2", "1"],
    ["(fun (x : Nat) => fun (x : Nat) => x) 1 2", "2"],
    ["∀ (x : Nat), x = x", "∀ (y : Nat), y = y"],
    ["(fun x : Nat => x + 0)", "fun n : Nat => n"],
  ])
    assert.ok(l.isDefEq(a, b), a + " = " + b);
  assert.equal(l.isDefEq("Nat", "Bool"), false);
  assert.equal(l.isDefEq("Prop", "Type"), false);
  assert.equal(l.isDefEq("fun x : Nat => x", "fun x : Nat => 0"), false);
  assert.equal(l.isDefEq("fun x : Nat => 0 + x", "fun x : Nat => x"), false);
});

test("proof irrelevance compares inhabitants of the same proposition", () => {
  assert.equal(
    check("example (P : Prop) (p q : P) : p = q := by rfl").ok,
    true,
  );
  for (const bad of [
    "example (P Q : Prop) : P = Q := by rfl",
    "example (x y : Nat) : x = y := by rfl",
    "example (P Q : Prop) (p : P) (q : Q) : p = q := by rfl",
    "example (P Q : Prop) (p : P) : Q := p",
    "example : True = False := by rfl",
  ])
    assert.equal(check(bad).ok, false, bad);
});

test("natural operations stay exact and use Lean's zero conventions", () => {
  const l = new Lean();
  for (const [expr, value] of [
    [
      "123456789123456789 * 123456789123456789",
      (123456789123456789n ** 2n).toString(),
    ],
    ["2 ^ 3 ^ 2", "512"],
    ["17 - 20", "0"],
    ["17 / 0", "0"],
    ["17 % 0", "17"],
    ["1 + 8 / 3 * 4", "9"],
    ["10 - 3 - 2", "5"],
    ["(0 ^ 0 : Nat)", "1"],
    ["if 2 < 3 then 5 else 9", "5"],
    ["if 3 = 4 then 5 else 9", "9"],
    ["true || false && false", "true"],
    ["false && false == false", "false"],
    ["2 == 2 && 3 == 3", "true"],
    ["!2 == 3", "true"],
    ["!(2 == 3)", "true"],
    ["2!=2", "false"],
    ["decide (2 < 3 ∧ 2 ^ 4 ≠ 15)", "true"],
    ["decide (3 ≥ 5)", "false"],
  ])
    assert.equal(l.evaluate(expr), value, expr);
  assert.throws(() => l.evaluate("2 ^ 100000000"), /size limit/);
});

test("definitional equality agrees with closed natural calculations", () => {
  const l = new Lean();
  for (let x = 0; x <= 8; x++)
    for (let y = 0; y <= 8; y++) {
      for (const [op, v] of [
        ["+", x + y],
        ["-", Math.max(0, x - y)],
        ["*", x * y],
        ["/", y ? Math.floor(x / y) : 0],
        ["%", y ? x % y : x],
      ]) {
        assert.ok(l.isDefEq(x + op + y, String(v)), x + op + y);
      }
    }
});

test("dependent application checks every domain and catches bad implicit arguments", () => {
  const l = new Lean();
  assert.ok(l.check("def copy {α : Type} (x : α) : α := x").ok);
  assert.equal(l.evaluate("copy (fun x : Nat => x) 3"), "3");
  for (const term of [
    "@copy Nat true",
    "copy",
    "Nat.succ true",
    "4 3",
    "(true : Nat)",
    "fun (h : 0) => h",
    "fun (x : Type) => x x",
  ]) {
    if (term === "copy") assert.match(l.infer(term), /α/);
    else assert.throws(() => l.infer(term), LeanError, term);
  }
});

test("budget limits are local to each command", () => {
  assert.throws(() => new Lean({ maxSteps: 0 }), RangeError);
  assert.throws(() => new Lean({ maxSteps: NaN }), RangeError);
  const lean = new Lean({ maxSteps: 40 });
  const r = lean.check("#eval (fun x : Nat => x + x) (5 * 8)\n#eval 7");
  assert.equal(r.ok, false);
  assert.match(r.diagnostics[0].message, /step limit/);
  assert.deepEqual(r.output, ["7"]);
});

test("large natural recursors run iteratively, with a per-step budget", () => {
  const l = new Lean();
  assert.ok(
    l.check(
      "def total (n : Nat) := @Nat.rec (fun _ : Nat => Nat) 0 (fun i acc => acc + (i+1)) n",
    ).ok,
  );
  assert.equal(l.evaluate("total 5000"), "12502500");
  assert.throws(() => l.evaluate("total 999999999"), /step limit/);
  assert.equal(
    l.evaluate("fun n : Nat => n + 10000"),
    "fun (n : Nat) => n + 10000",
  );
});
