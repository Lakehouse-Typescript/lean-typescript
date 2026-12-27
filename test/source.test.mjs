import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { Lean, LeanError, check } from "lean-typescript";

test("complete proof file, namespaces and values", () => {
  const l = new Lean();
  const r = l.check(
    readFileSync(new URL("../examples/Proofs.lean", import.meta.url), "utf8"),
  );
  assert.deepEqual(r.diagnostics, []);
  assert.equal(r.ok, true);
  assert.equal(r.declarations.length, 12);
  assert.equal(r.declarations[0].name, "Workshop.twice");
  assert.deepEqual(r.output, ["42", "55", String(2n ** 100n)]);
  assert.equal(l.evaluate("Workshop.triangular 6"), "21");
  assert.throws(() => l.infer("triangular"), LeanError);
  assert.ok(
    l.check("example (p q : Prop) (h : p ∧ q) : q ∧ p := Workshop.swap h").ok,
  );
});

test("a failed submission rolls back the whole batch and collects separate errors", () => {
  const l = new Lean();
  assert.ok(l.check("def seed := 10").ok);
  const r = l.check(
    "def temporary := seed + 1\nexample : 1 = 0 := by rfl\n#eval temporary\n#check missing",
  );
  assert.equal(r.ok, false);
  assert.deepEqual(
    r.diagnostics.map((d) => d.line),
    [2, 4],
  );
  assert.deepEqual(r.output, ["11"]);
  assert.equal(l.evaluate("seed"), "10");
  assert.throws(() => l.infer("temporary"), /Unknown identifier/);
  assert.ok(l.check("def temporary := 3").ok);
  assert.equal(l.check("def temporary := 5").ok, false);
  assert.equal(l.evaluate("temporary"), "3");
});

test("nested comments, Unicode, ASCII arrows and source locations", () => {
  const r = check(`/- outer /- nested -/ end -/
    -- comment
    theorem ident (P : Prop) : P -> P := fun h => h
    #check ident
    #reduce (fun (α : Type) (x : α) => x) Nat 42
    #print ident`);
  assert.ok(r.ok);
  assert.equal(r.output[0], "ident : ∀ (P : Prop), P → P");
  assert.equal(r.output[1], "42");
  assert.match(r.output[2], /^theorem ident .* := fun /);
  assert.ok(check("example : True /\\ True := by constructor <;> trivial").ok);
  assert.ok(check("example : True \\/ False := by left; trivial").ok);
  const broken = check("/- 𐐀 -/ #check missing").diagnostics[0];
  assert.equal(broken.column, 16);
  assert.deepEqual(check("\n  /- unclosed").diagnostics[0], {
    line: 2,
    column: 3,
    severity: "error",
    message: "Unclosed block comment",
  });
  assert.equal(check("#check x\n💡").diagnostics[0].line, 2);
});

test("comparisons and equivalences follow Lean's explicit grouping rules", () => {
  for (const source of [
    "#check True ↔ True ↔ True",
    "#check True <-> True ↔ True",
    "#check 1 = 2 = True",
    "#check 1 <= 2 = True",
    "#check true == true != false",
  ]) {
    const result = check(source);
    assert.equal(result.ok, false, source);
    assert.match(result.diagnostics[0].message, /parentheses/);
  }
  const expressions = [
    "(1 = 2) = True",
    "True ↔ (True ↔ False)",
    "(True ↔ True) ↔ False",
  ];
  for (const expression of expressions) {
    assert.deepEqual(check("#check " + expression).output, [
      expression + " : Prop",
    ]);
  }
});

test("function types retain parentheses around nested domains", () => {
  let type = "Nat → Nat";
  for (let i = 0; i < 24; i++) type = "(" + type + ") → Nat";
  assert.deepEqual(check("#check " + type).output, [type + " : Type"]);
});

test("section variables are scoped, generalized transitively and kept out of proof-only assumptions", () => {
  const l = new Lean();
  const r = l.check(`
    namespace A
    section Example
    variable {α : Type} (x : α) (unused : Nat)
    theorem reflX : x = x := rfl
    end Example
    namespace B
    theorem reuse (n : Nat) : n = n := reflX n
    end B
    end A
  `);
  assert.deepEqual(r.diagnostics, []);
  assert.equal(l.infer("A.reflX"), "∀ {α : Type}, ∀ (x : α), x = x");
  assert.ok(l.check("example : 3 = 3 := A.B.reuse 3").ok);
  assert.equal(
    check("variable (h : False)\ntheorem bad : False := h").ok,
    false,
  );
  assert.equal(check("section S\nend T").ok, false);
  assert.equal(check("end").ok, false);
});

test("unsupported declarations, trailing tokens, and holes produce diagnostics", () => {
  for (const source of [
    "axiom hole : False",
    "def circular := circular",
    "theorem loop : False := loop",
    "def Nat := 0",
    "def Nat.add_comm := 0",
    "def missing : Nat :=",
    "example : True := by sorry",
    "example : False := sorry",
    "example : False := by admit",
    "example : False := _",
    "example : False := by",
    "example : False := sorryAx False true",
    "theorem bad : False := (by sorry : False)",
    "example : True := by rfl",
    "example : True := by trivial; exact True.intro",
    "example : False := by exact (by sorry)",
    "example : False := by exact unknown",
    "example : True := True.intro garbage",
    "import Mathlib",
    "#eval (1+2",
    "#check 2 )",
    "#eval True",
    "#check λ x => x",
    "def foo : Nat := true",
    "#other 4",
  ]) {
    const r = check(source);
    assert.equal(r.ok, false, source);
    assert.ok(r.diagnostics[0].message.length > 0, source);
    assert.ok(r.diagnostics[0].line >= 1 && r.diagnostics[0].column >= 1);
  }
});
