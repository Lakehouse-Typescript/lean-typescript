import { test } from "node:test";
import assert from "node:assert/strict";
import { Lean, LeanError, check } from "lean-typescript";

function accepts(source) {
  const r = check(source);
  assert.deepEqual(
    r.diagnostics,
    [],
    source + "\n" + JSON.stringify(r.diagnostics),
  );
}

test("proof snapshots branch, expose goals and validate the assembled proof", () => {
  const l = new Lean();
  const claim = "∀ (P Q : Prop), P ∧ Q → Q ∧ P";
  const root = l.proof(claim);
  const intro = root.step("intro P Q h");
  const pair = intro.step("constructor");
  assert.deepEqual(
    pair.goals.map((g) => g.target),
    ["Q", "P"],
  );
  assert.equal(pair.goals[0].observation, "P : Prop\nQ : Prop\nh : P ∧ Q\n⊢ Q");
  assert.deepEqual(pair.goals[0].hypotheses.at(-1), {
    name: "h",
    type: "P ∧ Q",
  });
  assert.equal(pair.term, null);
  assert.throws(() => pair.step("exact h.1"), /Type mismatch/);
  assert.throws(() => pair.step("assumption"), LeanError);
  const done = pair.step("exact h.2").step("exact h.1");
  assert.ok(done.done);
  assert.match(done.term, /And.intro/);
  assert.deepEqual(done.goals, []);
  assert.throws(() => done.step("rfl"), /No goals/);
  assert.equal(pair.goals.length, 2);
  assert.ok(intro.step("exact ⟨h.2, h.1⟩").done);
  assert.equal(root.done, false);
  accepts("example : " + claim + " := " + done.term);
});

test("proofs keep their original declaration environment", () => {
  const l = new Lean();
  const before = l.proof("True");
  assert.ok(l.check("theorem later : True := by trivial").ok);
  assert.throws(() => before.step("exact later"), /Unknown identifier/);
  assert.ok(l.proof("True").step("exact later").done);
  assert.ok(before.step("trivial").done);
});

test("proof terms and tactics for logic and negation", () => {
  accepts(`
    theorem identity (P : Prop) : P → P := fun x => x
    theorem compose (P Q R : Prop) (f : P → Q) (g : Q → R) : P → R :=
      fun p => g (f p)
    example (P Q : Prop) : (P → Q) → P → Q := by
      intro f p
      apply f
      assumption
    example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by apply And.intro <;> assumption
    example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
      constructor
      all_goals assumption
    example (P Q R : Prop) (p : P) (q : Q) (r : R) : P ∧ Q ∧ R := ⟨p, q, r⟩
    example (P Q R : Prop) (t : P ∧ Q ∧ R) : R := t.2.2
    example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
      rcases h with ⟨p, q⟩
      constructor <;> assumption
    example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
      rcases h with hp | hq
      · right
        exact hp
      · left
        exact hq
    example (P Q : Prop) (f : P ↔ Q) (hp : P) : Q := f.mp hp
    example (P Q : Prop) (f : P ↔ Q) : Q ↔ P := by symm; exact f
    example (P : Prop) : P ↔ P := by constructor <;> (intro h; exact h)
    example (P : Prop) (h : P) : ¬¬P := by intro hn; contradiction
    example (P Q : Prop) (p : P) (n : ¬P) : Q := by exfalso; exact n p
    example (P : Prop) (h : False) : P := by cases h
    example (P : Prop) (h : False) : P := False.elim h
    example (P : Prop) (p : P) : P := by
      have copy : P := by exact p
      exact copy
  `);
});

test("dependent witnesses, functions, transport, and equality operations", () => {
  accepts(`
    example (A : Type) (P : A → Prop) (x : A) (hx : P x) : ∃ w : A, P w := by
      exists x
      exact hx
    example (n : Nat) : ∃ w : Nat, w = n := ⟨n, rfl⟩
    example (P : Nat → Prop) (h : ∃ n : Nat, P n) : ∃ m : Nat, P m := by
      cases h with
      | intro w hw => exact Exists.intro w hw
    example (A : Type) (x y : A) (h : x = y) : y = x := by symm; assumption
    example (A : Type) (x y : A) (h : x = y) : y = x := h.symm
    example (a b c : Nat) (h : a = b) (g : b = c) : a = c := Eq.trans h g
    example (a b c : Nat) (h : a = b) (g : b = c) : a = c := by rw [h, g]
    example (a b : Nat) (h : a = b) : a + a = b + b := by rw [h]
    example (a b : Nat) (h : a = b) (P : Nat → Prop) (ha : P a) : P b := by rw [← h]; exact ha
    example (a b : Nat) (h : a = b) : Nat.succ a = Nat.succ b := congrArg Nat.succ h
    example (x : Nat) : x + 0 = x := by change x = x; rfl
    example (x : Nat) : 0 + x = x := by simp only [Nat.zero_add]
    example (a b c : Nat) : a + (b + c) = (a + b) + c := by rw [← Nat.add_assoc]
    example (x y : Nat) : x + y = y + x := by exact Nat.add_comm x y
  `);
});

test("induction constructs a recursor and protects the induction hypothesis", () => {
  const l = new Lean();
  const proof = l
    .proof("∀ n : Nat, 0 + n = n")
    .step("intro n")
    .step("induction n");
  assert.equal(proof.goals.length, 2);
  assert.equal(proof.goals[0].target, "0 + 0 = 0");
  assert.match(proof.goals[1].observation, /ih : 0 \+ n1 = n1/);
  const step = proof.step("rfl");
  assert.throws(() => step.step("exact ih"), /Type mismatch/);
  assert.ok(step.step("exact congrArg Nat.succ ih").done);
  accepts(
    "example (n : Nat) : n = n := by\n  cases n with\n  | zero => rfl\n  | succ k => rfl",
  );
  assert.equal(
    check(
      "example (n : Nat) : n = 0 := by induction n with | zero => rfl | succ k ih => exact ih",
    ).ok,
    false,
  );
});

test("closed decisions generate checkable evidence for both truth values", () => {
  const atoms = [
    ["True", true],
    ["False", false],
    ["true = false", false],
    ["1 < 2", true],
    ["4 ≤ 3", false],
    ["10 ≠ 2", true],
  ];
  for (const [a, x] of atoms)
    for (const [b, y] of atoms) {
      for (const [op, value] of [
        ["∧", x && y],
        ["∨", x || y],
        ["→", !x || y],
        ["↔", x === y],
      ]) {
        const expression = "(" + a + ") " + op + " (" + b + ")";
        const r = check("example : " + expression + " := by decide");
        assert.equal(r.ok, value, expression + JSON.stringify(r.diagnostics));
        if (!value) accepts("example : ¬(" + expression + ") := by decide");
      }
    }
});

test("false goals, incomplete branches and invalid tactics fail", () => {
  for (const s of [
    "example (p q : Prop) (h : p) : p ∧ q := by constructor; exact h",
    "example (p q : Prop) (h : p) : p ∧ q := by constructor; exact h; exact h",
    "example (p q : Prop) (h : p) : p ∧ q := by constructor; · exact h; exact h",
    "example (a b : Nat) : a = b := by exact rfl",
    "example (p : Prop) : p := by intro h",
    "example (p : Prop) : p := by apply id",
    "example (p : Prop) : p := by change True; trivial",
    "example (x y : Nat) (h : x = y) : 1 = 2 := by rw [h]",
    "example (x y : Nat) (h : x = y) : 1 = 2 := by simp [h]",
    "example (x : Nat) : x = 0 := by decide",
    "example (p : Prop) : p → False := by intro h; contradiction",
    "example (p q : Prop) (h : p ∨ q) : p := by cases h with | inl a => exact a",
    "example : False := by left",
    "example : False := by constructor",
    "example : False := by have h : False := h; exact h",
    "example (p : Prop) (h : p) : p := by exact h; sorry",
    "example : 2 = 3 := by rfl",
    "example : 2 = 3 := by exact Eq.trans (Eq.refl 2) (Eq.refl 3)",
  ])
    assert.equal(check(s).ok, false, s);
});
