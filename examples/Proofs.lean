import Init

namespace Workshop

def twice {α : Type} (f : α → α) (x : α) : α := f (f x)

def triangular (n : Nat) : Nat :=
  @Nat.rec (fun _ : Nat => Nat) 0 (fun k sum => sum + (k + 1)) n

theorem twice_succ (n : Nat) : twice Nat.succ n = n + 2 := by
  rfl

section
variable {P Q : Prop}

theorem swap (h : P ∧ Q) : Q ∧ P := by
  constructor
  · exact h.2
  · exact h.1

theorem swap_iff : P ∧ Q ↔ Q ∧ P := by
  constructor
  · intro h
    exact swap h
  · intro h
    exact swap h

theorem swap_or (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq

end

theorem transport {α : Type} (P : α → Prop) (x y : α) (h : x = y) (hx : P x) : P y := by
  rw [← h]
  exact hx

theorem carry_witness (P Q : Nat → Prop) (h : ∃ n : Nat, P n ∧ Q n) : ∃ n : Nat, Q n := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, hn.2⟩

theorem zero_plus (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

example (n : Nat) : (0 + n) * 1 = n := by simp
example (n m : Nat) : n + m = m + n := by rw [Nat.add_comm]
example : 7 * 6 = 42 ∧ 2 ^ 10 > 1000 := by decide

#eval twice (fun n : Nat => n + 3) 36
#eval triangular 10
#eval 2 ^ 100

end Workshop
