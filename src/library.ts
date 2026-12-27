// Load these through the same declaration checker as user proofs. The
// reference suite also submits this source to Lean's own kernel.
export const arithmetic = `
theorem Nat.add_zero (n : Nat) : n + 0 = n := by rfl

theorem Nat.add_succ (n m : Nat) : n + Nat.succ m = Nat.succ (n + m) := by rfl

theorem Nat.zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem Nat.succ_add (n m : Nat) : Nat.succ n + m = Nat.succ (n + m) := by
  induction m with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem Nat.add_comm (n m : Nat) : n + m = m + n := by
  induction m with
  | zero => exact Eq.symm (Nat.zero_add n)
  | succ k ih => exact Eq.trans (congrArg Nat.succ ih) (Eq.symm (Nat.succ_add k n))

theorem Nat.add_assoc (n m k : Nat) : (n + m) + k = n + (m + k) := by
  induction k with
  | zero => rfl
  | succ j ih => exact congrArg Nat.succ ih

theorem Nat.mul_zero (n : Nat) : n * 0 = 0 := by rfl

theorem Nat.mul_succ (n m : Nat) : n * Nat.succ m = n * m + n := by rfl

theorem Nat.zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem Nat.one_mul (n : Nat) : 1 * n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem Nat.mul_one (n : Nat) : n * 1 = n := Nat.zero_add n
`;
