import OMAStatements.S_oeis_a299741_c2

open Polynomial OMA.S_oeis_a299741_c2

private def entry (j k : ℕ) : ℤ :=
  if k ≤ j then triangle (2 * k) (j - k) else 0

private lemma step (j k : ℕ) :
    entry (j+2) (k+1) = entry (j+1) k + entry (j+1) (k+1) * 2 - entry j (k+1) := by
  unfold entry
  rw [Nat.mul_succ]
  by_cases h : k < j
  · simp only [if_pos (show k+1 ≤ j+2 by omega), if_pos (show k ≤ j+1 by omega),
      if_pos (show k+1 ≤ j+1 by omega), if_pos (show k+1 ≤ j by omega)]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
    rw [show j+2-(k+1) = r+2 by omega, show j+1-k = r+2 by omega,
        show j+1-(k+1) = r+1 by omega, show j-(k+1) = r by omega]
    have pascal (d s : ℕ) : triangle (d+1) (s+1) = triangle d (s+1) + triangle (d+1) s := by rw [triangle]
    rw [pascal (2*k+1) (r+1), pascal (2*k) (r+1), pascal (2*k+1) r]
    ring
  · by_cases e : j = k
    · subst j
      rw [show k+2-(k+1) = 1 by omega, show k+1-k = 1 by omega]
      simp [triangle, show k+1 ≤ k+2 by omega]
      ring
    · by_cases f : k = j+1
      · subst k
        simp [triangle, Nat.mul_succ]
      · simp [show ¬ k+1 ≤ j+2 by omega, show ¬ k ≤ j+1 by omega,
          show ¬ k+1 ≤ j+1 by omega, show ¬ k+1 ≤ j by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a299741_c2.main := by
  constructor
  · intro i j
    induction j using Nat.twoStepInduction with
    | zero => simp [a, p]
    | one => simp [a, p]
    | more j ih ih' =>
      rw [a, p, eval_sub, eval_mul, eval_add, eval_X, eval_C, ih, ih']
      ring
  · change ∀ j k, (p j).coeff k = entry j k
    intro j
    induction j using Nat.twoStepInduction with
    | zero =>
      intro k
      cases k <;> simp [p, entry, triangle]
    | one =>
      rintro (_ | _ | k) <;> simp [p, entry, triangle, coeff_X]
    | more j ih ih' =>
      intro k
      rw [p, mul_add, coeff_sub, coeff_add, coeff_mul_C, ih', ih]
      cases k with
      | zero => simp [entry, triangle]
      | succ k => rw [coeff_mul_X, ih', step]
