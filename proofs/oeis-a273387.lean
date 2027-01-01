import OMAStatements.S_oeis_a273387

open OMA.S_oeis_a273387 PowerSeries Finset

lemma alive (n : ℕ) (hn : 3 ≤ n) : ∀ x y, state n (x,y) := by
  have h1 : ∀ x y, state 1 (x,y) ↔ ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0) := by
    simp [state, rule, nbrs]
    grind
  have h2 : ∀ x y, state 2 (x,y) ↔ x < -1 ∨ x > 1 ∨ y < -1 ∨ y > 1 ∨ x = 0 ∧ y = 0 := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  have h3 : ∀ x y, state 3 (x,y) := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  induction n, hn using Nat.le_induction with
  | base => exact h3
  | succ n _ ih =>
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)

lemma value (n : ℕ) (hn : 3 ≤ n) : a n = 8 * (1+n:ℤ) := by
  simp (disch := omega) [a, alive]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a273387.main := by
  have v : a 0 = 4 ∧ a 1 = 12 ∧ a 2 = 32 := by decide +kernel
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  · rintro (_|_|_|n) <;> simp (disch := omega) [value] <;> grind
  · rintro (_|_|_|_|_|n) <;> (try qify) <;> simp (disch := omega) [value] <;> grind
  · rw [show ((1-X)^2 : ℚ⟦X⟧) = (1-X)*(1-X) by ring,
      show (4*(1+X+3*X^2-5*X^3+2*X^4) : ℚ⟦X⟧) = 4+4*X+12*X^2-20*X^3+8*X^4 by ring]
    ext (_|_|_|_|_|n) <;> simp (disch := omega) [A, v, value, coeff_X, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
