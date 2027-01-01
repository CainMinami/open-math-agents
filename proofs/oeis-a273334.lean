import OMAStatements.S_oeis_a273334
-- Credit: @yongukpark

open OMA.S_oeis_a273334 PowerSeries Finset

lemma alive (n : ℕ) (hn : 3 ≤ n) : ∀ x y, state n (x,y) ↔ ¬ (x = 0 ∧ y = 0) := by
  have h1 : ∀ x y, state 1 (x,y) ↔ ¬ (x = 0 ∧ (y = 1 ∨ y = -1) ∨ (x = 1 ∨ x = -1) ∧ y = 0 ∨ x = 0 ∧ y = 0) := by
    simp [state, rule, nbrs]
    grind
  have h2 : ∀ x y, state 2 (x,y) ↔ x < -1 ∨ x > 1 ∨ y < -1 ∨ y > 1 ∨ x = 0 ∧ y = 0 := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  have h3 : ∀ x y, state 3 (x,y) ↔ ¬ (x = 0 ∧ y = 0) := by
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)
  induction n, hn using Nat.le_induction with
  | base => exact h3
  | succ n _ ih =>
    intro x y; rw [state]; simp [rule, nbrs]
    grind (splits := 16)

lemma value (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = 4*n*(1+n) := by
  have h (x y : ℕ) :
      (if state n ((x:ℤ)-n,(y:ℤ)-n) then (1:ℚ) else 0) =
        1 - if x=n then (if y=n then 1 else 0) else 0 := by
    by_cases hx : x=n <;> by_cases hy : y=n <;> simp [alive n hn, sub_eq_zero, hx, hy]
  unfold a
  push_cast
  simp (disch := omega) [h, sum_sub_distrib, sum_ite_irrel, if_pos]
  ring

set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273334.main := by
  have v : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 17 := by decide +kernel
  rw [A, eq_mul_inv_iff_mul_eq (by simp)]
  have t := value
  generalize a = f at v t ⊢
  and_intros
  · exact fun n hn => t n hn
  · intro n hn
    obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6, by omega⟩
    qify
    simp (disch := omega) [t]
    ring
  · ring_nf
    ext (_|_|_|_|_|_|n) <;>
      simp (disch := omega) [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C, t, v] <;> ring
