import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_5_R2

/-!
The counter cannot stay bounded. In fact it reaches k by time k(k+4),
irrespective of the nonnegative initial values. While the counter stays
fixed, the other variable plus one at least doubles at every step.
-/

namespace CounterGrowth

theorem lower (a b : ℕ → ℕ)
    (ha : ∀ i, a (i+1) = if 10 * 2 ^ a i - 1 ≤ b i then a i + 1 else a i)
    (hb : ∀ i, b (i+1) = if 10 * 2 ^ a i - 1 ≤ b i then b i - (10 * 2 ^ a i - 1)
      else 3 * b i + a i + 5) (k n : ℕ) (hn : k * (k+4) ≤ n) : k ≤ a n := by
  have mono : Monotone a := monotone_nat_of_le_succ fun i => by
    rw [ha i]
    split <;> omega
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    let t := k * (k+4)
    have htime : t + (k+4) + 1 ≤ n := by unfold t; nlinarith
    by_contra! h
    have stay (j : ℕ) (hj : j ≤ k+4) :
        a (t+j) = k ∧ b (t+j) < 10 * 2^k - 1 := by
      have lo : k ≤ a (t+j) := ih _ (Nat.le_add_right _ _)
      have hi := mono (show t+j+1 ≤ n by omega)
      have e : a (t+j) = k := by have := mono (show t+j ≤ n by omega); omega
      rw [ha, e] at hi
      exact ⟨e, by split at hi <;> omega⟩
    have grows (j : ℕ) (hj : j ≤ k+4) : 2^j ≤ b (t+j) + 1 := by
      induction j with
      | zero => simp
      | succ j ihj =>
        obtain ⟨e,lt⟩ := stay j (by omega)
        have := ihj (by omega)
        rw [← Nat.add_assoc, hb, e, if_neg (not_le.mpr lt), pow_succ]
        omega
    have low := grows (k+4) le_rfl
    have high := (stay (k+4) le_rfl).2
    rw [pow_add] at low
    norm_num at low
    omega

end CounterGrowth

theorem OMA.solution : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_5_R2.H1 := by
  rintro a b f rfl _ _ ha hb h
  exact False.elim ((h 140).not_ge (CounterGrowth.lower a b ha hb 10 140 (by decide)))

