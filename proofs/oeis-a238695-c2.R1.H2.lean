import OMAReductions.R_oeis_a238695_c2_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark
-- Uniform geometric majorant for a reciprocal-factorial tail:
-- n! / k! <= (1/2)^(k-n) for k >= n >= 1 by induction on k (each step
-- divides by k+1 >= 2), and the geometric series sums to at most 2.

theorem OMA.solution : OMA.R_oeis_a238695_c2_R1.H2 := by
  intro n m hn hnm
  have hterm : ∀ k : ℕ, n ≤ k →
      (n.factorial : ℝ) / (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (k - n) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [div_self (show (n.factorial : ℝ) ≠ 0 by positivity)]
    | succ k hk ih =>
      have hk1 : (2 : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : 2 ≤ k + 1)
      have hpos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have heq : (n.factorial : ℝ) / ((k + 1).factorial : ℝ)
          = ((n.factorial : ℝ) / (k.factorial : ℝ)) / (k + 1 : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      rw [heq]
      have h2 : ((n.factorial : ℝ) / (k.factorial : ℝ)) / (k + 1 : ℝ)
          ≤ ((1 / 2 : ℝ) ^ (k - n)) / 2 := by
        exact div_le_div₀ (by positivity) ih (by norm_num) hk1
      refine h2.trans_eq ?_
      rw [show k + 1 - n = (k - n) + 1 by omega, pow_succ]
      ring
  have hsum : (n.factorial : ℝ) * (∑ k ∈ Finset.Ico n m, (1 / (k.factorial : ℝ)))
      = ∑ k ∈ Finset.Ico n m, (n.factorial : ℝ) / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_one_div]
  rw [hsum, Finset.sum_Ico_eq_sum_range]
  calc ∑ i ∈ Finset.range (m - n), (n.factorial : ℝ) / ((n + i).factorial : ℝ)
      ≤ ∑ i ∈ Finset.range (m - n), (1 / 2 : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have := hterm (n + i) (by omega)
        rwa [show n + i - n = i by omega] at this
    _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have h : (0 : ℝ) ≤ (1 / 2) ^ (m - n) := by positivity
        have heq : ((1 / 2 : ℝ) ^ (m - n) - 1) / (1 / 2 - 1)
            = 2 * (1 - (1 / 2) ^ (m - n)) := by ring
        rw [heq]; linarith
