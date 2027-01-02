import OMAReductions.R_oeis_a242433_R1
import Mathlib

/-!
The Pell partial products decrease and stay nonnegative, so they converge.
-/

open Filter Topology

theorem OMA.solution : OMA.R_oeis_a242433_R1.H1 := by
  have hfac : ∀ k : ℕ, 0 ≤ 1 - 1 / (2 : ℝ) ^ (2 * k + 1) ∧
      1 - 1 / (2 : ℝ) ^ (2 * k + 1) ≤ 1 := by
    intro k
    have h1 : (1 : ℝ) ≤ 2 ^ (2 * k + 1) := one_le_pow₀ (by norm_num)
    have h2 : 0 < (1 : ℝ) / 2 ^ (2 * k + 1) := by positivity
    have h3 : (1 : ℝ) / 2 ^ (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h1
    constructor <;> linarith
  have hnn : ∀ N : ℕ, 0 ≤ ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1)) :=
    fun N => Finset.prod_nonneg fun k _ => (hfac k).1
  have hanti : Antitone
      (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1))) := by
    apply antitone_nat_of_succ_le
    intro N
    simp only [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (hnn N) (hfac N).2
  have hbdd : BddBelow (Set.range
      (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1)))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact hnn N
  exact ⟨_, (tendsto_atTop_ciInf hanti hbdd).const_sub 1⟩
