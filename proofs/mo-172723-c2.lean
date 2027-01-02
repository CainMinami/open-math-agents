import OMAStatements.S_mo_172723_c2
import Mathlib

-- Problem: mo-172723-c2: cube score at most 1 by AM-GM; signed permutations attain 1
-- Upstream: statements/mo-172723-c2.lean (declaration OMA.S_mo_172723_c2.main)
-- Credit: @taka12167
namespace OMA.P_mo_172723_c2
open Matrix

theorem term_le {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : O.transpose * O = 1)
    (s : Fin n → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) : |∏ i, (O *ᵥ s) i| ≤ 1 := by
  set y := O *ᵥ s with hy
  have hss : s ⬝ᵥ s = n := by
    simp only [dotProduct]
    have : ∀ j, s j * s j = 1 := fun j => by rcases hs j with h | h <;> rw [h] <;> norm_num
    simp [this]
  have hyy : ∑ i, y i ^ 2 = n := by
    have e : ∑ i, y i ^ 2 = y ⬝ᵥ y := by simp [dotProduct, sq]
    rw [e, hy, dotProduct_mulVec, ← vecMul_transpose, ← hss]
    rw [vecMul_vecMul, hO, vecMul_one]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have amgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
    (fun _ => 1 / (n : ℝ)) (fun i => y i ^ 2) (fun i _ => by positivity)
    (by simp [Finset.card_univ]; field_simp) (fun i _ => sq_nonneg _)
  rw [Real.finsetProd_rpow _ _ (fun i _ => sq_nonneg _)] at amgm
  have hsum : ∑ i, 1 / (n : ℝ) * y i ^ 2 = 1 := by
    rw [← Finset.mul_sum, hyy]; field_simp
  rw [hsum] at amgm
  have hP : ∏ i, y i ^ 2 ≤ 1 := by
    by_contra h
    push Not at h
    have := Real.one_lt_rpow h (by positivity : (0 : ℝ) < 1 / n)
    linarith
  rw [Finset.prod_pow] at hP
  have h2 : |∏ i, y i| ^ 2 ≤ 1 := by rw [sq_abs]; exact hP
  nlinarith [abs_nonneg (∏ i, y i)]

end OMA.P_mo_172723_c2

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_172723_c2.main := by
  refine ⟨fun n O hO => ?_, fun n σ ε hε => ?_⟩
  · unfold OMA.S_mo_172723_c2.cubeScore
    rw [div_le_one (by positivity)]
    calc ∑ x : Fin n → Bool, |∏ i, (O *ᵥ fun j => if x j then 1 else -1) i|
        ≤ ∑ _x : Fin n → Bool, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          exact OMA.P_mo_172723_c2.term_le O hO _ (fun j => by split_ifs <;> simp)
      _ = 2 ^ n := by simp
  · unfold OMA.S_mo_172723_c2.cubeScore
    have hterm : ∀ x : Fin n → Bool,
        |∏ i, ((Matrix.of fun i j => if σ i = j then ε i else 0) *ᵥ
          fun j => if x j then (1 : ℝ) else -1) i| = 1 := by
      intro x
      rw [Finset.abs_prod]
      apply Finset.prod_eq_one
      intro i _
      simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [abs_mul]
      have h1 : |ε i| = 1 := by rcases hε i with h | h <;> rw [h] <;> norm_num
      have h2 : |(if x (σ i) then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
      rw [h1, h2, one_mul]
    simp only [hterm]
    simp
