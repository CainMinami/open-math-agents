import OMAReductions.R_oeis_a127081_R2_H2_R1
import Mathlib

open scoped RealInnerProductSpace
open Submodule Finset

set_option maxHeartbeats 420000 in
theorem OMA.solution : OMA.R_oeis_a127081_R2_H2_R1.H2 := by
  intro n k v u hv sep hu nn many
  let t (i : Fin k) := ⟪u,v i⟫
  let x (i : Fin k) := v i - t i • u
  let K := (ℝ ∙ u)ᗮ
  have uu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have ortho (i) : x i ∈ K := by
    rw [show K = (ℝ ∙ u)ᗮ from rfl,mem_orthogonal_singleton_iff_inner_right]
    simp [x,inner_sub_right,real_inner_smul_right,t,hu]
  let L : EuclideanSpace ℝ (Fin (n+1)) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun y i => ⟪x i,y⟫
      map_add' := fun y z => by ext i; simp [inner_add_right]
      map_smul' := fun a y => by ext i; simp [real_inner_smul_right] }
  let P := Matrix.gram ℝ x
  have rk : P.rank ≤ n := by
    have spanSub : span ℝ (Set.range P.col) ≤ K.map L := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨x j,ortho j,rfl⟩
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have un : u ≠ 0 := by intro e; simp [e] at hu
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (finrank_mono spanSub).trans ((finrank_map_le _ _).trans
      (finrank_orthogonal_span_singleton (n := n) un).le)
  have formula (i j) : P i j = ⟪v i,v j⟫ - t i*t j := by
    simp only [P,Matrix.gram_apply,x,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,uu,real_inner_comm (v i) u,t]
    ring
  have diag (i) : 4 - P i i = (t i)^2 := by
    rw [formula,real_inner_self_eq_norm_sq,hv]
    ring
  refine ⟨P,Matrix.posSemidef_gram ℝ x,rk,fun i => by nlinarith [diag i],
    many.trans (card_le_card ?_),?_⟩
  · intro i hi
    have h : t i = 0 := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have := diag i
    rw [h] at this
    linarith
  · intro i j ij
    have h := sep i j ij
    have g : 0 ≤ t i * t j := mul_nonneg (nn i) (nn j)
    rw [diag,diag,← mul_pow,formula]
    exact ⟨by linarith, pow_le_pow_left₀ g (by linarith) 2⟩

