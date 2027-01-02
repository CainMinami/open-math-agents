import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1
import Mathlib

-- Proof of wp-hodge-conjecture.R2.H3.R3.H1.R1.H2.R1.H3
-- Explicit weighted front-2-face chain operator proving the Alexander-Whitney
-- boundary commutation identity for a closed rational cochain L on X.

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1.H3 := by
  intro N n r V X U F P hFX hPU L hL a b u hu
  let front2 : C(BarySimplex 2, BarySimplex (r + 2)) :=
    ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (r + 3))),
      _root_.stdSimplex.continuous_map _⟩
  let backR1 : C(BarySimplex (r + 1), BarySimplex (r + 2)) :=
    ⟨_root_.stdSimplex.map (fun i : Fin (r + 2) => (⟨1 + i.val, by omega⟩ : Fin (r + 3))),
      _root_.stdSimplex.continuous_map _⟩
  let rearR : C(BarySimplex r, BarySimplex (r + 2)) :=
    ⟨_root_.stdSimplex.map (fun i : Fin (r + 1) => (⟨2 + i.val, by omega⟩ : Fin (r + 3))),
      _root_.stdSimplex.continuous_map _⟩
  let vMap : Chain (r + 2) (HSpace N) →ₗ[ℚ] Chain 2 (HSpace 1) :=
    Finsupp.linearCombination ℚ (fun σ : Simplex (r + 2) (HSpace N) =>
      L (Finsupp.single (F.comp (σ.comp rearR)) 1) • Finsupp.single (P.comp (σ.comp front2)) (1 : ℚ))
  let T : Chain (r + 1) (HSpace N) →ₗ[ℚ] Chain 1 (HSpace 1) :=
    Finsupp.linearCombination ℚ (fun s : Simplex (r + 1) (HSpace N) =>
      L (Finsupp.single (F.comp (s.comp b)) 1) • Finsupp.single (P.comp (s.comp a)) (1 : ℚ))
  have hsingle_eq : ∀ σ : Simplex (r + 2) (HSpace N), (∀ x, σ x ∈ V) →
      boundary 1 (vMap (Finsupp.single σ 1)) = T (boundary (r + 1) (Finsupp.single σ 1)) := by
    intro σ hσ
    have hf0a : (simplexFace σ 0).comp a = simplexFace (σ.comp front2) 0 := by
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, front2, a, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
      congr 1
    have hf0b : (simplexFace σ 0).comp b = σ.comp rearR := by
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, rearR, b, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
      congr 2; funext i; apply Fin.ext; simp; omega
    have hf1a : (simplexFace σ 1).comp a = simplexFace (σ.comp front2) 1 := by
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, front2, a, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
      congr 2; funext i; apply Fin.ext; fin_cases i <;> simp [Fin.succAbove]
    have hf1b : (simplexFace σ 1).comp b = σ.comp rearR := by
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, rearR, b, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
      congr 2; funext i; apply Fin.ext; simp [Fin.succAbove]; omega
    have hfja : ∀ j : Fin (r + 1),
        (simplexFace σ j.succ.succ).comp a = simplexFace (σ.comp front2) 2 := by
      intro j
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, front2, a, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
      congr 2; funext i; apply Fin.ext
      fin_cases i
      · simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
          apply_ite Fin.val, Fin.zero_eta, Fin.val_zero]
        rw [if_pos (by omega), if_pos (by decide)]
      · simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
          apply_ite Fin.val, Fin.mk_one, Fin.val_one]
        rw [if_pos (by omega), if_pos (by decide)]
    have hfjb : ∀ j : Fin (r + 1),
        (simplexFace σ j.succ.succ).comp b = simplexFace (σ.comp backR1) j.succ := by
      intro j
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, backR1, b, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
      congr 2; funext i; apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
        apply_ite Fin.val]
      split_ifs <;> omega
    have hback0 : simplexFace (σ.comp backR1) 0 = σ.comp rearR := by
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, backR1, rearR, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        _root_.stdSimplex.map_comp_apply]
      congr 2; funext i; apply Fin.ext; simp; omega
    have hbd_zero : L (boundary r (Finsupp.single (F.comp (σ.comp backR1)) 1)) = 0 := by
      apply hL
      intro s hs t
      by_cases h0 : s = F.comp (σ.comp backR1)
      · rw [h0]; exact hFX (hσ (backR1 t))
      · exfalso; exact hs (Finsupp.single_eq_of_ne h0)
    have hsum_rel :
        (∑ j : Fin (r + 1), (-1 : ℚ) ^ (j.val + 2) *
          L (Finsupp.single (F.comp (simplexFace (σ.comp backR1) j.succ)) 1)) =
        L (Finsupp.single (F.comp (σ.comp rearR)) 1) := by
      have hexp :
          boundary r (Finsupp.single (F.comp (σ.comp backR1)) 1) =
            ∑ k : Fin (r + 2),
              ((-1 : ℚ) ^ k.val) • Finsupp.single (F.comp (simplexFace (σ.comp backR1) k)) (1 : ℚ) := by
        simp only [boundary, Finsupp.linearCombination_single, one_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcomp_face : simplexFace (F.comp (σ.comp backR1)) k =
            F.comp (simplexFace (σ.comp backR1) k) := rfl
        rw [hcomp_face, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hexp, map_sum, Fin.sum_univ_succ] at hbd_zero
      simp only [map_smul, smul_eq_mul, Fin.val_zero, pow_zero, one_mul, hback0,
        Fin.val_succ] at hbd_zero
      have hneg :
          (∑ j : Fin (r + 1), (-1 : ℚ) ^ (j.val + 2) *
            L (Finsupp.single (F.comp (simplexFace (σ.comp backR1) j.succ)) 1)) =
          -(∑ j : Fin (r + 1), (-1 : ℚ) ^ (j.val + 1) *
            L (Finsupp.single (F.comp (simplexFace (σ.comp backR1) j.succ)) 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      rw [hneg]
      linarith
    have hLHS : boundary 1 (vMap (Finsupp.single σ 1)) =
        L (Finsupp.single (F.comp (σ.comp rearR)) 1) •
          (Finsupp.single (P.comp (simplexFace (σ.comp front2) 0)) (1 : ℚ) -
           Finsupp.single (P.comp (simplexFace (σ.comp front2) 1)) (1 : ℚ) +
           Finsupp.single (P.comp (simplexFace (σ.comp front2) 2)) (1 : ℚ)) := by
      simp only [vMap, Finsupp.linearCombination_single, one_smul, map_smul, boundary]
      rw [Fin.sum_univ_three]
      have hc0 : simplexFace (P.comp (σ.comp front2)) 0 = P.comp (simplexFace (σ.comp front2) 0) := rfl
      have hc1 : simplexFace (P.comp (σ.comp front2)) 1 = P.comp (simplexFace (σ.comp front2) 1) := rfl
      have hc2 : simplexFace (P.comp (σ.comp front2)) 2 = P.comp (simplexFace (σ.comp front2) 2) := rfl
      rw [hc0, hc1, hc2]
      simp only [smul_add, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
      norm_num
      abel
    have hRHS : T (boundary (r + 1) (Finsupp.single σ 1)) =
        L (Finsupp.single (F.comp (σ.comp rearR)) 1) •
          (Finsupp.single (P.comp (simplexFace (σ.comp front2) 0)) (1 : ℚ) -
           Finsupp.single (P.comp (simplexFace (σ.comp front2) 1)) (1 : ℚ) +
           Finsupp.single (P.comp (simplexFace (σ.comp front2) 2)) (1 : ℚ)) := by
      simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h1eq : Fin.succ (0 : Fin (r + 2)) = (1 : Fin (r + 3)) := rfl
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, h1eq,
        T, Finsupp.linearCombination_single,
        hf0a, hf0b, hf1a, hf1b, hfja, hfjb]
      have hfactor :
          (∑ j : Fin (r + 1), ((-1 : ℚ) ^ (j.val + 1 + 1)) •
            (L (Finsupp.single (F.comp (simplexFace (σ.comp backR1) j.succ)) 1) •
              Finsupp.single (P.comp (simplexFace (σ.comp front2) 2)) (1 : ℚ))) =
          L (Finsupp.single (F.comp (σ.comp rearR)) 1) •
            Finsupp.single (P.comp (simplexFace (σ.comp front2) 2)) (1 : ℚ) := by
        simp_rw [smul_smul]
        rw [← Finset.sum_smul, hsum_rel]
      rw [hfactor]
      have hm1 : (-1 : ℚ) ^ ((1 : Fin (r + 3)).val) = -1 := by
        simp
      rw [hm1, one_smul, neg_one_smul, smul_add, smul_sub]
      abel
    rw [hLHS, hRHS]
  have hmain_eq : ∀ w : Chain (r + 2) (HSpace N), ChainIn V w →
      boundary 1 (vMap w) = T (boundary (r + 1) w) := by
    intro w hw
    have hexp : w = ∑ σ ∈ w.support, w σ • Finsupp.single σ (1 : ℚ) := by
      have h := (Finsupp.sum_single w).symm
      rw [Finsupp.sum] at h
      conv_lhs => rw [h]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hexp, map_sum, map_sum]
    conv_rhs => rw [hexp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [map_smul, map_smul, map_smul, map_smul]
    rw [hsingle_eq σ (hw σ (Finsupp.mem_support_iff.mp hσ))]
  refine ⟨vMap u, ?_, hmain_eq u hu⟩
  intro s hs t
  have hexp : u = ∑ σ ∈ u.support, u σ • Finsupp.single σ (1 : ℚ) := by
    have h := (Finsupp.sum_single u).symm
    rw [Finsupp.sum] at h
    conv_lhs => rw [h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hexp, map_sum] at hs
  rw [Finsupp.finsetSum_apply] at hs
  obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  simp only [map_smul, vMap, Finsupp.linearCombination_single, smul_smul,
    Finsupp.smul_apply, smul_eq_mul] at hne
  have heq : s = P.comp (σ.comp front2) := by
    by_contra hdiff
    apply hne
    simp [Finsupp.single_eq_of_ne hdiff]
  rw [heq]
  exact hPU (hu σ (Finsupp.mem_support_iff.mp hσ) (front2 t))
