import OMAStatements.S_mo_83574
import Mathlib

/-! New: an equivalence between subspaces of spaces of equal dimension extends to the whole spaces (`X`, by complements). Applied twice, from `W₁` to `U₁`
and from `U₁` to `ℂⁿ`, it gives the map of flags, and a scalar makes its determinant 1. The Plücker identities are `simp` and `ring`. -/

open OMA.S_mo_83574 Module Submodule

theorem X {V V'} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] (k : finrank ℂ V = finrank ℂ V') {p : Submodule ℂ V} {q : Submodule ℂ V'} (e : p ≃ₗ[ℂ] q) : ∃ E : V ≃ₗ[ℂ] V', ∀ x : p, E x = e x := by
  have ⟨p', h⟩ := p.exists_isCompl
  have ⟨q', i⟩ := q.exists_isCompl
  have j : finrank ℂ p' = finrank ℂ q' := by linarith [finrank_add_eq_of_isCompl h, finrank_add_eq_of_isCompl i, e.finrank_eq]
  exact ⟨(p.prodEquivOfIsCompl p' h).symm ≪≫ₗ (e.prodCongr (.ofFinrankEq _ _ j)) ≪≫ₗ q.prodEquivOfIsCompl q' i, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_83574.main := by
  refine ⟨fun n a b W U W' U' h i j k l m o ↦ ?_, fun u v a b c d ↦ ⟨by simp [klein, plucker]; ring, ?_⟩, (and_iff_left_of_imp fun K ↦ ⟨fun a b c d ↦ ⟨fun h ↦ by simpa only [K, one_mul] using h 1 1, fun h ↦ by simp [K, h]⟩, ?_⟩).2 ?_⟩
  · have e : W.submoduleOf U ≃ₗ[ℂ] W'.submoduleOf U' := submoduleOfEquivOfLe i ≪≫ₗ .ofFinrankEq _ _ (k.trans l.symm) ≪≫ₗ (submoduleOfEquivOfLe j).symm
    have ⟨E, p⟩ := X (m.trans o.symm) e
    have ⟨F, q⟩ := X rfl E
    have ⟨c, r⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det F.toLinearMap)⁻¹ h
    have s := F.isUnit_det'.ne_zero
    have t : c ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at r
      exact inv_ne_zero s r.symm
    refine ⟨⟨c • LinearMap.toMatrix' F, by simp [Matrix.det_smul, r, s]⟩, ?_⟩
    have : (c • LinearMap.toMatrix' F.toLinearMap).mulVecLin = c • F.toLinearMap := by ext; simp
    simp only [this, Submodule.map_smul _ _ _ t]
    constructor <;> refine eq_of_le_of_finrank_eq ?_ ((F.finrank_map_eq _).trans (by omega))
    · rintro _ ⟨x, y, rfl⟩
      exact ((q ⟨x, i y⟩).trans (congrArg _ (p ⟨⟨x, i y⟩, y⟩))) ▸ (e ⟨⟨x, i y⟩, y⟩).2
    · rintro _ ⟨x, y, rfl⟩
      exact q ⟨x, y⟩ ▸ (E ⟨x, y⟩).2
  · constructor <;> ext i <;> fin_cases i <;> simp [plucker] <;> ring
  · intros
    simp [klein, plucker, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  intros
  simp [klein, plucker]
  ring
