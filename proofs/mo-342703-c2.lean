import OMAStatements.S_mo_342703_c2
import Mathlib

namespace AddAutRealAux

open Cardinal

lemma rank_rat_real : Module.rank ℚ ℝ = 𝔠 := by
  rw [Module.Free.rank_eq_mk_of_infinite_lt ℚ ℝ (by simp [Cardinal.mk_real, Cardinal.aleph0_lt_continuum]),
    Cardinal.mk_real]

lemma card_aut : #(ℝ ≃+ ℝ) = 2 ^ 𝔠 := by
  apply le_antisymm
  · calc #(ℝ ≃+ ℝ) ≤ #(ℝ → ℝ) :=
          Cardinal.mk_le_of_injective (f := fun e : ℝ ≃+ ℝ => (e : ℝ → ℝ)) DFunLike.coe_injective
      _ = 𝔠 ^ 𝔠 := by rw [← Cardinal.power_def, Cardinal.mk_real]
      _ = 2 ^ 𝔠 := Cardinal.power_self_eq Cardinal.aleph0_le_continuum
  · set b := Module.Free.chooseBasis ℚ ℝ
    have hι : #(Module.Free.ChooseBasisIndex ℚ ℝ) = 𝔠 := by
      rw [b.mk_eq_rank'', rank_rat_real]
    have : Infinite (Module.Free.ChooseBasisIndex ℚ ℝ) := by
      rw [Cardinal.infinite_iff, hι]; exact Cardinal.aleph0_le_continuum
    rw [← hι, ← Cardinal.mk_perm_eq_two_power]
    refine Cardinal.mk_le_of_injective (f := fun σ => (b.equiv b σ).toAddEquiv) ?_
    intro σ τ h
    ext i
    have h1 := congrArg (fun e : ℝ ≃+ ℝ => e (b i)) h
    simp only [LinearEquiv.coe_toAddEquiv] at h1
    have h2 : b (σ i) = b (τ i) :=
      calc b (σ i) = b.equiv b σ (b i) := by simp
        _ = b.equiv b τ (b i) := h1
        _ = b (τ i) := by simp
    exact b.injective h2

lemma cont_apply (f : ℝ ≃+ ℝ) (hf : Continuous f) (x : ℝ) : f x = x * f 1 := by
  have := map_real_smul f.toAddMonoidHom hf x 1
  simpa using this

/-- Multiplication by `exp c` as an additive automorphism. -/
noncomputable def mulExp (c : ℝ) : ℝ ≃+ ℝ where
  toFun x := Real.exp c * x
  invFun x := (Real.exp c)⁻¹ * x
  left_inv x := by simp [Real.exp_ne_zero]
  right_inv x := by simp [Real.exp_ne_zero]
  map_add' x y := mul_add _ _ _

lemma card_cont : #{f : ℝ ≃+ ℝ // Continuous f} = 𝔠 := by
  apply le_antisymm
  · rw [← Cardinal.mk_real]
    refine Cardinal.mk_le_of_injective (f := fun f : {f : ℝ ≃+ ℝ // Continuous f} => f.1 1) ?_
    intro f g h
    apply Subtype.ext
    ext x
    rw [cont_apply f.1 f.2 x, cont_apply g.1 g.2 x]
    simp only at h
    rw [h]
  · rw [← Cardinal.mk_real]
    refine Cardinal.mk_le_of_injective
      (f := fun c : ℝ => (⟨mulExp c, continuous_const.mul continuous_id⟩ : {f : ℝ ≃+ ℝ // Continuous f})) ?_
    intro c d h
    have h1 := congrArg (fun f : {f : ℝ ≃+ ℝ // Continuous f} => f.1 1) h
    simp only [mulExp, AddEquiv.coe_mk, Equiv.coe_fn_mk, mul_one] at h1
    exact Real.exp_injective h1

end AddAutRealAux

theorem OMA.solution : type_of% @OMA.S_mo_342703_c2.main := by
  refine ⟨?_, AddAutRealAux.card_aut, AddAutRealAux.card_cont⟩
  rw [AddAutRealAux.card_aut, Cardinal.mk_perm_eq_two_power, Cardinal.mk_real]
