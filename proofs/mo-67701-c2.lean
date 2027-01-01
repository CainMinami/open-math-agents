import OMAStatements.S_mo_67701_c2

namespace OMA.S_mo_67701_c2
noncomputable section
open ContinuousLinearMap

def yon (H : Space) (F : Presheaf) : F.val H ≃ NatFrom H F where
  toFun a := {
    app := fun X => (F.pull (X := X) (Y := H)).flip a
    natural := fun f g => F.law f g a }
  invFun α := α.app H (ContinuousLinearMap.id ℂ H.V)
  left_inv := F.unit H
  right_inv := by
    rintro ⟨app, nat⟩
    dsimp only
    congr 1
    funext X
    apply ContinuousLinearMap.ext
    intro f
    exact (nat f (ContinuousLinearMap.id ℂ H.V)).symm

variable {H : Space} {F : Presheaf}

lemma probe (e : F.val C) (x y : H.V) :
    F.pull (point H y) (pairing H F e x) = inner ℂ x y • e := by
  unfold pairing
  rw [← F.law]
  have h : (innerSL ℂ x).comp (point H y) =
      inner ℂ x y • ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro z
    change inner ℂ x (z • y) = inner ℂ x y * z
    rw [inner_smul_right, mul_comm]
  rw [h, map_smul, smul_apply, F.unit]

lemma inject (e : F.val C) (he : Function.Injective (fun z : ℂ => z • e)) :
    Function.Injective (pairing H F e) := by
  intro x y h
  apply (innerSL_inj (𝕜 := ℂ)).mp
  apply ContinuousLinearMap.ext
  intro v
  apply he
  change inner ℂ x v • e = inner ℂ y v • e
  rw [← probe (H := H), ← probe (H := H), h]

lemma represent [CompleteSpace H.V] (e : F.val C) (hd : Detected F)
    (he : Function.Bijective (fun z : ℂ => z • e)) (α : NatFrom H F) :
    ∃! x, yon H F (pairing H F e x) = α := by
  let L : H.V →L[ℂ] F.val C :=
    (α.app C).comp (smulRightL ℂ ℂ H.V (ContinuousLinearMap.id ℂ ℂ))
  have liftEq (x : H.V) (hx : ∀ y, inner ℂ x y • e = L y) :
      yon H F (pairing H F e x) = α := by
    apply (yon H F).symm.injective
    rw [Equiv.symm_apply_apply]
    apply hd
    intro y
    rw [probe, hx]
    exact α.natural (point H y) (ContinuousLinearMap.id ℂ H.V)
  suffices ∃ x, ∀ y, inner ℂ x y • e = L y by
    obtain ⟨x,hx⟩ := this
    exact ⟨x, liftEq x hx, fun y hy =>
      inject e he.1 ((yon H F).injective (hy.trans (liftEq x hx).symm))⟩
  /- 正交补计算改编自 Mathlib.Analysis.InnerProductSpace.Dual 中的证明，
     此处 L 的值域为 F.val C，系数由生成元 e 给出。 -/
  let K := L.ker
  by_cases h : K = ⊤
  · refine ⟨0, fun y => ?_⟩
    have hy : y ∈ K := by rw [h]; trivial
    rw [inner_zero_left, zero_smul]
    exact (show L y = 0 from hy).symm
  rw [← Submodule.orthogonal_eq_bot_iff] at h
  change Kᗮ ≠ ⊥ at h
  rw [Submodule.ne_bot_iff] at h
  obtain ⟨z, hz, hn⟩ := h
  obtain ⟨c, hc⟩ := he.2 (L z)
  refine ⟨(starRingEnd ℂ c / inner ℂ z z) • z, fun y => ?_⟩
  obtain ⟨d, hd'⟩ := he.2 (L y)
  have hk : c • y - d • z ∈ K := by
    change L _ = 0
    rw [map_sub, map_smul, map_smul, ← hc, ← hd', smul_comm c d, sub_self]
  have eq := (K.mem_orthogonal' z).mp hz _ hk
  rw [inner_sub_right, inner_smul_right, inner_smul_right, sub_eq_zero] at eq
  change d • e = L y at hd'
  rw [← hd']
  congr 1
  have nz : inner ℂ z z ≠ 0 := inner_self_ne_zero.mpr hn
  trans c / inner ℂ z z * inner ℂ z y
  · simp [mul_comm]
  rw [div_mul_eq_mul_div, eq, mul_div_cancel_right₀ _ nz]

end

lemma detectedY : Detected (Y C) := by
  intro H a b h
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun k : Hom C C => k 1) (h x)
  change a ((1 : ℂ) • x) = b ((1 : ℂ) • x) at hx
  simpa using hx

lemma generated : Function.Bijective (fun z : ℂ => z • (ContinuousLinearMap.id ℂ ℂ)) := by
  constructor
  · intro z w h
    simpa using congrArg (fun k : ℂ →L[ℂ] ℂ => k 1) h
  · intro f
    refine ⟨f 1, ?_⟩
    apply ContinuousLinearMap.ext
    intro z
    change f 1 * z = f z
    simpa [mul_comm] using (map_smul f z (1 : ℂ)).symm

end OMA.S_mo_67701_c2

open OMA.S_mo_67701_c2
theorem OMA.solution : type_of% @OMA.S_mo_67701_c2.main := by
  refine ⟨yon, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro F e hd he H
    exact ⟨inject e he.1, fun _ α => represent e hd he α⟩
  · intro H hH
    let I : H.V →ₗᵢ⋆[ℂ] StrongDual ℂ H.V :=
      { innerSL ℂ with norm_map' := innerSL_apply_norm ℂ }
    have hs : Function.Surjective I := by
      intro f
      obtain ⟨x,hx,_⟩ := represent (H := H) (F := Y C)
        (ContinuousLinearMap.id ℂ ℂ) detectedY generated (yon H (Y C) f)
      exact ⟨x, (yon H (Y C)).injective hx⟩
    exact ⟨LinearIsometryEquiv.ofSurjective I hs, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
