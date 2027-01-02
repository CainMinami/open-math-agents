import OMAStatements.S_mo_295359_c2
import Mathlib

namespace ConnSplit
open OMA.S_mo_295359_c2 TensorProduct

variable {k A M : Type} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
  [Module k M] [IsScalarTower k A M]

lemma conn_iff (d : M →ₗ[k] Forms k A M) : IsConn k A M d ↔ IsSplit k A M (LinearMap.id.prod d) := by
  constructor
  · intro h
    refine ⟨fun x => rfl, fun a x => ?_⟩
    show (a • x, d (a • x)) = (a • x, a • d x + x ⊗ₜ[A] KaehlerDifferential.D k A a)
    rw [h a x]
  · rintro ⟨-, h⟩ a x
    have := congrArg Prod.snd (h a x)
    simpa [twist] using this

lemma split_unique (s : M →ₗ[k] M × Forms k A M) (hs : IsSplit k A M s) :
    ∃! d : M →ₗ[k] Forms k A M, IsConn k A M d ∧ s = LinearMap.id.prod d := by
  have e : s = LinearMap.id.prod ((LinearMap.snd k M (Forms k A M)).comp s) := by
    ext x <;> simp [hs.1 x]
  refine ⟨(LinearMap.snd k M (Forms k A M)).comp s, ⟨(conn_iff _).2 (e ▸ hs), e⟩, ?_⟩
  rintro d ⟨-, rfl⟩
  ext x; simp

end ConnSplit

open ConnSplit OMA.S_mo_295359_c2 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_295359_c2.main := by
  intro k A M _ _ _ _ _ _ _
  refine ⟨conn_iff, split_unique, ?_, ?_, ?_, ?_⟩
  · intro d₁ d₂ h₁ h₂ a x
    simp only [LinearMap.sub_apply, h₁ a x, h₂ a x, smul_sub]
    abel
  · intro d φ h a x
    simp only [LinearMap.add_apply, LinearMap.restrictScalars_apply, h a x, map_smul, smul_add]
    abel
  · refine ⟨((TensorProduct.mk A A (Ω[A⁄k]) 1).restrictScalars k).comp
      (KaehlerDifferential.D k A).toLinearMap, fun x => rfl⟩
  · intro d hd a x
    rw [hd, hd, smul_eq_mul, Derivation.leibniz, tmul_add, tmul_smul, tmul_smul, smul_tmul', smul_tmul',
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
