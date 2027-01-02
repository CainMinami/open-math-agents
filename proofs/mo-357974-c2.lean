import OMAStatements.S_mo_357974_c2
import Mathlib

open OMA.S_mo_357974_c2

namespace X3_357974

noncomputable def e (k : Type) [Field k] : ((ℕ →₀ k) × (ℕ →₀ k)) ≃ₗ[k] (ℕ →₀ k) :=
  (Finsupp.sumFinsuppLEquivProdFinsupp k).symm.trans (Finsupp.domLCongr Equiv.natSumNatEquivNat)

noncomputable def sq (k : Type) [Field k] : Cone k ≃ₗ[Cone k] Cone k × Cone k where
  toFun s := (s ∘ₗ (e k).toLinearMap ∘ₗ LinearMap.inl k _ _,
    s ∘ₗ (e k).toLinearMap ∘ₗ LinearMap.inr k _ _)
  invFun p := (p.1.coprod p.2) ∘ₗ (e k).symm.toLinearMap
  map_add' s t := by
    ext <;> simp
  map_smul' r s := by
    ext <;> simp [Module.End.mul_apply]
  left_inv s := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coprod_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, LinearEquiv.coe_coe]
    rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
      LinearEquiv.apply_symm_apply]
  right_inv p := by
    ext <;> simp

theorem comm (R : Type) [CommRing R] (h : Nonempty (R ≃ₗ[R] R × R)) : Subsingleton R := by
  by_contra hs
  rw [not_subsingleton_iff_nontrivial] at hs
  obtain ⟨f⟩ := h
  have := f.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at this
  omega

end X3_357974

theorem OMA.solution : type_of% @OMA.S_mo_357974_c2.main :=
  ⟨X3_357974.comm, fun k _ => ⟨inferInstance, ⟨X3_357974.sq k⟩⟩⟩
