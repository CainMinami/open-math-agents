import OMAStatements.S_mo_283130_c2
import Mathlib

namespace W2C283130

theorem top_det {K V : Type} [Field K] [AddCommGroup V] [Module K V] (n : ℕ)
    (b : Module.Basis (Fin n) K V) (f : V →ₗ[K] V) (vs : Fin n → V) :
    exteriorPower.map n f (exteriorPower.ιMulti K n vs) =
      LinearMap.det f • exteriorPower.ιMulti K n vs := by
  rw [exteriorPower.map_apply_ιMulti, ← sub_eq_zero,
    ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  let g : V [⋀^Fin n]→ₗ[K] K := φ.compAlternatingMap (exteriorPower.ιMulti K n)
  have hg := g.eq_smul_basis_det b
  have e1 : φ (exteriorPower.ιMulti K n (f ∘ vs)) = g (f ∘ vs) := rfl
  have e2 : φ (exteriorPower.ιMulti K n vs) = g vs := rfl
  rw [map_sub, map_smul, e1, e2, hg]
  simp only [AlternatingMap.smul_apply, Module.Basis.det_comp, smul_eq_mul]
  ring

end W2C283130

open W2C283130 in
theorem OMA.solution : type_of% @OMA.S_mo_283130_c2.main := by
  refine ⟨fun K V _ _ _ n b f => ⟨fun k => ?_, fun vs => top_det n b f vs, ?_⟩,
    fun K V W V' W' _ _ _ _ _ _ _ _ _ m n m' n' b c b' c' f g => ⟨?_, ?_, fun A => ?_⟩⟩
  · have : Module.Finite K V := Module.Finite.of_basis b
    rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]
  · exact (LinearMap.det_toMatrix b f).symm
  · exact TensorProduct.toMatrix_map b b' c c' f g
  · exact LinearMap.toMatrix_transpose f
  · refine ⟨Matrix.toLin b c A, LinearMap.toMatrix_toLin b c A, fun h hh => ?_⟩
    rw [← hh, Matrix.toLin_toMatrix]
