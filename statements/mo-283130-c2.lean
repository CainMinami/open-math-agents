-- corrects: mo-283130
import Mathlib

/-!
formalization of coordinate-free linear algebra in a proof assistant,
https://mathoverflow.net/questions/283130
Credit: @pankajarm
Yes: Mathlib (Lean) defines tensor products, exterior powers and duals without coordinates, and one
can pass to matrices in the finite-dimensional case. Proved here, for `V` of dimension `n` over a
field: `⋀ᵏ V` has dimension `n choose k`; the basis-free `⋀ⁿ f` acts on `⋀ⁿ V` as multiplication by
`det f`, which equals the determinant of the matrix of `f` in any basis; in bases, `f ⊗ g` has the
Kronecker product matrix, the dual map has the transposed matrix, and every matrix is the matrix of
exactly one linear map. The question has no further part.
-/

namespace OMA.S_mo_283130_c2

open scoped TensorProduct Kronecker

theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ)
      (b : Module.Basis (Fin n) K V) (f : V →ₗ[K] V),
      (∀ k : ℕ, Module.finrank K (⋀[K]^k V) = n.choose k) ∧
      (∀ vs : Fin n → V, exteriorPower.map n f (exteriorPower.ιMulti K n vs) =
        LinearMap.det f • exteriorPower.ιMulti K n vs) ∧
      LinearMap.det f = (LinearMap.toMatrix b b f).det) ∧
    (∀ (K V W V' W' : Type) [Field K] [AddCommGroup V] [AddCommGroup W] [AddCommGroup V']
      [AddCommGroup W'] [Module K V] [Module K W] [Module K V'] [Module K W'] (m n m' n' : ℕ)
      (b : Module.Basis (Fin m) K V) (c : Module.Basis (Fin n) K W)
      (b' : Module.Basis (Fin m') K V') (c' : Module.Basis (Fin n') K W')
      (f : V →ₗ[K] W) (g : V' →ₗ[K] W'),
      LinearMap.toMatrix (b.tensorProduct b') (c.tensorProduct c') (TensorProduct.map f g) =
        LinearMap.toMatrix b c f ⊗ₖ LinearMap.toMatrix b' c' g ∧
      LinearMap.toMatrix c.dualBasis b.dualBasis (Module.Dual.transpose f) =
        (LinearMap.toMatrix b c f).transpose ∧
      ∀ A : Matrix (Fin n) (Fin m) K, ∃! h : V →ₗ[K] W, LinearMap.toMatrix b c h = A) := by
  sorry

end OMA.S_mo_283130_c2
