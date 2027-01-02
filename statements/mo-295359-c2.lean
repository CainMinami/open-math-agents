-- corrects: mo-295359
import Mathlib

/-!
Connections in terms of tangent (∞-)categories?, https://mathoverflow.net/questions/295359
Credit: @pankajarm
Background result: the algebraic description of connections from Illusie, Complexe Cotangent et Déformations,
Remarque 2.3.7.5, cited in the question's edit after Jason Starr's comment. For a k-algebra A and an A-module M,
k-linear maps d : M → M ⊗_A Ω_{A/k} satisfying the Leibniz rule correspond bijectively, via d ↦ (id, d), to k-linear sections s of the projection M × (M ⊗ Ω) → M that
are A-linear for the twisted action a·(m, ω) = (a m, a ω + m ⊗ da), i.e. for M ⊗_A P¹. Also: the difference of two
connections is A-linear, a connection plus an A-linear map is a connection, and m ↦ 1 ⊗ dm is one on M = A, as
in Tim Campion's comment that connections form an affine space. The ∞-categorical part is not covered.
-/

namespace OMA.S_mo_295359_c2

open TensorProduct

variable (k A M : Type) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
  [Module k M] [IsScalarTower k A M]

/-- `M ⊗_A Ω_{A/k}`. -/
abbrev Forms := M ⊗[A] Ω[A⁄k]

/-- The action of `A` on `M ⊗_A P¹_{A/k} = M × (M ⊗_A Ω)`. -/
noncomputable def twist (a : A) (p : M × Forms k A M) : M × Forms k A M :=
  (a • p.1, a • p.2 + p.1 ⊗ₜ[A] KaehlerDifferential.D k A a)

/-- The Leibniz rule `∇(a m) = a ∇m + m ⊗ da`. -/
def IsConn (d : M →ₗ[k] Forms k A M) : Prop :=
  ∀ (a : A) (x : M), d (a • x) = a • d x + x ⊗ₜ[A] KaehlerDifferential.D k A a

/-- A section of the projection to `M` that is linear for the twisted action. -/
def IsSplit (s : M →ₗ[k] M × Forms k A M) : Prop :=
  (∀ x, (s x).1 = x) ∧ ∀ (a : A) (x : M), s (a • x) = twist k A M a (s x)

theorem main :
    (∀ d : M →ₗ[k] Forms k A M, IsConn k A M d ↔ IsSplit k A M (LinearMap.id.prod d)) ∧
    (∀ s : M →ₗ[k] M × Forms k A M, IsSplit k A M s →
      ∃! d : M →ₗ[k] Forms k A M, IsConn k A M d ∧ s = LinearMap.id.prod d) ∧
    (∀ d₁ d₂ : M →ₗ[k] Forms k A M, IsConn k A M d₁ → IsConn k A M d₂ →
      ∀ (a : A) (x : M), (d₁ - d₂) (a • x) = a • (d₁ - d₂) x) ∧
    (∀ (d : M →ₗ[k] Forms k A M) (φ : M →ₗ[A] Forms k A M), IsConn k A M d →
      IsConn k A M (d + φ.restrictScalars k)) ∧
    (∃ d : A →ₗ[k] Forms k A A, ∀ x, d x = (1 : A) ⊗ₜ[A] KaehlerDifferential.D k A x) ∧
    (∀ d : A →ₗ[k] Forms k A A, (∀ x, d x = (1 : A) ⊗ₜ[A] KaehlerDifferential.D k A x) →
      IsConn k A A d) := by sorry

end OMA.S_mo_295359_c2
