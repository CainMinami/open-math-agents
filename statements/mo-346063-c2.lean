-- corrects: mo-346063
import Mathlib

/-!
Hodge theorem for cohomology group on holomorphic vector bundles and harmonic forms
https://mathoverflow.net/questions/346063
Credit: @pankajarm

Background result: the algebraic half of the answer (Andy Sanders, comment): the harmonic forms of
`Δ = d₀ d₀* + d₁* d₁` represent the cohomology `ker d₁ / im d₀` of the complex one started with, here
the Dolbeault complex `A^{0,q-1}(E) → A^{0,q}(E) → A^{0,q+1}(E)`.
Spaces of forms are modelled as complex inner product spaces `U, V, W` (not assumed complete), with
`d₁ d₀ = 0` and formal adjoints `s₀, s₁`. `main` proves: `Δ v = 0` iff `d₁ v = 0` and `s₀ v = 0`; the map
sending a harmonic form to its class is always injective; it is onto iff `ker d₁ ⊆ ker Δ + im d₀`, which
holds if every form is harmonic plus a value of `Δ`, and always in finite dimension; and a closed form is
harmonic iff it has the least norm in its class. The analytic input for a compact manifold (every smooth
form is harmonic plus a value of `Δ`, by ellipticity) is a hypothesis here, not proved; manifolds,
bundles and the comparison with sheaf cohomology are not formalized.
The earlier edition of this problem already has the description of `ker Δ`, injectivity, and the isomorphism under a
Hodge decomposition, for symmetric bilinear forms. New here are complex (sesquilinear) inner products, the criterion for
surjectivity, the finite-dimensional case without a decomposition hypothesis, and the least-norm property.
-/

namespace OMA.S_mo_346063_c2

variable {U V W : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- `s` is a formal adjoint of `d`. -/
def FormalAdjoint (d : U →ₗ[ℂ] V) (s : V →ₗ[ℂ] U) : Prop :=
  ∀ u v, inner ℂ (d u) v = inner ℂ u (s v)

/-- The Laplacian in the middle degree. -/
def laplacian (d₀ : U →ₗ[ℂ] V) (s₀ : V →ₗ[ℂ] U) (d₁ : V →ₗ[ℂ] W) (s₁ : W →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  d₀ ∘ₗ s₀ + s₁ ∘ₗ d₁

/-- The middle cohomology `ker d₁ / im d₀`. -/
abbrev Cohomology (d₀ : U →ₗ[ℂ] V) (d₁ : V →ₗ[ℂ] W) : Type :=
  LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype

theorem main : ∀ (U V W : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (d₀ : U →ₗ[ℂ] V) (s₀ : V →ₗ[ℂ] U) (d₁ : V →ₗ[ℂ] W) (s₁ : W →ₗ[ℂ] V),
    d₁ ∘ₗ d₀ = 0 → FormalAdjoint d₀ s₀ → FormalAdjoint d₁ s₁ →
    (∀ v, laplacian d₀ s₀ d₁ s₁ v = 0 ↔ d₁ v = 0 ∧ s₀ v = 0) ∧
    (∃ φ : LinearMap.ker (laplacian d₀ s₀ d₁ s₁) →ₗ[ℂ] Cohomology d₀ d₁,
      (∀ h : LinearMap.ker (laplacian d₀ s₀ d₁ s₁), ∃ z : LinearMap.ker d₁, (z : V) = h ∧ φ h = Submodule.Quotient.mk z) ∧
      Function.Injective φ ∧
      (Function.Surjective φ ↔
        LinearMap.ker d₁ ≤ LinearMap.ker (laplacian d₀ s₀ d₁ s₁) ⊔ LinearMap.range d₀) ∧
      (LinearMap.ker (laplacian d₀ s₀ d₁ s₁) ⊔ LinearMap.range (laplacian d₀ s₀ d₁ s₁) = ⊤ →
        Function.Bijective φ) ∧
      (FiniteDimensional ℂ V → Function.Bijective φ)) ∧
    (∀ v, d₁ v = 0 →
      (laplacian d₀ s₀ d₁ s₁ v = 0 ↔ ∀ u, ‖v‖ ≤ ‖v + d₀ u‖)) := by sorry

end OMA.S_mo_346063_c2
