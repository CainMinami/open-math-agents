-- corrects: mo-438565
import Mathlib

/-!
# L-series and the zeta function of a scheme of finite type over `𝔽_p`

Source: https://mathoverflow.net/questions/438565

The question (reading SGA 4½, *Rapport sur la formule des traces*): for a scheme `X` of finite
type over `𝔽_p`, why does the `L`-series, a product over the closed points `x` of `X` of
`(1 - p^(-s·deg x))⁻¹`, coincide with the zeta function `ζ(X, s) = ∏ₓ (1 - (N x)^(-s))⁻¹`,
where `N x` is the number of elements of the residue field? As in the earlier edition, the
coefficient is the constant one (Frobenius acting trivially), which is the case the question
compares with `ζ(X, s)`.

What was corrected (issue #262535): the earlier edition transcribed the `L`-series factor without
the inverse, `(1 - p^(-s·deg x))`, a slip in the post (the defining Euler factor is
`det(1 - F_x t^(deg x))⁻¹`); the two sides were then reciprocal and the claim was false already
for `Spec 𝔽₂`. This edition restores the inverse. It also states the claim for every scheme
locally of finite type over `𝔽_p` (the post's setting) rather than only affine ones.

Conventions: `X` is a scheme with a morphism `f : X ⟶ Spec 𝔽_p` locally of finite type; the
closed points are `closedPoints X`; the degree of `x` is `[κ(x) : 𝔽_p]`, the `𝔽_p`-dimension of
the residue field `κ(x)` for the structure map `𝔽_p → κ(x)` induced by `f`; `N x` is
`Nat.card κ(x)`. Both products are unconditional real products (`tprod`), for every real `s`.
-/

namespace OMA.S_mo_438565_c2

open AlgebraicGeometry CategoryTheory

/-- The structure map `𝔽_p → κ(x)` induced by `f : X ⟶ Spec 𝔽_p`. -/
noncomputable def structMap {p : ℕ} {X : Scheme.{0}} (f : X ⟶ Spec (.of (ZMod p))) (x : X) :
    ZMod p →+* X.residueField x :=
  (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom

/-- The degree `[κ(x) : 𝔽_p]` of a point `x`. -/
noncomputable def deg {p : ℕ} {X : Scheme.{0}} (f : X ⟶ Spec (.of (ZMod p))) (x : X) : ℕ :=
  letI := (structMap f x).toAlgebra
  Module.finrank (ZMod p) (X.residueField x)

/-- For a scheme `X` locally of finite type over `𝔽_p`, the `L`-series
`∏ₓ (1 - p^(-s·deg x))⁻¹` over the closed points equals `ζ(X, s) = ∏ₓ (1 - (N x)^(-s))⁻¹`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{0}) (f : X ⟶ Spec (.of (ZMod p)))
    [LocallyOfFiniteType f] (s : ℝ),
    (∏' x : closedPoints X, (1 - (p : ℝ) ^ (-s * deg f x))⁻¹) =
      ∏' x : closedPoints X, (1 - (Nat.card (X.residueField x) : ℝ) ^ (-s))⁻¹ := by
  sorry

end OMA.S_mo_438565_c2
