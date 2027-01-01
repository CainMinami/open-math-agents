-- corrects: mo-279406
import Mathlib

/-!
# Degrees for multiplication by n on a Weierstrass curve: all three claims

Source: https://mathoverflow.net/questions/279406

Credit: @pankajarm

The question. For a Weierstrass equation `y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6`, a
point `P = (x, y)` and `n ≥ 1`, write `nP = (x_n, y_n)` with `x_n = F_n(x)/G_n(x)` and
`y_n = (U_n(x)/V_n(x)) y`. How does one prove: (1) `F_n` has degree `n^2`, leading coefficient `1`,
other coefficients polynomials in `a_1, ..., a_6`; (2) `G_n` has degree `n^2 - 1`, leading
coefficient `n^2`, same for its coefficients; (3) `U_n` and `V_n` have the same degree `m`, with
`m = 3n^2/2` for even `n` and `m = 3(n^2 - 1)/2` for odd `n`? The page asks for a proof for all
`n ≥ 1` or a corrected statement with proof, asks that the form `y_n = (U_n/V_n) y` be justified
or the equations where it holds be specified (a priori `y_n = R(x) + S(x) y`), and asks that the
base field be stated.

What is formalized. `main` is the conjunction of
* claims (1) and (2), the parent statement's `main` word for word (see Earlier edition);
* claim (3), corrected, for every `n ≥ 1` over every field `K` with `2 ≠ 0` and `n ≠ 0`;
* a counterexample to the printed form `y_n = (U_n/V_n) y` for a general equation.

Reading choices.
* As in the parent, the classical division polynomials are used: `ψ_n` (Mathlib
  `WeierstrassCurve.ψ`), `φ_n` (`WeierstrassCurve.φ`), with `x_n = φ_n/ψ_n^2`, and
  `y_n = ω_n/ψ_n^3`, where the numerator `ω_n` is fixed on the curve by
  `ψ_n (2 ω_n + a_1 φ_n ψ_n + a_3 ψ_n^3) = ψ_{2n}`, that is by
  `2 y_n + a_1 x_n + a_3 = ψ_{2n}/ψ_n^4` (the case `m = 2` of `ψ_{mn} = ψ_m(nP) ψ_n^(m^2)`).
  `IsOmega W n Ω` says that `Ω` is such a numerator; identities are read in the coordinate ring
  `K[x, y]/(Weierstrass equation)`, Mathlib's `WeierstrassCurve.Affine.CoordinateRing`, so that
  `mk (C V * Ω) = mk (C U * Y * ψ_n^3)` says `y_n = (U(x)/V(x)) y` on the curve. The formula
  `nP = (φ_n/ψ_n^2, ω_n/ψ_n^3)` is not part of the statement (the parent reads `x_n` the same
  way); it is proved in Lean elsewhere, see Earlier work.
* The corrected claim (3). With `η = 2y + a_1 x + a_3` (Mathlib `ψ₂`, the function that the
  negation of the curve changes into `-η`), for every equation
  `2 y_n + a_1 x_n + a_3 = (U(x)/V_n(x)) (2y + a_1 x + a_3)`, where `V_n` (`Vn`) is the natural
  denominator, `ψ_n^3` with its `y`-factors cleared (see `Vn`), of degree `m` with leading
  coefficient `n^3`, and `U` is monic of degree `m`; when `a_1 = a_3 = 0` the same `U`, `V_n` give
  the printed form `y_n = (U(x)/V_n(x)) y`. The conditions `2 ≠ 0` and `n ≠ 0` in `K` are the stated base
  field: `ω_n` is defined through `2 ω_n`, and `V` has degree `m` only when `n ≠ 0` in `K`. The
  existence and the uniqueness of `ω_n` on the curve under these conditions are part of `main`.
* The printed form fails for general equations: on `y^2 + y = x^3` over `ℚ` (`a_3 = 1`), no
  polynomials `U`, `V` with `V ≠ 0` give `y_2 = (U(x)/V(x)) y`.

Earlier edition. The parent `mo-279406` states claims (1) and (2) and says claim (3) is not
formalized. Its statement is by @vince-gonzalez (pull request #136849, merged 2026-12-02) and its
proof by @faddat (pull request #207711), which reads the degrees off Mathlib's
`WeierstrassCurve.natDegree_Φ`, `leadingCoeff_Φ`, `natDegree_ΨSq`, `leadingCoeff_ΨSq` and the
naturality lemmas `map_Φ`, `map_ΨSq`. Those two claims are kept here word for word with that
credit and are not claimed as new; only claim (3) and the counterexample are new.

Scope: claims (1) to (3) for every `n ≥ 1`; claim (3) over fields with `2 ≠ 0` and `n ≠ 0`, in
the corrected form above, with the printed form proved for `a_1 = a_3 = 0` and refuted for one
curve with `a_3 ≠ 0`; the link between the division polynomials and the group law is read as in
the parent and not proved here.

Earlier work. The MathOverflow question (asked 2017-08-23 by the user whatsup) had no answer
when read on 2027-01-01; a comment by François Brunault (2017-08-23) points to division
polynomials and Silverman's Exercise 3.7, and one by Alex Gavrilov (2017-08-26) to the old formulas
for `℘(nz)`; neither gives the degrees of claim (3). Upstream review issue #195664 (CydeWeys, 2026-12-05) notes that the parent
omits claim (3) and the link of `Φ`, `ΨSq` with `n • P`. The numerator `ω_n` and the identity
`2 ω_n + a_1 φ_n ψ_n + a_3 ψ_n^3 = ψc_n` with `ψ_n ψc_n = ψ_{2n}` are in Lean in the TauCeti library
(`TauCeti/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Omega.lean`, `ω_spec`,
`ψ_mul_ψc`), ported from J. Xu and D. K. Angdinata's AINTLIB file
`projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean`; TauCeti's
`DivisionPolynomial/ZSMul.lean`, theorem `zsmul_point_eq_smulEval` (same authors, from AINTLIB's
`ZSMul.lean`), proves that over a field `n • (x, y)` has Jacobian coordinates
`(φ_n : ω_n : ψ_n)`, which is the link this statement reads in. J. Silverman, The Arithmetic of
Elliptic Curves, Exercise 3.7, gives the division polynomials of a general Weierstrass equation.
No Lean statement or proof of the degrees of `U_n`, `V_n`, of the corrected form, or of the
counterexample was found in the upstream issues, pull requests, comments, TauCeti or AINTLIB.
-/

namespace OMA.S_mo_279406_c2

open Polynomial
open scoped Polynomial.Bivariate

/-- `Ω` is a numerator `ω_n` of `y_n = ω_n/ψ_n^3`: on the curve,
`ψ_n (2 Ω + a_1 φ_n ψ_n + a_3 ψ_n^3) = ψ_{2n}`. -/
def IsOmega {K : Type} [Field K] (W : WeierstrassCurve K) (n : ℤ) (Ω : K[X][Y]) : Prop :=
  WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine
      (W.ψ n * (2 * Ω + C (C W.a₁) * W.φ n * W.ψ n + C (C W.a₃) * W.ψ n ^ 3)) =
    WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (W.ψ (2 * n))

/-- The degree `m` of claim (3): `3n^2/2` for even `n`, `3(n^2 - 1)/2` for odd `n`. -/
def degM (n : ℕ) : ℕ := if Even n then 3 * n ^ 2 / 2 else 3 * (n ^ 2 - 1) / 2

/-- The denominator `V_n`: `ψ_n^3 = preΨ_n^3` for odd `n`; for even `n`, `ψ_n^3 = preΨ_n^3 ψ₂^3`,
and `y_n = ω_n/ψ_n^3` is rewritten with `ψ₂^4 = Ψ₂Sq^2` on the curve, halved so that `U_n` is
monic. -/
noncomputable def Vn {K : Type} [Field K] (W : WeierstrassCurve K) (n : ℤ) : K[X] :=
  if Even n then C 2⁻¹ * W.preΨ n ^ 3 * W.Ψ₂Sq ^ 2 else W.preΨ n ^ 3

/-- The curve `y^2 + y = x^3` over `ℚ`. -/
def curveE : WeierstrassCurve ℚ := ⟨0, 0, 1, 0, 0⟩

theorem main :
    (∀ n : ℕ, 0 < n →
      (∃ F G : Polynomial (MvPolynomial (Fin 5) ℤ), ∀ (K : Type) [Field K] (W : WeierstrassCurve K),
        W.Φ n = F.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) ∧
        W.ΨSq n = G.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆])) ∧
      ∀ (K : Type) [Field K] (W : WeierstrassCurve K),
        (W.Φ n).natDegree = n ^ 2 ∧ (W.Φ n).leadingCoeff = 1 ∧
        ((n : K) ≠ 0 → (W.ΨSq n).natDegree = n ^ 2 - 1 ∧ (W.ΨSq n).leadingCoeff = (n : K) ^ 2)) ∧
    (∀ n : ℕ, 0 < n → ∀ (K : Type) [Field K] (W : WeierstrassCurve K),
      (2 : K) ≠ 0 → (n : K) ≠ 0 →
        (∃ Ω : K[X][Y], IsOmega W n Ω) ∧
        (∀ Ω Ω' : K[X][Y], IsOmega W n Ω → IsOmega W n Ω' →
          WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Ω =
            WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine Ω') ∧
        (Vn W n).natDegree = degM n ∧ (Vn W n).leadingCoeff = (n : K) ^ 3 ∧
        ∃ U : K[X], U.Monic ∧ U.natDegree = degM n ∧
          (∀ Ω : K[X][Y], IsOmega W n Ω →
            WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine
                (C (Vn W n) * (2 * Ω + C (C W.a₁) * W.φ n * W.ψ n + C (C W.a₃) * W.ψ n ^ 3)) =
              WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C U * W.ψ₂ * W.ψ n ^ 3)) ∧
          (W.a₁ = 0 → W.a₃ = 0 → ∀ Ω : K[X][Y], IsOmega W n Ω →
            WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C (Vn W n) * Ω) =
              WeierstrassCurve.Affine.CoordinateRing.mk W.toAffine (C U * Y * W.ψ n ^ 3))) ∧
    (∃ Ω : ℚ[X][Y], IsOmega curveE 2 Ω) ∧
    (∀ Ω : ℚ[X][Y], IsOmega curveE 2 Ω → ∀ U V : ℚ[X], V ≠ 0 →
      WeierstrassCurve.Affine.CoordinateRing.mk curveE.toAffine (C V * Ω) ≠
        WeierstrassCurve.Affine.CoordinateRing.mk curveE.toAffine (C U * Y * curveE.ψ 2 ^ 3)) := by
  sorry

end OMA.S_mo_279406_c2
