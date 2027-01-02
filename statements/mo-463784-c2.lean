-- corrects: mo-463784
import Mathlib

/-!
Simple Grothendieck-Riemann-Roch computation with relative Todd class, https://mathoverflow.net/questions/463784
Credit: @pankajarm
Proved: (1) the Todd series `td = X / (1 - e^(-X))` over `ℚ` begins `1 + X/2 + X²/12 + 0·X³`, and its inverse has
coefficients `(-1)^n / (n+1)!`, i.e. `1 - X/2 + X²/6 - X³/24 + ...`, as in the question; (2) the Chern classes this gives.
Model of (2): `A`, `B` are commutative `ℚ`-algebras (cohomology of `Y` and `X`), `i : A → B` is linear with
`i a * i b = i (a * b * l)` (self-intersection formula, `l = c₁(L)`), `r, c₁, c₂` are the rank and Chern classes of `E`, and `t`
records codimension. If `ch_(k+1)(i_*E) = i (codimension k part of ch(E) td(L)⁻¹)` for `k = 0, 1, 2`, which is the formula
the question wants to use, then `i_*E` has Chern classes `i(r)`, `i(r(r+1)/2 l - c₁)` and
`i(c₁² - 2c₂ - (r+1) c₁ l + r(r+1)(r+2)/6 l²)`.
This is a partial answer: Grothendieck-Riemann-Roch itself and the identity `td(T_i) = td(L)⁻¹` are not proved; they enter
only through the hypotheses on `ch`.
-/

namespace OMA.S_mo_463784_c2

open PowerSeries

/-- The Todd series, as the inverse of `(1 - e^(-X)) / X`. -/
noncomputable def td : ℚ⟦X⟧ := (PowerSeries.mk fun n => coeff (n + 1) (1 - evalNegHom (exp ℚ)))⁻¹

/-- `ch(E) td(L)⁻¹` up to codimension 3, with `t = Polynomial.X` recording the codimension. -/
noncomputable def chTd {A : Type} [CommRing A] [Algebra ℚ A] (r : ℚ) (c₁ c₂ l : A) : Polynomial A :=
  (Polynomial.C (algebraMap ℚ A r) + Polynomial.C c₁ * Polynomial.X
      + Polynomial.C ((1 / 2 : ℚ) • (c₁ ^ 2 - 2 * c₂)) * Polynomial.X ^ 2) *
    ∑ k ∈ Finset.range 4, Polynomial.C (coeff k td⁻¹ • l ^ k) * Polynomial.X ^ k

theorem main :
    (td * (1 - evalNegHom (exp ℚ)) = X ∧ coeff 0 td = 1 ∧ coeff 1 td = 1 / 2 ∧ coeff 2 td = 1 / 12 ∧
      coeff 3 td = 0 ∧ ∀ n, coeff n td⁻¹ = (-1) ^ n / (n + 1).factorial) ∧
    ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (i : A →ₗ[ℚ] B) (l : A),
      (∀ a b, i a * i b = i (a * b * l)) →
      ∀ (r : ℚ) (c₁ c₂ : A) (C₁ C₂ C₃ : B),
        C₁ = i ((chTd r c₁ c₂ l).coeff 0) →
        (1 / 2 : ℚ) • (C₁ ^ 2 - 2 * C₂) = i ((chTd r c₁ c₂ l).coeff 1) →
        (1 / 6 : ℚ) • (C₁ ^ 3 - 3 * C₁ * C₂ + 3 * C₃) = i ((chTd r c₁ c₂ l).coeff 2) →
        C₁ = i (algebraMap ℚ A r) ∧
        C₂ = i ((r * (r + 1) / 2) • l - c₁) ∧
        C₃ = i (c₁ ^ 2 - 2 * c₂ - (r + 1) • (c₁ * l) + (r * (r + 1) * (r + 2) / 6) • l ^ 2) := by sorry

end OMA.S_mo_463784_c2
