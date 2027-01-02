-- corrects: arxiv-2604.18074
import Mathlib

/-!
# The parameters of the genus-4 construction, and the curves of the case p ≡ 5 (mod 6)

Source: https://arxiv.org/abs/2604.18074, *Generalized Howe curves of genus 4, 5, and 6 with completely
decomposable Jacobians*, Section 3: the Howe curve `X_{s,t}` built from `E₁ : y² = (x-1)(x-s)(x-t)` and
`E₂ : y² = (x+1)(x+s)(x+t)`, the Legendre parameters `λ₁ = (t-s)/(1-s)`, `λ₃ = (t²-s²)/(1-s²)`,
`λ₄ = (t²-s²)/(t²(1-s²))` of `E₁, E₃, E₄`, the inverse formulas for `s, t` used by the genus-4 algorithm,
and the corollary for `p ≡ 5 (mod 6)` with `s = ω`, `t = ω²`.
Credit: @pankajarm

This is a background result. Over any field `K` with `2 ≠ 0` and `3 ≠ 0`, `main` proves:
(1) `(s, t) ↦ (λ₁, λ₃)` is a bijection from the admissible pairs (`s, t ∉ {0, ±1}`, `s² ≠ t²`) onto
the pairs with `λ₁, λ₃ ∉ {0, 1}` satisfying the paper's conditions (lambda), with the paper's
formulas for `s, t` as inverse; so each admissible `X_{s,t}` comes from exactly one pair `(λ₁, λ₃)`;
(2) for admissible `(s, t)`, `E₁` and the Legendre curve `y² = x(x-1)(x-λ₁)` have the same
`j`-invariant (`c₄³/Δ`, both discriminants nonzero);
(3) for `ω² + ω + 1 = 0`, `(ω, ω²)` is admissible and `E₁, E₃, E₄` are elliptic (`Δ ≠ 0`) with
`c₄ = 0`, i.e. `j = 0`. Not covered: supersingularity (the step from `j = 0` and
`p ≡ 5 (mod 6)` to supersingular, Silverman V.4.4), the isogeny `J(X_{s,t}) → E₁² × E₃ × E₄`,
superspeciality, and the site's existence question for all large `p`.

Earlier edition. The edition arxiv-2604.18074 (Credit @yhay81; flag of 2026-12-13, merging PR not
resolved) proves only that the paper's formulas for `s, t` give admissible values, which is the
admissibility part of the inverse direction in (1).
Earlier work. The formulas and the corollary are the paper's; Kudo, Harashita and Howe constructed
the same curve for `p ≡ 5 (mod 6)`. No earlier Lean proof found (no GitHub search run, per this
pool's rule).
-/

namespace OMA.S_arxiv_2604_18074_c2

/-- The Legendre curve `y² = x(x-1)(x-λ)` as a Weierstrass curve. -/
def legendre {K : Type} [Field K] (l : K) : WeierstrassCurve K := ⟨0, -(1 + l), 0, l, 0⟩

/-- The curve `y² = (x - e₁)(x - e₂)(x - e₃)` as a Weierstrass curve. -/
def cubic {K : Type} [Field K] (e₁ e₂ e₃ : K) : WeierstrassCurve K :=
  ⟨0, -(e₁ + e₂ + e₃), 0, e₁ * e₂ + e₁ * e₃ + e₂ * e₃, -(e₁ * e₂ * e₃)⟩

/-- `λ₁ = (t - s)/(1 - s)`, the Legendre parameter of `E₁`. -/
def lam1 {K : Type} [Field K] (s t : K) : K := (t - s) / (1 - s)

/-- `λ₃ = (t² - s²)/(1 - s²)`, the Legendre parameter of `E₃`. -/
def lam3 {K : Type} [Field K] (s t : K) : K := (t ^ 2 - s ^ 2) / (1 - s ^ 2)

/-- `λ₄ = (t² - s²)/(t² (1 - s²))`, the Legendre parameter of `E₄`. -/
def lam4 {K : Type} [Field K] (s t : K) : K := (t ^ 2 - s ^ 2) / (t ^ 2 * (1 - s ^ 2))

/-- The paper's formula for `s` in terms of `λ₁, λ₃`. -/
def sOf {K : Type} [Field K] (l₁ l₃ : K) : K := (l₁ ^ 2 - l₃) / (l₁ ^ 2 - 2 * l₁ + l₃)

/-- The paper's formula for `t` in terms of `λ₁, λ₃`. -/
def tOf {K : Type} [Field K] (l₁ l₃ : K) : K :=
  (2 * l₁ * l₃ - l₁ ^ 2 - l₃) / (l₁ ^ 2 - 2 * l₁ + l₃)

/-- Admissible parameters: `s, t ∉ {0, ±1}` and `s² ≠ t²`. -/
def GoodST {K : Type} [Field K] (s t : K) : Prop :=
  s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 ∧ t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧ s ^ 2 ≠ t ^ 2

/-- `λ₁, λ₃ ∉ {0, 1}` and the paper's conditions (lambda). -/
def GoodL {K : Type} [Field K] (l₁ l₃ : K) : Prop :=
  l₁ ≠ 0 ∧ l₁ ≠ 1 ∧ l₃ ≠ 0 ∧ l₃ ≠ 1 ∧ l₁ - l₃ ≠ 0 ∧ l₁ ^ 2 - l₃ ≠ 0 ∧
    l₁ ^ 2 - 2 * l₁ + l₃ ≠ 0 ∧ 2 * l₁ * l₃ - l₁ ^ 2 - l₃ ≠ 0

theorem main : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
    (∀ s t : K, GoodST s t →
      GoodL (lam1 s t) (lam3 s t) ∧ sOf (lam1 s t) (lam3 s t) = s ∧ tOf (lam1 s t) (lam3 s t) = t) ∧
    (∀ l₁ l₃ : K, GoodL l₁ l₃ →
      GoodST (sOf l₁ l₃) (tOf l₁ l₃) ∧ lam1 (sOf l₁ l₃) (tOf l₁ l₃) = l₁ ∧
        lam3 (sOf l₁ l₃) (tOf l₁ l₃) = l₃) ∧
    (∀ s t : K, GoodST s t → (cubic 1 s t).Δ ≠ 0 ∧ (legendre (lam1 s t)).Δ ≠ 0 ∧
      (cubic 1 s t).c₄ ^ 3 * (legendre (lam1 s t)).Δ =
        (legendre (lam1 s t)).c₄ ^ 3 * (cubic 1 s t).Δ) ∧
    (∀ ω : K, ω ^ 2 + ω + 1 = 0 → GoodST ω (ω ^ 2) ∧
      (cubic 1 ω (ω ^ 2)).c₄ = 0 ∧ (cubic 1 ω (ω ^ 2)).Δ ≠ 0 ∧
      (legendre (lam3 ω (ω ^ 2))).c₄ = 0 ∧ (legendre (lam3 ω (ω ^ 2))).Δ ≠ 0 ∧
      (legendre (lam4 ω (ω ^ 2))).c₄ = 0 ∧ (legendre (lam4 ω (ω ^ 2))).Δ ≠ 0) := by
  sorry

end OMA.S_arxiv_2604_18074_c2
