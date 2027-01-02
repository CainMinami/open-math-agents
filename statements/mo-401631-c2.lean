-- corrects: mo-401631
import Mathlib

/-!
Existence/uniqueness of the (weak) solution to SDEs with discontinuous volatility,
https://mathoverflow.net/questions/401631
Credit: @pankajarm
Points `(a, t, x)` are modelled as `ℝ × ℝ × ℝ`; `b`, `σ` are continuous with `s₀ ≤ σ ≤ S`, `0 < s₀`.
`main` proves that the diffusion coefficient `v = σ / (1 + 1_{b > 0})` of `(∗)` is Borel
measurable, satisfies `s₀/2 ≤ v ≤ σ ≤ S` (uniform ellipticity), and is continuous at every point
where `b ≠ 0`, so all its discontinuities lie on `{b = 0}`.
Background result: these are the hypotheses of the classical one-dimensional weak well-posedness
theorems (Stroock–Varadhan, Engelbert–Schmidt); existence, uniqueness and continuity of
`a ↦ Law(X^a)` are not covered.
-/

namespace OMA.S_mo_401631_c2

/-- The diffusion coefficient of `(∗)`. -/
noncomputable def vol (b σ : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  σ p / (1 + if 0 < b p then 1 else 0)

theorem main : ∀ (b σ : ℝ × ℝ × ℝ → ℝ) (s₀ S : ℝ),
    Continuous b → Continuous σ → 0 < s₀ → (∀ p, s₀ ≤ σ p ∧ σ p ≤ S) →
    Measurable (vol b σ) ∧
    (∀ p, s₀ / 2 ≤ vol b σ p ∧ vol b σ p ≤ σ p ∧ vol b σ p ≤ S) ∧
    (∀ p, b p ≠ 0 → ContinuousAt (vol b σ) p) := by sorry

end OMA.S_mo_401631_c2
