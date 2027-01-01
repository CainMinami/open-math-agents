-- corrects: mo-146434
import Mathlib

/-!
Gauss's Arithmetic-Geometric Mean and Elliptic Integral Invariance (corrected edition of mo-146434)

Source: https://mathoverflow.net/questions/146434
(Question by Lwins, score 4, 0 answers, 1 comment by Pietro Majer.)

Parent issue: The parent statement `mo-146434` (proof PR #199922, flagged 2026-12-13,
review issue #195616) asserts only the elementary two-variable AM-GM inequality
`Real.sqrt (x * y) ≤ (x + y) / 2`, omitting the AGM sequence, its convergence,
Gauss's elliptic integral `I(a, b)`, its invariance under one AGM step, and the
resulting integral formula for `AGM(x, y)`.

What is stated:
- Defines the AGM iteration `a₀ = x`, `g₀ = y`, `aₙ₊₁ = (aₙ + gₙ) / 2`,
  `gₙ₊₁ = √(aₙ gₙ)` via `agmPair`, `agmA`, and `agmG`, and Gauss's elliptic integral
  `ellipticI a b = ∫ θ in 0..π/2, (√(a² cos² θ + b² sin² θ))⁻¹`.
- Retains the parent two-variable AM-GM inequality verbatim for all `x, y ≥ 0`.
- States convergence of both `agmA x y` and `agmG x y` to a common limit `z ≥ 0`
  for all `x, y ≥ 0`, with monotonicity `gₙ ≤ gₙ₊₁ ≤ aₙ₊₁ ≤ aₙ` for all `n ≥ 1`,
  positivity `0 < z` when `0 < x` and `0 < y`, and `z = 0` when `x = 0` or `y = 0`.
- States positivity, symmetry `I(a, b) = I(b, a)`, and diagonal evaluation
  `I(a, a) = π / (2a)` for all `a, b > 0`.
- States Gauss's step invariance `I(a, b) = I(√(ab), (a + b) / 2)` and
  `I(a, b) = I((a + b) / 2, √(ab))` for all `a, b > 0`.
- States Gauss's elliptic-integral formula `z = (π / 2) * I(x, y)⁻¹` (and
  equivalently `I(x, y) = π / (2z)`) for the common AGM limit `z` whenever
  `x > 0` and `y > 0`, as noted in the question and Pietro Majer's comment.

Not covered:
- The question's soft request for a heuristic explanation of how to deduce the
  invariant `I` is not formalized.
- When `x = 0` or `y = 0`, the elliptic integral diverges, so the integral
  invariance and formula are stated only for `x > 0` and `y > 0` (while AGM
  convergence is stated for all `x ≥ 0` and `y ≥ 0`).

Conventions mapped to Mathlib:
- Integrals use `intervalIntegral` with Lebesgue volume measure on `ℝ`.
- Limits use `Filter.Tendsto` along `Filter.atTop` to `nhds z`.
- Square roots use `Real.sqrt`, constants use `Real.pi`, and trigonometric
  functions use `Real.cos` and `Real.sin`.

Credit: @yhay81
-/

namespace OMA.S_mo_146434_c2

open Filter Topology

/-- One step of the arithmetic-geometric mean iteration `(a, g) ↦ ((a + g) / 2, √(ag))`. -/
noncomputable def agmStep (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))

/-- The AGM iteration starting from `(x, y)`. -/
noncomputable def agmPair (x y : ℝ) (n : ℕ) : ℝ × ℝ :=
  agmStep^[n] (x, y)

/-- The arithmetic-mean sequence `aₙ`. -/
noncomputable def agmA (x y : ℝ) (n : ℕ) : ℝ :=
  (agmPair x y n).1

/-- The geometric-mean sequence `gₙ`. -/
noncomputable def agmG (x y : ℝ) (n : ℕ) : ℝ :=
  (agmPair x y n).2

/-- Gauss's elliptic integral `I(a, b) = ∫_0^{π/2} (√(a² cos² θ + b² sin² θ))⁻¹ dθ`. -/
noncomputable def ellipticI (a b : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2),
    (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹

/-- Two-variable AM-GM, AGM monotonicity and convergence, symmetry and diagonal value of
Gauss's elliptic integral `I`, invariance of `I` under one AGM step, and Gauss's formula
`AGM(x, y) = (π / 2) * I(x, y)⁻¹`. -/
theorem main :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x * y) ≤ (x + y) / 2) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ∃ z : ℝ, 0 ≤ z ∧
        Tendsto (agmA x y) atTop (𝓝 z) ∧
        Tendsto (agmG x y) atTop (𝓝 z) ∧
        (∀ n : ℕ, 1 ≤ n →
          agmG x y n ≤ agmG x y (n + 1) ∧
          agmG x y (n + 1) ≤ agmA x y (n + 1) ∧
          agmA x y (n + 1) ≤ agmA x y n) ∧
        (x = 0 ∨ y = 0 → z = 0) ∧
        (0 < x → 0 < y → 0 < z ∧
          z = Real.pi / 2 * (ellipticI x y)⁻¹ ∧
          ellipticI x y = Real.pi / (2 * z))) ∧
    (∀ a b : ℝ, 0 < a → 0 < b →
      0 < ellipticI a b ∧
      ellipticI a b = ellipticI b a ∧
      ellipticI a a = Real.pi / (2 * a) ∧
      ellipticI a b = ellipticI (Real.sqrt (a * b)) ((a + b) / 2) ∧
      ellipticI a b = ellipticI ((a + b) / 2) (Real.sqrt (a * b))) := by
  sorry

end OMA.S_mo_146434_c2
