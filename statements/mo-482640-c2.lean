-- corrects: mo-482640
import Mathlib

/-!
# Conjugacy of degree-two piecewise linear circle maps sharing an attracting cycle

Source: https://mathoverflow.net/questions/482640

How this corrects `mo-482640`: The original statement `mo-482640` formalized only a side
comment about uniformly expanding degree-two circle maps (all slopes strictly greater than `1`),
omitting the actual question asked on MathOverflow. The source question considers two continuous,
degree-two, orientation-preserving piecewise linear circle maps `f, g : ℝ/ℤ → ℝ/ℤ` whose slope
changes only at `1/2` (and `0`), with slope strictly greater than `1` on `[0, 1/2]` and positive
slope strictly less than `1` on `[1/2, 1]` (hence the two slopes sum to `4`, with one slope in
`(3, 4)` and one in `(0, 1)`), and asks whether `f` and `g` are topologically conjugate whenever
they share an attracting cycle of the same period `n ≥ 1` and the same type.

Conventions:
- A degree-two circle map is represented by its canonical lift `F : ℝ → ℝ` with `F 0 ∈ [0, 1)`
  and `F (x + 1) = F x + 2` for all `x : ℝ`.
- `IsPLCircleMapLift F` states that `F` is continuous, satisfies `F (x + 1) = F x + 2` and
  `0 ≤ F 0 < 1`, and is affine on `[0, 1/2]` with slope `a > 1` and on `[1/2, 1]` with slope
  `0 < b < 1`.
- `IsAttractingPeriodic F n k x₀` states that `x₀ : ℝ` is a lift of a (two-sided) attracting
  periodic point of minimal period `n ≥ 1` on `ℝ/ℤ` with lift increment `k : ℤ`, meaning
  `F^[n] x₀ = x₀ + k`, no smaller positive iterate shifts `x₀` by an integer, and every point in
  an open neighborhood of `x₀` converges to `x₀` under iterates of `y ↦ F^[n] y - k`.
- Same type means `(2 : ℤ) ^ n - 1 ∣ k_f - k_g`, which is equivalent to the existence of lifts
  `x_f', x_g'` of the same circle points and a common integer `1 ≤ k ≤ 2 ^ n - 1` such that
  `F^[n] x_f' = x_f' + k` and `G^[n] x_g' = x_g' + k`.
- We omit the redundant hypotheses that the attracting cycle is unique and not preperiodic to
  `1/2`, because every map satisfying `IsPLCircleMapLift` automatically has at most one
  attracting cycle and no attracting cycle can contain `0` or `1/2`; thus the theorem stated
  here is logically equivalent to (and formally at least as strong as) the version including
  those hypotheses.
- The conclusion gives an orientation-preserving homeomorphism `h : ℝ ≃ₜ ℝ` satisfying
  `h (x + 1) = h x + 1` and `h (F x) = G (h x)` for all `x : ℝ`, which descends to a topological
  conjugacy on `ℝ/ℤ`.
-/

namespace OMA.S_mo_482640_c2

/-- Canonical lift `F : ℝ → ℝ` (with `F 0 ∈ [0, 1)`) of a continuous degree-2 piecewise linear
circle map whose slope changes only at `1/2` (and `0`), with slope `a > 1` on `[0, 1/2]` and
positive slope `b < 1` on `[1/2, 1]`. -/
def IsPLCircleMapLift (F : ℝ → ℝ) : Prop :=
  Continuous F ∧
  (∀ x : ℝ, F (x + 1) = F x + 2) ∧
  0 ≤ F 0 ∧ F 0 < 1 ∧
  ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ b < 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), F x = F 0 + a * x) ∧
    (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, F x = F (1 / 2) + b * (x - 1 / 2))

/-- `x₀ : ℝ` is a lift of a (two-sided) attracting periodic point of minimal period `n ≥ 1` and
lift increment `k : ℤ` for the degree-2 lift `F`. -/
def IsAttractingPeriodic (F : ℝ → ℝ) (n : ℕ) (k : ℤ) (x₀ : ℝ) : Prop :=
  1 ≤ n ∧
  F^[n] x₀ = x₀ + k ∧
  (∀ j : ℕ, 0 < j → j < n → ∀ m : ℤ, F^[j] x₀ ≠ x₀ + m) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x - x₀| < ε →
    Filter.Tendsto (fun m => (fun y => F^[n] y - k)^[m] x) Filter.atTop (nhds x₀)

theorem main :
    ∀ (F G : ℝ → ℝ), IsPLCircleMapLift F → IsPLCircleMapLift G →
    ∀ (n : ℕ) (k_f k_g : ℤ) (x_f x_g : ℝ),
      IsAttractingPeriodic F n k_f x_f →
      IsAttractingPeriodic G n k_g x_g →
      ((2 : ℤ) ^ n - 1 ∣ k_f - k_g) →
      ∃ h : ℝ ≃ₜ ℝ, (∀ x : ℝ, h (x + 1) = h x + 1) ∧ (∀ x : ℝ, h (F x) = G (h x)) := by
  sorry

end OMA.S_mo_482640_c2
