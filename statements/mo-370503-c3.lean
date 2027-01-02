-- corrects: mo-370503-c2
import Mathlib

/-!
# Analytical solution of `-n ∫ x y(x) dx + i h y'(x) + (x^2 + k) y(x) = 0`

Source: https://mathoverflow.net/questions/370503

This edition extends `mo-370503-c2` to the full parameter range asked in the source,
covering all natural numbers `n = 0, 1, 2, ...` and all real parameters `h, k ∈ ℝ`
(in particular `k ∈ {1, 0, -1}`):

1. Missing mathematics added relative to `mo-370503-c2`:
   - The `n = 0` case, which was excluded by the `1 ≤ n` hypothesis in `mo-370503-c2`:
     * For `n = 0` and `h ≠ 0`, the general power series still converges everywhere on `ℂ`
       and its `y`-component equals the elementary exponential closed form
       `C * exp (I * (z^3 / 3 + k * z) / h)` (correcting the `i h` vs. `i / h` typo
       in the source text), together with the standalone characterization of differentiable
       solutions of `I * h * y' + (x^2 + k) * y = 0` on `ℝ`.
     * For `n = 0` and `h = 0`, the exact characterization on every open set `s ⊆ ℝ`:
       differentiable solutions satisfy `y = 0` identically on `s`, and any primitive `F`
       of `x * y` is locally constant on `s`.
   - The elementary integral closed form for `n = 2` and `h ≠ 0`, where the differentiated
     equation reduces to a first-order equation in `y'`.
   - The confluent hypergeometric `₁F₁` closed form for `k = 0` and `h ≠ 0`, valid for
     all `n : ℕ`.
2. Reused from `mo-370503-c2`:
   - The first-order system formulation `u = (y, F)` via `SolvesAt`, the recursive entire
     power-series solution `series n h k p` for `h ≠ 0`, and the complete `h = 0`
     classification via `branch n k x` on open sets for `n ≥ 1`.
-/

namespace OMA.S_mo_370503_c3

noncomputable section
open Complex Set

abbrev State := ℂ × ℂ
abbrev Op := State →L[ℂ] State

/-- `u = (y, F)` solves `-n ∫ x y(x) dx + i h y'(x) + (x^2 + k) y(x) = 0` at `x`,
where `F` is a primitive of `x ↦ x * y(x)`. -/
def SolvesAt (n : ℕ) (h k : ℝ) (u : ℝ → State) (x : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t => (u t).1) x ∧
  HasDerivAt (fun t => (u t).2) ((x : ℂ) * (u x).1) x ∧
  -(n : ℂ) * (u x).2 + I * h * deriv (fun t => (u t).1) x +
    ((x : ℂ) ^ 2 + k) * (u x).1 = 0

def A (n : ℕ) (h k : ℝ) : Op :=
  ((I * h)⁻¹ • ((n : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ -
    (k : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ)).prod 0

def B : Op := (0 : State →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)

def D (h : ℝ) : Op :=
  ((-(I * h)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0

/-- Power series coefficients of `u(z) = (y(z), F(z))`, padded with two leading zeros
so the degree-`m` coefficient is stored at index `m + 2`. -/
def coeff (a b d : Op) (p : State) : ℕ → State
  | 0 => 0
  | 1 => 0
  | 2 => p
  | m + 3 => ((m : ℂ) + 1)⁻¹ • (a (coeff a b d p (m + 2)) +
      b (coeff a b d p (m + 1)) + d (coeff a b d p m))

def series (n : ℕ) (h k : ℝ) (p : State) (z : ℂ) : State :=
  ∑' m : ℕ, z ^ m • coeff (A n h k) B (D h) p (m + 2)

/-- Real branch `|x^2 + k|^((n - 2) / 2)` for the `h = 0`, `n ≥ 1` solution. -/
def branch (n : ℕ) (k x : ℝ) : ℂ :=
  Real.exp ((((n : ℝ) - 2) / 2) * Real.log (x ^ 2 + k))

/-- `j`-th term of the confluent hypergeometric series `₁F₁(a; b; w)`. -/
def hyp1F1Term (a b w : ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => hyp1F1Term a b w j * ((a + j) / ((b + j) * (j + 1))) * w

/-- Confluent hypergeometric function `₁F₁(a; b; w)`. -/
def hyp1F1 (a b w : ℂ) : ℂ :=
  ∑' j : ℕ, hyp1F1Term a b w j

theorem main :
    ∀ (n : ℕ) (h k : ℝ),
    (h ≠ 0 → ∀ p : State,
      (∀ z : ℂ, Summable fun m : ℕ => z ^ m • coeff (A n h k) B (D h) p (m + 2)) ∧
      AnalyticOnNhd ℂ (series n h k p) univ ∧
      series n h k p 0 = p ∧
      (∀ x : ℝ, SolvesAt n h k (fun t => series n h k p t) x) ∧
      ∀ u : ℝ → State, u 0 = p → (∀ x, SolvesAt n h k u x) →
        ∀ x : ℝ, u x = series n h k p x) ∧
    (n = 0 →
      (h ≠ 0 →
        (∀ p : State, ∀ z : ℂ,
          (series 0 h k p z).1 = p.1 * Complex.exp (I * (z ^ 3 / 3 + k * z) / h)) ∧
        (∀ y : ℝ → ℂ,
          (∀ x : ℝ, DifferentiableAt ℝ y x ∧
            I * h * deriv y x + ((x : ℂ) ^ 2 + k) * y x = 0) ↔
          ∀ x : ℝ, y x = y 0 * Complex.exp (I * ((x : ℂ) ^ 3 / 3 + k * x) / h))) ∧
      (h = 0 → ∀ s : Set ℝ, IsOpen s →
        (∀ y : ℝ → ℂ,
          (∀ x ∈ s, DifferentiableAt ℝ y x ∧ ((x : ℂ) ^ 2 + k) * y x = 0) ↔
          ∀ x ∈ s, y x = 0) ∧
        (∀ u : ℝ → State,
          (∀ x ∈ s, SolvesAt 0 0 k u x) ↔
          (∀ x ∈ s, (u x).1 = 0) ∧
          ∀ r : Set ℝ, IsOpen r → IsPreconnected r → r ⊆ s →
            ∃ c : ℂ, ∀ x ∈ r, (u x).2 = c))) ∧
    (1 ≤ n → h = 0 → ∀ s : Set ℝ, IsOpen s → ∀ u : ℝ → State,
      (∀ x ∈ s, SolvesAt n h k u x) ↔
      (∀ x ∈ s, DifferentiableAt ℝ (fun t => (u t).1) x ∧
        (u x).2 = ((x : ℂ) ^ 2 + k) * (u x).1 / n ∧
        (x ^ 2 + k = 0 → ((n : ℂ) - 2) * x * (u x).1 = 0)) ∧
      ∀ r : Set ℝ, IsOpen r → IsPreconnected r → r ⊆ s →
        (∀ x ∈ r, x ^ 2 + k ≠ 0) → ∃ c : ℂ, ∀ x ∈ r, (u x).1 = c * branch n k x) ∧
    (n = 2 → h ≠ 0 → ∀ p : State, ∀ x : ℝ,
      (series 2 h k p x).1 = p.1 + (I * h)⁻¹ * (2 * p.2 - k * p.1) *
        ∫ t in (0 : ℝ)..x, Complex.exp (I * ((t : ℂ) ^ 3 / 3 + k * t) / h)) ∧
    (k = 0 → h ≠ 0 → ∀ p : State, ∀ z : ℂ,
      Summable (hyp1F1Term ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h))) ∧
      Summable (hyp1F1Term (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h))) ∧
      (series n h 0 p z).1 =
        p.1 * hyp1F1 ((2 - (n : ℂ)) / 3) (2 / 3) (I * z ^ 3 / (3 * h)) +
        (I * h)⁻¹ * (n : ℂ) * p.2 * z *
          hyp1F1 (1 - (n : ℂ) / 3) (4 / 3) (I * z ^ 3 / (3 * h))) := by
  sorry

end
end OMA.S_mo_370503_c3
