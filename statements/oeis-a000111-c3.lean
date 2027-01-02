-- corrects: oeis-a000111-c2
import Mathlib

/-!
# Continued fraction expansions for OEIS A000111

Reference: https://oeis.org/A000111 (S. N. Gladkovskii, 2011–2013).

The original question asks for proofs or disproofs of all six continued fraction
expansions for the exponential generating functions `sec x + tan x` (for `a(n)`)
and `1 / (1 - sin x)` (for `a(n + 1)`), stating the sense of convergence.
The previous edition `oeis-a000111-c2` formalized only the first expansion in the
formal power series ring `PowerSeries ℚ` and omitted expansions 2 through 6.

This edition formalizes all six continued fraction expansions in `PowerSeries ℚ`,
reusing the `trigCycle`, `sinSeries`, `cosSeries`, and truncation framework from
`oeis-a000111-c2`. At depth `0`, each recursive family is truncated to its leading
constant term. Every denominator inverted in the six recursions and outer
expressions has nonzero constant term, so all inversions are genuine units in
`PowerSeries ℚ`. As the truncation depth `n` increases, the formal power series
coefficients match the target series up to the exact order `4n + 1`, `2n + 4`,
`2n + 4`, `4n + 2`, `2n + 2`, and `2n + 2`, respectively.
-/

namespace OMA.S_oeis_a000111_c3

open PowerSeries

/-- Derivatives of `sin` and `cos` at `0`: `(0, 1), (1, 0), (0, -1), (-1, 0), ...`. -/
def trigCycle : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | n + 1 => ((trigCycle n).2, -(trigCycle n).1)

/-- Formal power series for `sin x` over `ℚ`. -/
noncomputable def sinSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (trigCycle n).1 / (n.factorial : ℚ)

/-- Formal power series for `cos x` over `ℚ`. -/
noncomputable def cosSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (trigCycle n).2 / (n.factorial : ℚ)

/-- Depth-`n` truncation of `U(k)` in expansion 1. -/
noncomputable def U1trunc : ℕ → ℕ → PowerSeries ℚ
  | 0, k => C (4 * (k : ℚ) + 1)
  | n + 1, k =>
    C (4 * (k : ℚ) + 1) - X * (2 - X * (C (4 * (k : ℚ) + 3) +
      X * (2 + X * (U1trunc n (k + 1))⁻¹)⁻¹)⁻¹)⁻¹

/-- Depth-`n` truncation of `G(k)` in expansion 2. -/
noncomputable def G2trunc : ℕ → ℕ → PowerSeries ℚ
  | 0, k => C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3))
  | n + 1, k =>
    C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) - X ^ 2 +
      C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X ^ 2 * (G2trunc n (k + 1))⁻¹

/-- Depth-`n` truncation of `G(k)` in expansion 3. -/
noncomputable def G3trunc : ℕ → ℕ → PowerSeries ℚ
  | 0, k => C (8 * (k : ℚ) + 6)
  | n + 1, k =>
    C (8 * (k : ℚ) + 6) -
      X ^ 2 * (1 + C ((2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * (G3trunc n (k + 1))⁻¹)⁻¹

/-- Depth-`n` truncation of `G(k)` in expansion 4. -/
noncomputable def G4trunc : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | n + 1, k =>
    1 - X ^ 2 * (C (2 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)) -
      C (2 * (2 * (k : ℚ) + 1) * (4 * (k : ℚ) + 3)) * X ^ 2 *
        (X ^ 2 - C (4 * ((k : ℚ) + 1) * (4 * (k : ℚ) + 5)) * (G4trunc n (k + 1))⁻¹)⁻¹)⁻¹

/-- Depth-`n` truncation of `G(k)` in expansion 5. -/
noncomputable def G5trunc : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | n + 1, k =>
    1 + X ^ 2 * (C ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3)) -
      C ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) ^ 2) *
        (C (2 * (k : ℚ) + 3) - C (2 * (k : ℚ) + 2) * (G5trunc n (k + 1))⁻¹)⁻¹)⁻¹

/-- Depth-`n` truncation of `U(k)` in expansion 6. -/
noncomputable def U6trunc : ℕ → ℕ → PowerSeries ℚ
  | 0, k => C (4 * (k : ℚ) + 2)
  | n + 1, k =>
    C (4 * (k : ℚ) + 2) - X ^ 2 * (U6trunc n (k + 1))⁻¹

theorem main :
    (∀ m n : ℕ, m ≤ 4 * n + 1 →
      coeff m (sinSeries * cosSeries⁻¹ + cosSeries⁻¹) =
        coeff m (1 + X * (U1trunc n 0)⁻¹)) ∧
    (∀ m n : ℕ, m ≤ 2 * n + 4 →
      coeff m (1 - sinSeries)⁻¹ =
        coeff m (1 + X * (1 - X + X ^ 2 * (G2trunc n 0)⁻¹)⁻¹)) ∧
    (∀ m n : ℕ, m ≤ 2 * n + 4 →
      coeff m (1 - sinSeries)⁻¹ =
        coeff m (1 - X * (1 + X ^ 2 * (G3trunc n 0)⁻¹)⁻¹)⁻¹) ∧
    (∀ m n : ℕ, m ≤ 4 * n + 2 →
      coeff m (1 - sinSeries)⁻¹ =
        coeff m (1 - X * G4trunc n 0)⁻¹) ∧
    (∀ m n : ℕ, m ≤ 2 * n + 2 →
      coeff m (1 - sinSeries)⁻¹ =
        coeff m (1 - X * G5trunc n 0)⁻¹) ∧
    (∀ m n : ℕ, m ≤ 2 * n + 2 →
      coeff m (sinSeries * cosSeries⁻¹ + cosSeries⁻¹) =
        coeff m (1 + C (2 : ℚ) * X * (U6trunc n 0 - X)⁻¹)) := by
  sorry

end OMA.S_oeis_a000111_c3
