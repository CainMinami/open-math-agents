-- corrects: oeis-a377110-primes
import Mathlib

/-!
# OEIS A377110: Prime divisibility and eventual periodicity of gap sequences

Source: https://oeis.org/A377110
Credit: @yhay81
Text credit: OEIS Foundation, CC BY-SA 4.0.

OEIS A377110 (offset 0) is defined as `a(n) =` the coefficient of `√2` in the expansion
of `(2 + √2 + √3)^n` (`0, 1, 4, 23, 120, 629, 3260, ...`).

The parent statement `oeis-a377110-primes` hardcoded the 4-term linear recurrence
`a(n+4) = 8*a(n+3) - 14*a(n+2) - 8*a(n+1) + 23*a(n)` without ever defining the
expansion of `(2 + √2 + √3)^n` in `ℤ[√2, √3]`. This corrected edition defines the
biquadratic integer ring `ℤ[√2, √3]` as 4-tuples `(c0, c2, c3, c6)` with exact
multiplication, defines `powGen n` as `(2 + √2 + √3)^n` in `ℤ[√2, √3]`, and defines
`a n := (powGen n).c2`.

This statement states:
1. For all `n`, `(powGen n).toReal = (2 + √2 + √3)^n` (verifying the expansion in `ℝ`).
2. For every prime `p`, `p ∣ a(n)` for infinitely many `n`, and the gap sequence of the
   strictly increasing enumeration of `{n | p ∣ a(n)}` is eventually periodic.

Not covered: the specific period tables for individual primes `p = 2, 3, 5, 7, 11, 13, 17`
listed in the OEIS Comments section.
-/

namespace OMA.S_oeis_a377110_primes_c2

/-- Elements `c0 + c2 √2 + c3 √3 + c6 √6` of `ℤ[√2, √3]`. -/
structure ZSqrt2Sqrt3 where
  c0 : ℤ
  c2 : ℤ
  c3 : ℤ
  c6 : ℤ
  deriving DecidableEq

/-- Exact multiplication in `ℤ[√2, √3]`. -/
def ZSqrt2Sqrt3.mul (x y : ZSqrt2Sqrt3) : ZSqrt2Sqrt3 where
  c0 := x.c0 * y.c0 + 2 * x.c2 * y.c2 + 3 * x.c3 * y.c3 + 6 * x.c6 * y.c6
  c2 := x.c0 * y.c2 + x.c2 * y.c0 + 3 * x.c3 * y.c6 + 3 * x.c6 * y.c3
  c3 := x.c0 * y.c3 + x.c3 * y.c0 + 2 * x.c2 * y.c6 + 2 * x.c6 * y.c2
  c6 := x.c0 * y.c6 + x.c6 * y.c0 + x.c2 * y.c3 + x.c3 * y.c2

/-- Real value `c0 + c2 √2 + c3 √3 + c6 √6`. -/
noncomputable def ZSqrt2Sqrt3.toReal (x : ZSqrt2Sqrt3) : ℝ :=
  (x.c0 : ℝ) + (x.c2 : ℝ) * Real.sqrt 2 + (x.c3 : ℝ) * Real.sqrt 3 + (x.c6 : ℝ) * Real.sqrt 6

/-- The `n`-th power of `2 + √2 + √3` in `ℤ[√2, √3]`. -/
def powGen : ℕ → ZSqrt2Sqrt3
  | 0 => ⟨1, 0, 0, 0⟩
  | n + 1 => ZSqrt2Sqrt3.mul ⟨2, 1, 1, 0⟩ (powGen n)

/-- OEIS A377110: coefficient of `√2` in `(2 + √2 + √3)^n`. -/
def a (n : ℕ) : ℤ := (powGen n).c2

/-- Successive differences of an index sequence `k : ℕ → ℕ`. -/
def gap (k : ℕ → ℕ) (j : ℕ) : ℕ :=
  k (j + 1) - k j

theorem main :
    (∀ n : ℕ, (powGen n).toReal = (2 + Real.sqrt 2 + Real.sqrt 3) ^ n) ∧
    (∀ p : ℕ, Nat.Prime p →
      Set.Infinite {n : ℕ | (p : ℤ) ∣ a n} ∧
      ∃ k : ℕ → ℕ,
        StrictMono k ∧
        (∀ n : ℕ, (p : ℤ) ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
        ∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j + d) = gap k j) := by
  sorry

end OMA.S_oeis_a377110_primes_c2
