-- corrects: oeis-a212344-c2
import Mathlib

/-!
# OEIS A212344: Marked mesh pattern coefficients and generating function identities

Source: https://oeis.org/A212344

OEIS A212344 defines `a(n)` (offset `3`) as the coefficient of `x^(n - 3)` in the
marked mesh pattern generating polynomial `Q_{n,132}^{(0,3,0,0)}(x)` over 132-avoiding
permutations of length `n`, and lists the following conjectures:
1. `a(n + 3) = 5 * C_n` (Catalan numbers, A000108), and `(n - 2) * a(n) = 2 * (2*n - 7) * a(n - 1)`.
2. Generating function: `5 * T(0)`, where `T(k) = 1 - x / (x - 1 / T(k + 1))` (continued fraction).
3. Generating function: `5 * (1 - sqrt(1 - 4*x)) / (2*x) = 10 / T(0)`, where
   `T(k) = 2*x*(2*k + 1) + (k + 2) - 2*x*(k + 2)*(2*k + 3) / T(k + 1)` (continued fraction).

## How `oeis-a212344-c3` corrects `oeis-a212344-c2`

Edition `oeis-a212344-c2` faithfully encoded `a(n)` via 132-avoiding permutations and
quadrant marked mesh patterns and proved `a(n + 3) = 5 * catalan n` together with the
recurrence, but omitted the generating function identity with `sqrt(1 - 4*x)` and both
continued fraction identities.

This edition keeps the combinatorial encoding from `oeis-a212344-c2` (explicitly defining
the polynomial `Q_{n,132}^{(0,3,0,0)}(x)` and extracting its `x^(n - 3)` coefficient `a(n)`),
reuses the formal continued-fraction formulation from `oeis-a212344` for the second
continued fraction, and states the complete OEIS A212344 package:
- the Catalan formula and linear recurrence for `a(n)`,
- the algebraic equation and existence/uniqueness of both formal power series continued
  fraction tail sequences for `gfSeries = ∑_{n ≥ 0} a(n + 3) X^n`, and
- the analytic generating function `5 * (1 - Real.sqrt (1 - 4*x)) / (2*x)` on `|x| < 1/4`
  together with convergence (and non-vanishing denominators) of the finite convergents
  of both continued fractions on `|x| < 1/4`.
-/

namespace OMA.S_oeis_a212344_c3

/-- Writing a permutation in one-line notation, split at the middle entry of a potential
132 occurrence: `Avoids132 w` holds iff there are no indices `i < j < k` with
`w[i] < w[k] < w[j]`. Adapted from `oeis-a212344-c2`. -/
def Avoids132 (w : List ℕ) : Prop :=
  ∀ (l : List ℕ) (y : ℕ) (r : List ℕ), w = l ++ y :: r →
    ∀ x ∈ l, ∀ z ∈ r, x < z → z < y → False

/-- Count matches of the quadrant marked mesh pattern `MMP(0,3,0,0)`, scanning the word
with prefix `p` of earlier entries. Quadrant II (northwest) contains earlier entries
strictly greater than `y`. Adapted from `oeis-a212344-c2`. -/
def matchesNW (p : List ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: r =>
    (if 3 ≤ (p.filter (fun x => y < x)).length then 1 else 0) +
      matchesNW (p ++ [y]) r

open Classical in
/-- The marked mesh pattern generating polynomial `Q_{n,132}^{(0,3,0,0)}(x)` over
132-avoiding permutations of `{0, ..., n - 1}`. -/
noncomputable def Q (n : ℕ) : Polynomial ℕ :=
  ∑ w ∈ (List.range n).permutations.toFinset.filter Avoids132,
    Polynomial.X ^ matchesNW [] w

/-- OEIS A212344 (offset `3`): the coefficient of `x^(n - 3)` in `Q_{n,132}^{(0,3,0,0)}(x)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Q n).coeff (n - 3)

/-- The offset-0 formal power series generating function `∑_{n ≥ 0} a(n + 3) X^n`. -/
noncomputable def gfSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a (n + 3) : ℚ)

/-- The closed-form analytic generating function `5 * (1 - sqrt(1 - 4*x)) / (2*x)`
with its removable singularity at `x = 0` filled by `5`. -/
noncomputable def gfReal (x : ℝ) : ℝ :=
  if x = 0 then 5 else 5 * (1 - Real.sqrt (1 - 4 * x)) / (2 * x)

/-- Formal power series recurrence for the first continued fraction
`T(k) = 1 - x / (x - 1 / T(k + 1))` in cleared-denominator form, with `T(k)(0) ≠ 0`. -/
def IsCF1 (T : ℕ → PowerSeries ℚ) : Prop :=
  ∀ k : ℕ,
    PowerSeries.coeff 0 (T k) ≠ 0 ∧
    (PowerSeries.X * T (k + 1) - 1) * (T k - 1) = -(PowerSeries.X * T (k + 1))

/-- Formal power series recurrence for the second continued fraction
`T(k) = 2*x*(2*k + 1) + (k + 2) - 2*x*(k + 2)*(2*k + 3) / T(k + 1)`
in cleared-denominator form, with `T(k)(0) = k + 2`. Adapted from `oeis-a212344`. -/
def IsCF2 (T : ℕ → PowerSeries ℚ) : Prop :=
  ∀ k : ℕ,
    PowerSeries.coeff 0 (T k) = (k : ℚ) + 2 ∧
    T k * T (k + 1) =
      (PowerSeries.C ((k : ℚ) + 2) + PowerSeries.C (2 * (2 * (k : ℚ) + 1)) * PowerSeries.X) *
        T (k + 1) -
      PowerSeries.C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * PowerSeries.X

/-- Depth-`N` convergent `T_N(0)` of the first continued fraction
`T(k) = 1 - x / (x - 1 / T(k + 1))`, truncated at `T_N(N) = 1`. -/
noncomputable def cf1Conv (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | N + 1 => 1 - x / (x - 1 / cf1Conv x N)

/-- Finite truncation of the second continued fraction
`T(k) = 2*x*(2*k + 1) + (k + 2) - 2*x*(k + 2)*(2*k + 3) / T(k + 1)`:
`cf2Tail x m k` expands `m` further levels starting at index `k`,
stopping at `T(k + m) = 2*x*(2*(k + m) + 1) + (k + m + 2)`. -/
noncomputable def cf2Tail (x : ℝ) : ℕ → ℕ → ℝ
  | 0, k => 2 * x * (2 * (k : ℝ) + 1) + ((k : ℝ) + 2)
  | m + 1, k =>
      2 * x * (2 * (k : ℝ) + 1) + ((k : ℝ) + 2) -
        2 * x * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) / cf2Tail x m (k + 1)

/-- Full resolution of the conjectures in OEIS A212344:
1. `a(n + 3) = 5 * catalan n` for all `n`.
2. `(n - 2) * a(n) = 2 * (2 * n - 7) * a(n - 1)` for all `n ≥ 4`.
3. The formal power series generating function `gfSeries` satisfies
   `X * gfSeries^2 - 5 * gfSeries + 25 = 0`.
4. The first continued fraction recurrence `IsCF1` has a formal power series solution `T`,
   and every solution satisfies `gfSeries = 5 * T 0`.
5. The second continued fraction recurrence `IsCF2` has a formal power series solution `T`,
   and every solution satisfies `gfSeries * T 0 = 10`.
6. For every real `x` with `|x| < 1 / 4`, the power series `∑_{n ≥ 0} a(n + 3) * x^n`
   converges to `gfReal x` (`= 5 * (1 - Real.sqrt (1 - 4 * x)) / (2 * x)` for `x ≠ 0`),
   all intermediate denominators in both continued fractions are nonzero,
   `5 * cf1Conv x N → gfReal x`, and `10 / cf2Tail x N 0 → gfReal x`. -/
theorem main :
    (∀ n : ℕ, a (n + 3) = 5 * catalan n) ∧
    (∀ n : ℕ, 4 ≤ n → (n - 2) * a n = 2 * (2 * n - 7) * a (n - 1)) ∧
    (PowerSeries.X * gfSeries ^ 2 - PowerSeries.C 5 * gfSeries + PowerSeries.C 25 = 0) ∧
    ((∃ T : ℕ → PowerSeries ℚ, IsCF1 T) ∧
      ∀ T : ℕ → PowerSeries ℚ, IsCF1 T → gfSeries = PowerSeries.C 5 * T 0) ∧
    ((∃ T : ℕ → PowerSeries ℚ, IsCF2 T) ∧
      ∀ T : ℕ → PowerSeries ℚ, IsCF2 T → gfSeries * T 0 = PowerSeries.C 10) ∧
    (∀ x : ℝ, |x| < 1 / 4 →
      HasSum (fun n : ℕ => (a (n + 3) : ℝ) * x ^ n) (gfReal x) ∧
      (∀ N : ℕ, cf1Conv x N ≠ 0 ∧ x - 1 / cf1Conv x N ≠ 0) ∧
      Filter.Tendsto (fun N => 5 * cf1Conv x N) Filter.atTop (nhds (gfReal x)) ∧
      (∀ m k : ℕ, cf2Tail x m k ≠ 0) ∧
      Filter.Tendsto (fun N => 10 / cf2Tail x N 0) Filter.atTop (nhds (gfReal x))) := by
  sorry

end OMA.S_oeis_a212344_c3
