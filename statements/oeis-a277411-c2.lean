-- corrects: oeis-a277411
import Mathlib

/-!
# Formulas for column 1 of A277410 (from the defining bivariate e.g.f. equation)

Source: https://oeis.org/A277411 and https://oeis.org/A277410
(Paul D. Hanna, A277410 and A277411, Oct 2016; conjectures by Colin Barker, Nov 04 2016.)

Parent issue: The parent statement `statements/oeis-a277411.lean` (flagged 2026-12-15;
open PRs #41859 and #45112 touch only `proofs/oeis-a277411.lean`; the parent file carries
no `Credit:` header) defines `a n` directly from the derived single-variable recursions
`base` and `linear`, omitting the defining bivariate e.g.f. functional equation of A277410
`A(x - y G(x, y), y) = x + (1 - y) G(x, y)` (with `G = ∫ A dx`) and leaving the reduction
from A277410 to `base`/`linear` unstated.

What is stated here (in `theorem main`):
1. Parent statement verbatim: the three Barker conjectures (rational generating function
   `gf * ((1 - X)^3 * (1 - 2 * X)) = X^2 * (3 - 2 * X)`, order-4 linear recurrence for `n > 4`,
   and closed form `(8 * (2^n - 1) - n * (n + 7)) / 2` for `n ≥ 1`) for the parent's `a` and `gf`.
2. Existence and uniqueness of the bivariate formal power series `A : MvPowerSeries (Fin 2) ℚ`
   satisfying A277410's defining functional equation
   `A(x - y * intX A, y) = x + (1 - y) * intX A`, where `intX` denotes formal integration in `x`
   with zero `x^0` term (no extra initial conditions are needed: `A(0, y) = 0` and
   `[x^1 y^0] A = 1` follow automatically).
3. For every `A` satisfying `IsA277410 A`:
   - support / triangle property: `T A n k = 0` whenever `n = 0` or `n ≤ k`, and `T A 1 0 = 1`;
   - exact reduction: `T A (n + 1) 1 = a n` for all `n ≥ 1` (and `T A 1 1 = 0 = a 0`);
   - all three Barker conjectures directly for the true A277410 column-1 sequence
     `n ↦ T A (n + 1) 1` (with zero-extension at `n = 0` for the ordinary generating function).

Conventions: `x = MvPowerSeries.X 0`, `y = MvPowerSeries.X 1`, `T A n k = n! * [x^n y^k] A`.
Not covered: formulas (1)-(4) of A277410 (series reversion and Lagrange-inversion forms),
columns `k ≥ 2` of A277410, and A277412.

Credit: @yhay81
-/

namespace OMA.S_oeis_a277411_c2

def base : ℕ → ℕ
  | 0 => 0
  | m + 1 => base m + (if m = 0 then 1 else 0)

def productTerm (r i : ℕ) : ℕ :=
  r.choose i * (base i - (if i = 1 then 1 else 0)) * base (r - i)

def linear : ℕ → ℕ
  | 0 => 0
  | m + 1 => linear m + ∑ i ∈ Finset.range (m + 2), productTerm (m + 1) i

def a (n : ℕ) : ℕ := linear (n + 1)

def gf : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

/-- Exponent vector `(n, k)` for `x^n y^k` in `MvPowerSeries (Fin 2) ℚ`. -/
noncomputable def exp2 (n k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 k

/-- Formal integration with respect to `x = X 0`, with zero `x^0` coefficient. -/
noncomputable def intX (A : MvPowerSeries (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ :=
  fun e =>
    if e 0 = 0 then 0
    else MvPowerSeries.coeff (e - Finsupp.single 0 1) A / (e 0 : ℚ)

/-- The defining bivariate e.g.f. functional equation of OEIS A277410:
`A(x - y * G(x, y), y) = x + (1 - y) * G(x, y)` where `G = ∫ A dx`. -/
def IsA277410 (A : MvPowerSeries (Fin 2) ℚ) : Prop :=
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  A.subst ![x - y * intX A, y] = x + (1 - y) * intX A

/-- Triangle entry `T(n, k) = n! * [x^n y^k] A(x, y)`. -/
noncomputable def T (A : MvPowerSeries (Fin 2) ℚ) (n k : ℕ) : ℚ :=
  (n.factorial : ℚ) * MvPowerSeries.coeff (exp2 n k) A

/-- Ordinary generating function of column 1 of `A` (with zero constant term at `n = 0`). -/
noncomputable def col1GF (A : MvPowerSeries (Fin 2) ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else T A (n + 1) 1

theorem main :
    ((gf * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X)) =
        PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X)) ∧
      (∀ n : ℕ, 4 < n → (a n : ℚ) =
        5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)) ∧
      (∀ n : ℕ, 1 ≤ n → (a n : ℚ) =
        (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2)) ∧
    (∃! A : MvPowerSeries (Fin 2) ℚ, IsA277410 A) ∧
    (∀ A : MvPowerSeries (Fin 2) ℚ, IsA277410 A →
      (∀ n k : ℕ, (n = 0 ∨ n ≤ k) → T A n k = 0) ∧
      T A 1 0 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → T A (n + 1) 1 = (a n : ℚ)) ∧
      (col1GF A * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X)) =
        PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X)) ∧
      (∀ n : ℕ, 4 < n → T A (n + 1) 1 =
        5 * T A n 1 - 9 * T A (n - 1) 1 + 7 * T A (n - 2) 1 - 2 * T A (n - 3) 1) ∧
      (∀ n : ℕ, 1 ≤ n → T A (n + 1) 1 =
        (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2)) := by
  sorry

end OMA.S_oeis_a277411_c2
