-- corrects: oeis-a328279
import Mathlib

/-!
# The generating function of OEIS A328279

Source: OEIS A328279, "Conjectures from Colin Barker, Dec 05 2019: G.f.: x*(1 + x + x^2 + x^3 -
8*x^4 - 8*x^5 - 8*x^6 - 8*x^7 - 18*x^8 + 154*x^9 + 72*x^10 + 72*x^11 + 72*x^12 - 294*x^13 + 80*x^14
+ 80*x^15 + 80*x^16 - 460*x^17) / ((1 - x)*(1 + x^4)*(1 - 10*x^4))."

**What was wrong.** The earlier statement asked for this generating function and also for the
printed recurrence "a(n) = a(n-1) + 9*a(n-4) - 9*a(n-5) + 10*a(n-8) - 10*a(n-9) for n>17". The two
contradict each other at n = 18: the recurrence gives 17642, the entry lists a(18) = 17182. The term
-460*x^18 of the numerator is the difference. So the conjunction was false.

**What changed.** Only the generating function is stated. It gives the recurrence for n > 18. The
printed range "n>17" is not repaired here, it is left out.

Notes.
* A329623(n) is the absolute difference of n and the concatenation of the sums of adjacent digits of
  n (`step`); with a single digit there is no sum and the concatenation counts as 0.
* A328279 lists, in increasing order, the smallest element of every cycle of this map, fixed points
  included. Only positive numbers count: the entry starts at a(1) = 1.
* The generating function is stated coefficient by coefficient after multiplication by its
  denominator 1 - x - 9x⁴ + 9x⁵ - 10x⁸ + 10x⁹. `lag n d` is the coefficient of xⁿ in x^d ∑ a(m) x^m.
* Checked by computer: the 40 listed terms satisfy it, and the terms below 300000 are right.
-/

namespace OMA.S_oeis_a328279_c2

/-- A329623: the absolute difference of `n` and the concatenated sums of its adjacent digits. -/
def step (n : ℕ) : ℕ :=
  let ds := (Nat.digits 10 n).reverse
  let sums := List.zipWith (· + ·) ds ds.tail
  let combined := sums.foldl (fun acc v => acc * (if v < 10 then 10 else 100) + v) 0
  Nat.dist n combined

/-- `v` is positive and the smallest element of a cycle of `step`. -/
def cycleMinimum (v : ℕ) : Prop :=
  0 < v ∧ ∃ r : ℕ, 0 < r ∧ step^[r] v = v ∧ ∀ i < r, v ≤ step^[i] v

/-- The sequence A328279, with `a 1 = 1`. -/
noncomputable def a (n : ℕ) : ℤ := Int.ofNat (Nat.nth cycleMinimum (n - 1))

/-- The coefficient of `xⁿ` in `x^d · ∑_{m ≥ 1} a(m) x^m`. -/
noncomputable def lag (n d : ℕ) : ℤ := if d < n then a (n - d) else 0

/-- The coefficients of the numerator of the generating function. -/
def numerator (n : ℕ) : ℤ :=
  ([0, 1, 1, 1, 1, -8, -8, -8, -8, -18, 154, 72, 72, 72, -294, 80, 80, 80, -460] :
    List ℤ).getD n 0

/-- The generating function conjectured in OEIS A328279. -/
theorem main :
    ∀ n : ℕ, lag n 0 - lag n 1 - 9 * lag n 4 + 9 * lag n 5 - 10 * lag n 8 + 10 * lag n 9 =
      numerator n := by
  sorry

end OMA.S_oeis_a328279_c2
