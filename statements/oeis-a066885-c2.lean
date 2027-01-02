-- corrects: oeis-a066885
import Mathlib

/-!
# A066885 : a(n) = (prime(n)^2 + 1)/2, its infinite product 2/3, and square terms

Source: https://oeis.org/A066885
Credit: @pankajarm

## The entry
Name: 'a(n) = (prime(n)^2 + 1)/2.' (offset 2). Formulas and comments proved here:
'Product_{n>=2} (1 - 1/a(n)) = 2/3.' (Amiram Eldar, Jun 03 2022);
'If a(n) is a square c^2, then prime(n) is an NSW prime (A088165) and a prime RMS number (A140480).'
(Ctibor O. Zizka, Aug 26 2008);
'a(n) mod 4 = 1.' (Altug Alkan, Apr 08 2016);
'a(n) is the average of the numbers from 1 to prime(n)^2.' (first comment, Enoch Haga).

## What is stated
This is BACKGROUND: claims made by the entry itself, for all `n ≥ 2`, with `a n` defined by the name as
a rational number, so that no rounded division occurs. `prime n` is the `n`-th prime with
`prime 1 = 2`.
1. `a 2 = 5`, `a 3 = 13`, `a 4 = 25`, as in the data.
2. The partial products of `1 - 1/a(n)` over `n = 2, ..., N` tend to `2/3`.
3. If `a n = c^2` for an integer `c`, then `prime n` is an NSW number, that is, a term of the
   sequence `1, 7, 41, 239, ...` with `s(m+2) = 6 s(m+1) - s(m)`, and the mean of the squares of the
   divisors of `prime n` is `c^2`, so the root mean square of its divisors is the integer `|c|`.
4. `a n` is an integer of the form `4 k + 1`.
5. `a n` is the average of the integers from 1 to `prime(n)^2`.

Not covered: Haga's conjecture, which the entry mentions through a link (that the square filled with
`1, ..., p^2` contains `p` primes, one in every row and column); nothing is claimed about the existence of such
primes. Nor is it said whether infinitely many `a n` are squares.

## How it is settled
2. For a prime `p` the factor `1 - 2/(p^2+1)` equals `(1 - p^-2)^2 / (1 - p^-4)`, so the Euler products
of the zeta function give `ζ(4)/ζ(2)^2 = 2/5` for the product over all primes; dividing by the factor
`3/5` of `p = 2` leaves `2/3`. 3. Descent for `x^2 + 1 = 2 y^2` by `(x, y) ↦ (3x - 4y, 3y - 2x)`.
4 and 5 are elementary. All of this is known.

## Earlier work
The parent states that `p` primes of the square, one in every row and column, have mean
`(p^2+1)/2`. That holds for any such `p` entries, prime or not, so it is a trivial identity and not
the conjecture of Haga (review issue 117015 by jswiergo, confirmed by K0-3A and tox5tox5).
-/

namespace OMA.S_oeis_a066885_c2

/-- The `n`-th prime for `n ≥ 1`, with `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The sequence of the entry, offset 2, as a rational number. -/
noncomputable def a (n : ℕ) : ℚ := ((prime n : ℚ) ^ 2 + 1) / 2

/-- The NSW numbers `1, 7, 41, 239, ...` (A002315). -/
def nsw : ℕ → ℤ
  | 0 => 1
  | 1 => 7
  | m + 2 => 6 * nsw (m + 1) - nsw m

/-- First values, the infinite product, square terms, the residue modulo 4, and the average. -/
theorem main :
    (a 2 = 5 ∧ a 3 = 13 ∧ a 4 = 25) ∧
    Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 2 N, (1 - 1 / a n)) Filter.atTop
      (nhds (2 / 3)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ c : ℤ, a n = (c : ℚ) ^ 2 →
      (∃ m : ℕ, nsw m = prime n) ∧
        (∑ d ∈ (prime n).divisors, (d : ℚ) ^ 2) / (prime n).divisors.card = (c : ℚ) ^ 2) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, a n = 4 * k + 1) ∧
    (∀ n : ℕ, 2 ≤ n →
      a n = (∑ i ∈ Finset.Icc 1 (prime n ^ 2), (i : ℚ)) / (prime n : ℚ) ^ 2) := by
  sorry

end OMA.S_oeis_a066885_c2
