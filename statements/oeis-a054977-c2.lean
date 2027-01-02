-- corrects: oeis-a054977
import Mathlib

/-!
# A054977 : a(0) = 2, a(n) = 1 for n >= 1, and four places where it occurs

Source: https://oeis.org/A054977
Credit: @pankajarm

## The entry
Name: 'a(0)=2, a(n)=1 for n >= 1.' Comments proved here:
'a(n) is also the continued fraction for (3+sqrt(5))/2.' (Enrique Pérez Herrero, May 16 2010);
'a(n) is also the denominator for odd Bernoulli Numbers.' and the formula 'a(n) = A027642(2*n+1)'
(Enrique Pérez Herrero, Jul 17 2010);
'The Akiyama-Tanigawa transform applied to a(n) yields a(n).' (Paul Curtz, Feb 04 2014);
'Decimal expansion of 19/90.' (Elmo R. Oliveira, Aug 09 2024).

## What is stated
This is BACKGROUND: four elementary claims of the comments, for all `n`, with `a` defined by the name
of the entry (offset 0).
1. The regular continued fraction of `(3 + √5) / 2`, as computed by Mathlib's algorithm
   `GenContFract.of`, has integer part `a 0`, and for every `n` its `n`-th further term has
   numerator 1 and partial quotient `a (n + 1)`; so it is `[2; 1, 1, 1, ...]` and never stops.
2. The denominator of the Bernoulli number `B_(2n+1)` in lowest terms is `a n` (so 2 for `B_1 = -1/2` and
   1 afterwards, where the Bernoulli number is 0).
3. `∑ a(n) / 10^(n+1) = 19/90`; as every `a n` is a decimal digit, these are the digits after the
   decimal point of `19/90 = 0.2111...`.
4. The Akiyama-Tanigawa transform of `a` is `a`: start with the row `u_0(j) = a j`, put
   `u_(k+1)(j) = (j+1) (u_k(j) - u_k(j+1))`; then `u_k(0) = a k` for every `k`.

Not covered: the conjecture of Gilbreath and Proth, which the entry only mentions ('Arises in
Gilbreath-Proth conjecture; see A036262') and about which nothing is said here, and the remaining comments
and formulas of the entry.

## How it is settled
1. `(3+√5)/2` has integer part 2 and the reciprocal of its fractional part is the golden ratio, which has
integer part 1 and is the reciprocal of its own fractional part. 2. Mathlib knows that the odd
Bernoulli numbers after `B_1` vanish. 3. A geometric series. 4. From the second row on, the rows are
`1, 0, 0, ...`. All of this is known and elementary.

## Earlier work
The parent's `main` repeats the body of its definition, so it holds by `rfl` and says nothing (review
issue 160215 by jswiergo, supported by eltociear, drdedge and chalu72).
-/

namespace OMA.S_oeis_a054977_c2

/-- The sequence of the entry: `a 0 = 2` and `a n = 1` for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := if n = 0 then 2 else 1

/-- Row `k`, place `j` of the Akiyama-Tanigawa table with top row `u`. The transform of `u` is
the column `j = 0`. -/
def akiyamaTanigawa (u : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => u j
  | k + 1, j => (j + 1) * (akiyamaTanigawa u k j - akiyamaTanigawa u k (j + 1))

/-- Continued fraction of `(3 + √5) / 2`, denominators of odd-index Bernoulli numbers, decimal
expansion of `19/90`, and invariance under the Akiyama-Tanigawa transform. -/
theorem main :
    ((GenContFract.of ((3 + √5) / 2)).h = (a 0 : ℝ) ∧
      ∀ n : ℕ, (GenContFract.of ((3 + √5) / 2)).s.get? n = some ⟨1, (a (n + 1) : ℝ)⟩) ∧
    (∀ n : ℕ, (bernoulli (2 * n + 1)).den = a n) ∧
    HasSum (fun n : ℕ => (a n : ℝ) / 10 ^ (n + 1)) (19 / 90) ∧
    (∀ k : ℕ, akiyamaTanigawa (fun n => (a n : ℤ)) k 0 = a k) := by
  sorry

end OMA.S_oeis_a054977_c2
