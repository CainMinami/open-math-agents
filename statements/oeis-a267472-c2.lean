-- corrects: oeis-a267472
import Mathlib

/-!
# A267472: length-4 arrays with no following elements larger than the first repeated value

Source: https://oeis.org/A267472
Credit: @pankajarm

The entry. A267472 (offset 1), Number of length-4 0..n arrays with no following elements larger
than the first repeated value. Data 12, 62, 204, 515, 1096, ... Empirical (R. H. Hardin) a(n) = n^4
+ (17/6)*n^3 + 4*n^2 + (19/6)*n + 1; G.f. (conjecture, Colin Barker, Feb 05 2018) x*(12 + 2*x +
14*x^2 - 5*x^3 + x^4) / (1 - x)^5.

Earlier edition. The parent oeis-a267472 (no author is named in its file; its proof is on the
upstream default branch) defines the sequence by a closed sum (`words` and `coeff` below, word for
word, with its helpers `shift` and `numerator`) and proves Barker's g.f. identity and the order-five
recurrence. The source clause it leaves out is the count itself: that `coeff n` counts the arrays
named in the entry (the sum is only argued in a comment). The first conjunct below supplies it; the
second is the parent's statement word for word; only the first is new.

What is stated. As the site says, an array has no following elements larger than the first
repeated value if it has no two equal adjacent entries, or, at the first index i with x_i =
x_(i+1), every later entry x_j (j > i + 1) is at most x_i; `Good` checks this, scanning from the
left. `count n` is the number of lists of length 4 with entries in 0..n that are `Good`. (1) `count
n = coeff n` for `n ≥ 1` (the offset is 1; `coeff 0 = 0` is the series' constant term). (2) The
parent's identities.

Earlier work. No Lean count of these arrays was found on the lanes' branches or in the upstream
files read on 2027-01-01; the proof of (1) is new (the indicator of `Good` on (a, b, c, d) is
summed letter by letter).
-/

namespace OMA.S_oeis_a267472_c2

/-- Fix the second letter b and sum over the first letter a. If a=b, each of
the final two letters lies in 0,...,b. Otherwise sum over the third letter c.
The last letter is bounded by b if c=b and is unrestricted otherwise. -/
def words (q : ℕ) : ℤ :=
  ∑ b ∈ Finset.range q, ∑ a ∈ Finset.range q,
    if a = b then ((b : ℤ) + 1)^2
    else ∑ c ∈ Finset.range q, if c = b then (b : ℤ) + 1 else (q : ℤ)

/-- The generating series starts at index one. -/
def coeff : ℕ → ℤ
  | 0 => 0
  | n+1 => words (n+2)

def shift (a : ℕ → ℤ) (j m : ℕ) := if j ≤ m then a (m-j) else 0

def numerator : ℕ → ℤ
  | 1 => 12 | 2 => 2 | 3 => 14 | 4 => -5 | 5 => 1 | _ => 0

/-- No following elements larger than the first repeated value: at the first pair of equal
adjacent entries, every later entry is at most the repeated value; a list with no equal adjacent
entries passes. -/
def Good : List ℕ → Prop
  | a :: b :: rest => if a = b then ∀ y ∈ rest, y ≤ a else Good (b :: rest)
  | _ => True

/-- The number of length-4 arrays with entries in 0..n that are `Good`. -/
noncomputable def count (n : ℕ) : ℕ :=
  Set.ncard {x : List ℕ | x.length = 4 ∧ (∀ y ∈ x, y ≤ n) ∧ Good x}

theorem main :
    (∀ n : ℕ, 1 ≤ n → (count n : ℤ) = coeff n) ∧
    (∀ m, coeff m - 5*shift coeff 1 m + 10*shift coeff 2 m
        - 10*shift coeff 3 m + 5*shift coeff 4 m - shift coeff 5 m = numerator m) ∧
      (∀ t, coeff (t+6) = 5*coeff (t+5) - 10*coeff (t+4) + 10*coeff (t+3)
        - 5*coeff (t+2) + coeff (t+1)) := by
  sorry

end OMA.S_oeis_a267472_c2
