-- corrects: oeis-a133552
import Mathlib

/-!
# A133552: binary words with at most 4 ones in every 6 adjacent bits, counted on the words

Source: https://oeis.org/A133552
Credit: completing edition by @pankajarm (former edition by @ecirak42).

**The entry.** A133552 (offset 0), by R. H. Hardin: Number of length n binary sequences with at
most 4 of every adjacent 6 bits set. Data 1, 2, 4, 8, 16, 31, 57, 109, 209, 401, ... Formula
section:
  Conjectures from Colin Barker, Feb 22 2018:
  G.f.: (1 + x + x^2 + x^3 + 2*x^4 + 2*x^5 - 2*x^6 - 3*x^7 - 2*x^8 - x^10 - x^11 + x^13 + x^14)
    / (1 - x - x^2 - x^3 - x^5 - 2*x^6 + 2*x^8 + 2*x^9 + x^12 - x^15).
  a(n) = a(n-1) + a(n-2) + a(n-3) + a(n-5) + 2*a(n-6) - 2*a(n-8) - 2*a(n-9) - a(n-12) + a(n-15)
    for n>14.

**What is stated.** A binary sequence of length n is a list `l : List Bool` of length n (`true`
for a set bit). The entry's data has a(5) = 31, so a word shorter than 6 bits is read as one
block of adjacent bits: the condition is that for each position, the (at most) six adjacent
bits ending there have at most four set bits (`Good l`: for every i ≤ n, the last six entries of
the first i entries of l contain at most four `true`). For n ≥ 6 every such block lies inside a
window of six adjacent bits, so this is the same as asking it of every window of six adjacent
bits. a(n) is the number of words of length n with `Good`. The theorem has two conjuncts, about
this count: Barker's recurrence, in the former edition's form (`deviation` of the terms from
index n on vanishes, for every n, which is the recurrence for n + 15 > 14), and his g.f. times
its denominator, coefficient by coefficient (`productCoeff` against `denominator` equals
`numeratorCoeff`), as in the former edition.

**Earlier edition.** The former edition (statement by @ecirak42, site PR 8704; proof by
@justusklocke-cloud, PR 9947; later proofs by @futurum-dev, PR 23697, and @BillyBlaz, PR 124447)
defines a(n) by a transfer count over the 32 states of the last five bits, started from five
zero bits, and proves Barker's two formulas for that count. This edition keeps those conjuncts
and states them for the words themselves.

**Earlier work.** No Lean proof of the count over the words was found (the site's issues and
pull requests for A133552, the public-repository lists); the former edition's Lean proofs are
about the transfer count. New here is only the Lean proof that the transfer count counts the
words.
-/

namespace OMA.S_oeis_a133552_c2

/-- For every position, the at most six adjacent bits ending there have at most four set bits. -/
def Good (l : List Bool) : Prop :=
  ∀ i ≤ l.length, ((l.take i).reverse.take 6).count true ≤ 4

/-- A133552: the number of binary words of length `n` with at most 4 of every 6 adjacent bits
set. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {l : List Bool | l.length = n ∧ Good l}

/-- The conjectured recurrence with every term moved to the left. The
argument f supplies consecutive terms from index n through n+15. -/
def deviation (f : Nat → Int) : Int :=
  f 15 - f 14 - f 13 - f 12 - f 10 - 2 * f 9 + 2 * f 7 + 2 * f 6 + f 3 - f 0

/-- Coefficient of the product of a polynomial and an ordinary power series.
The list gives the polynomial coefficients in ascending degree. -/
def productCoeff (f : Nat → Int) : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c * f 0
  | c :: cs, n + 1 => c * f (n + 1) + productCoeff f cs n

def denominator : List Int := [1,-1,-1,-1,0,-1,-2,0,2,2,0,0,1,0,0,-1]

def numeratorCoeff : Nat → Int
  | 0 | 1 | 2 | 3 | 13 | 14 => 1
  | 4 | 5 => 2
  | 6 | 8 => -2
  | 7 => -3
  | 10 | 11 => -1
  | _ => 0

/-- Barker's recurrence and generating function, for the number of words. -/
theorem main :
    (∀ n : Nat, deviation (fun j => (a (n + j) : Int)) = 0) ∧
    (∀ n : Nat, productCoeff (fun k => (a k : Int)) denominator n = numeratorCoeff n) := by
  sorry

end OMA.S_oeis_a133552_c2
