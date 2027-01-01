-- corrects: oeis-a268898
import Mathlib

/-!
# A268898: n X 2 arrays over 0..2 with exactly one adjacent pair totalling two, counted on the arrays

Source: https://oeis.org/A268898
Credit: completing edition by @pankajarm (former edition by @KoaOkano and @amtamaddon).

**The entry.** A268898 (R. H. Hardin, Feb 15 2016), offset 1: Number of n X 2 0..2 arrays with
some element plus some horizontally or antidiagonally adjacent neighbor totalling two exactly once.
Data 3, 36, 240, 1344, 6912, 33792, 159744, ... Formula section:
  Empirical: a(n) = 8*a(n-1) - 16*a(n-2).
  Conjectures from Colin Barker, Jan 16 2019: (Start)
  G.f.: 3*x*(1 + 4*x) / (1 - 4*x)^2.
  a(n) = 4^(n-1) * (6*n-3).
  (End)

**What is stated.** Scope: the three formulas of the entry, for the number of arrays named in
the entry. An n X 2 array over 0..2 is a map `x : Fin n → Fin 2 → Fin 3`, `x i j` being the
entry in row `i` and column `j` (both counted from 0). Its horizontally adjacent pairs are the
two entries `x i 0`, `x i 1` of each row `i`; its antidiagonally adjacent pairs are `x i 1` and
`x i' 0` with `i' = i + 1` (an entry and the entry below and to its left; the other diagonal
gives the same count, by exchanging the two columns). `pairsTotallingTwo n x` is the number of
these unordered pairs whose entries sum to 2, and `a n` is the number of arrays with exactly one
such pair. The theorem is the former edition's `main`, word for word, now about this count: the
recurrence (written for all n, shifted so that every index is at least 1), the generating
function (with the denominator cleared, in the rationals) and the closed form (shifted by one,
a(n+1) = 4^n (6n+3), so that the exponent is a natural number).

**Empty case.** For n = 0 there is exactly one array, the empty one; it has no adjacent pair, so
no pair totals two and `a 0 = 0`. This is the constant term 0 of the generating function, as in
the entry (whose series starts at x^1).

**Earlier edition.** The former edition oeis-a268898 (statement by @KoaOkano, proof by
@amtamaddon, both merged on upstream main) defines a(n) by its own recursion `count`, over the
word of length 2n of the entries read row by row, and proves the three formulas for that
recursion; it does not define the arrays or count them. This edition keeps its theorem word for
word and states it for the number of arrays named in the entry. The proof follows the former
edition's closed-form argument and reuses its generating-function step, with credit.

**Earlier work.** The formulas are Hardin's empirical recurrence and Colin Barker's conjectures
(Jan 16 2019) in the entry. No Lean proof of them for the arrays themselves was found (the site's
list of taken corrected editions built 2027-01-01, the upstream statements and proofs folders,
chalu72's branch list, PythonProgrammer77's research branches, and our lanes' branches). New
here is only the Lean proof for the count of arrays.
-/

namespace OMA.S_oeis_a268898_c2

open PowerSeries

/-- The number of horizontally or antidiagonally adjacent pairs of the `n X 2` array `x` whose
entries total two: the pairs `x i 0`, `x i 1` of each row `i`, and the pairs `x i 1`, `x i' 0`
with `i' = i + 1`. -/
def pairsTotallingTwo (n : ℕ) (x : Fin n → Fin 2 → Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => (x i 0 : ℕ) + (x i 1 : ℕ) = 2)).card +
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      (p.2 : ℕ) = (p.1 : ℕ) + 1 ∧ (x p.1 1 : ℕ) + (x p.2 0 : ℕ) = 2)).card

/-- A268898(n): the number of `n X 2` arrays over `0..2` with exactly one horizontally or
antidiagonally adjacent pair totalling two (`a 0 = 0`: the empty array has no pair). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 2 → Fin 3 => pairsTotallingTwo n x = 1)).card

/-- The former edition's theorem, word for word, for the number of arrays. -/
theorem main :
    (∀ n : ℕ, a (n+3)+16*a (n+1)=8*a (n+2)) ∧
    ((1-4*X)^2*(PowerSeries.mk (fun n => (a n : ℚ))) = 3*X*(1+4*X)) ∧
    ∀ n : ℕ, a (n+1) = 4^n*(6*n+3) := by
  sorry

end OMA.S_oeis_a268898_c2
