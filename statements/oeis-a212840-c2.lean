-- corrects: oeis-a212840
import Mathlib

/-!
# A212840: 0..n arrays of length 7 with 0 never adjacent to n, counted

Source: https://oeis.org/A212840
Credit: @pankajarm

The entry. A212840 (offset 1), Number of 0..n arrays of length 7 with 0 never adjacent to n.
Data 2, 577, 8042, 49835, ... Empirical (R. H. Hardin) a(n) = n^7 + 7*n^6 + 9*n^5 - 15*n^4 -
13*n^3 + 15*n^2 - n - 1; G.f. (conjecture, Colin Barker, Jul 21 2018) with denominator (1 - x)^8.

Earlier edition. The parent oeis-a212840 (no author is named in its file; its proof is on the
upstream default branch) defines a(n) by enumerating words over a coded alphabet (`Letter`,
`choices`, `words` and `a` below, word for word; low codes 0, high codes n, inside i codes i + 1)
and proves the polynomial, the recurrence and the g.f. identity. The source clause it leaves out
is the count itself: that a(n) counts the arrays named in the entry (the code is explained only
in its module comment). The first conjunct below supplies it; the second is the parent's statement
word for word; only the first is new.

What is stated. A 0..n array of length 7 is `x : Fin 7 → Fin (n + 1)`. `count n` is the number of
arrays with no adjacent pair (x i, x (i + 1)) equal to (0, n) or (n, 0). For `n = 0` every adjacent
pair is (0, 0) = (0, n), so `count 0 = 0 = a 0`. (1) `count n = a n` for every `n`. (2) The
parent's identities.

Earlier work. No Lean count of these arrays was found on the lanes' branches or in the upstream
files read on 2027-01-01; the proof of (1) is new (arrays counted by last entry, grouped into the
classes 0, n and the rest, which gives the polynomial of the parent's first identity).
-/

namespace OMA.S_oeis_a212840_c2
open PowerSeries

inductive Letter where
  | low
  | high
  | inside (i : ℕ)
  deriving DecidableEq

def choices (m : ℕ) (previous : Option Letter) : List Letter :=
  let interior := (List.range m).map Letter.inside
  match previous with
  | some .low => .low :: interior
  | some .high => .high :: interior
  | _ => .low :: .high :: interior

def words (m : ℕ) : ℕ → Option Letter → List (List Letter)
  | 0, _ => [[]]
  | k+1, p => (choices m p).flatMap fun q => (words m k (some q)).map (q :: ·)

def a : ℕ → ℕ
  | 0 => 0
  | m+1 => (words m 7 none).length

/-- Coefficients of Barker's numerator, indexed from the constant term. -/
def numerator : ℕ → ℤ
  | 0 => 0
  | 1 => 2
  | 2 => 561
  | 3 => 3482
  | 4 => 1543
  | 5 => -682
  | 6 => 151
  | 7 => -18
  | 8 => 1
  | _+9 => 0

/-- The number of 0..n arrays of length 7 in which 0 is never adjacent to n. -/
noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {x : Fin 7 → Fin (n + 1) // ∀ i j : Fin 7, j.val = i.val + 1 →
    ¬ ((x i).val = 0 ∧ (x j).val = n) ∧ ¬ ((x i).val = n ∧ (x j).val = 0)}

theorem main :
    (∀ n : ℕ, count n = a n) ∧
    ((∀ m : ℕ, let n : ℤ := (m : ℤ) + 1
        (a (m+1) : ℤ) = n^7 + 7*n^6 + 9*n^5 - 15*n^4 - 13*n^3 + 15*n^2 - n - 1) ∧
      (∀ m : ℕ, (a (m+9) : ℤ) = 8*a (m+8) - 28*a (m+7) + 56*a (m+6) - 70*a (m+5)
        + 56*a (m+4) - 28*a (m+3) + 8*a (m+2) - a (m+1)) ∧
      (1-X)^8 * PowerSeries.mk (fun n => (a n : ℤ)) = PowerSeries.mk numerator) := by
  sorry

end OMA.S_oeis_a212840_c2
