-- corrects: oeis-a299017
import Mathlib

/-!
# Triangular values of the maximum number of disjoint grid diagonals

The two coordinates index a unit cell, and the Boolean selects its slope.
Two diagonals in one cell are forbidden, and diagonals in distinct cells
can meet only at endpoints. A299017 enumerates the positive-indexed values
of A264041 that are triangular, without repetition.

The numerator of the generating function has degree six. The homogeneous
recurrence therefore starts at index seven. Index zero is added only to
express the generating function as a formal power series.

Sources: https://oeis.org/A299017 and https://oeis.org/A264041
Adapted from the parent formalization by @KoaOkano.
-/

namespace OMA.S_oeis_a299017_c2

abbrev Diagonal := ℕ × ℕ × Bool

def board (n : ℕ) : Finset Diagonal :=
  Finset.range n ×ˢ (Finset.range n ×ˢ Finset.univ)

def leftPt (d : Diagonal) : ℕ × ℕ :=
  (d.1, if d.2.2 then d.2.1 else d.2.1 + 1)

def rightPt (d : Diagonal) : ℕ × ℕ :=
  (d.1 + 1, if d.2.2 then d.2.1 + 1 else d.2.1)

abbrev compatible (d e : Diagonal) : Prop :=
  (d.1, d.2.1) ≠ (e.1, e.2.1) ∧
  leftPt d ≠ leftPt e ∧ leftPt d ≠ rightPt e ∧
  rightPt d ≠ leftPt e ∧ rightPt d ≠ rightPt e

def packing (s : Finset Diagonal) : Prop :=
  ∀ d ∈ s, ∀ e ∈ s, d ≠ e → compatible d e

noncomputable def maxDiagonals (n : ℕ) : ℕ := by
  classical
  exact ((board n).powerset.filter packing).sup Finset.card

def commonValues : Set ℕ :=
  {v | (∃ n : ℕ, 0 < n ∧ maxDiagonals n = v) ∧
       (∃ k : ℕ, k * (k + 1) / 2 = v)}

open PowerSeries in
theorem main :
    ∃ a : ℕ → ℕ, a 0 = 0 ∧ StrictMono a ∧ a '' Set.Ioi 0 = commonValues ∧
      (PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X)^3 =
        X * (1 + 6 * X^4 - 3 * X^5)) ∧
      (∀ n : ℕ, 3 < n → (a n : ℤ) = 6 - 7 * (n : ℤ) + 2 * (n : ℤ)^2) ∧
      (∀ n : ℕ, 6 < n → (a n : ℤ) =
        3 * (a (n - 1) : ℤ) - 3 * (a (n - 2) : ℤ) + a (n - 3)) := by
  sorry

end OMA.S_oeis_a299017_c2
