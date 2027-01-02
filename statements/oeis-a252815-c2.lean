-- corrects: oeis-a252815
import Mathlib

/-!
# A252815: distance-bounded n X 3 arrays, counted on the arrays

Source: https://oeis.org/A252815 (R. H. Hardin, 2014; Colin Barker)
Credit: completing edition by @pankajarm (former edition: statement on the site, proof by
@semyonfox).

**The entry.** A252815: number of n X 3 nonnegative integer arrays with upper left 0 and every
value within 2 of its city block distance from the upper left and every value increasing by 0 or 1
with every step right or down. Data 4, 17, 63, 187, 468, 1032, 2067, ... (offset 1). Barker
conjectured the g.f. x(4 - 11x + 28x^2 - 37x^3 + 27x^4 - 11x^5 + 2x^6)/(1 - x)^7 and the order-7
recurrence; these are the site question.

**The former edition** replaces each cell by its distance from the upper left minus its value,
lists the eight possible rows of the result (`rowHeights`), and defines a(n + 1) as a sum of
entries of the n-th power of their vertical transition matrix, started at the four rows that may
come first; a(0) = 0. It proves Barker's g.f. and recurrence for that definition. It does not
define the arrays that the entry counts.

**What is stated here.** An n X 3 array of nonnegative integers is `x : Fin n → Fin 3 → ℕ`, and
the city block distance of cell (i, j) from the upper left is i + j. `Admissible x` says that
the upper left entry is 0, that every entry is within 2 of i + j, and that every step right or
down increases the entry by 0 or 1. `count n` is the number of admissible arrays (a finite set).
`main` says that `count n = a n` for every n ≥ 1 (the entry's offset; for n = 0 the empty array is
the only one, while the former edition sets a(0) = 0), and then states the former edition's
theorem word for word.
-/

namespace OMA.S_oeis_a252815_c2

open Finset Matrix PowerSeries
open scoped PowerSeries

abbrev Row := Fin 8

def rowHeights : Row → ℕ × ℕ × ℕ :=
  ![(0,0,0), (0,0,1), (0,1,1), (0,1,2), (1,1,1), (1,1,2), (1,2,2), (2,2,2)]

def firstHeight (row : Row) : ℕ := (rowHeights row).1

def secondHeight (row : Row) : ℕ := (rowHeights row).2.1

def thirdHeight (row : Row) : ℕ := (rowHeights row).2.2

def firstRow (i : Fin 4) : Row := ⟨i.val, by have := i.isLt; omega⟩

def follows (old new : Row) : Prop :=
  firstHeight old ≤ firstHeight new ∧ firstHeight new ≤ firstHeight old + 1 ∧
  secondHeight old ≤ secondHeight new ∧ secondHeight new ≤ secondHeight old + 1 ∧
  thirdHeight old ≤ thirdHeight new ∧ thirdHeight new ≤ thirdHeight old + 1

instance (old new : Row) : Decidable (follows old new) := by
  unfold follows
  infer_instance

def transition : Matrix Row Row ℤ := fun old new => if follows old new then 1 else 0

def a : ℕ → ℤ
  | 0 => 0
  | n + 1 => ∑ i : Fin 4, ∑ row : Row, (transition ^ n) (firstRow i) row

/-- The rules of the entry for an n X 3 array of nonnegative integers. -/
def Admissible {n : ℕ} (x : Fin n → Fin 3 → ℕ) : Prop :=
  (∀ h : 0 < n, x ⟨0, h⟩ 0 = 0) ∧
    (∀ (i : Fin n) (j : Fin 3), x i j ≤ (i : ℕ) + j + 2 ∧ (i : ℕ) + j ≤ x i j + 2) ∧
    (∀ (i : Fin n) (j j' : Fin 3), (j' : ℕ) = j + 1 → x i j' = x i j ∨ x i j' = x i j + 1) ∧
    (∀ (i i' : Fin n) (j : Fin 3), (i' : ℕ) = i + 1 → x i' j = x i j ∨ x i' j = x i j + 1)

/-- A252815(n): the number of admissible n X 3 arrays. -/
noncomputable def count (n : ℕ) : ℕ := Set.ncard {x : Fin n → Fin 3 → ℕ | Admissible x}

theorem main :
    (∀ n : ℕ, 1 ≤ n → (count n : ℤ) = a n) ∧
    (((1-X)^7 : ℤ⟦X⟧) * mk a = X*(4-11*X+28*X^2-37*X^3+27*X^4-11*X^5+2*X^6)) ∧
    (∀ n : ℕ, 7 < n →
      a n = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+21*a (n-5)-7*a (n-6)+a (n-7)) := by
  sorry

end OMA.S_oeis_a252815_c2
