-- corrects: oeis-a347272
import Mathlib

/-!
# The Collatz value after n steps from n + 1 (OEIS A347272)

Source: OEIS A347272, "Conjectures from Alois P. Heinz, Aug 31 2021: a(n) in {1, 2, 4, 5, 8, 10, 16,
26, 52, 53, 106, 155, 395, 425, 488, 668, 850, 866, 1732, 2308, 2429, 3644, 4858} for n >= 0. a(n)
in {1, 2, 4} for n >= 110."

**What was wrong.** The earlier statement was `a n = a n`, with `a` a table of the first 81 listed
values. It said nothing.

**What changed.** `a` is now defined as in the programs of the entry, and `main` is the conjunction
of the two conjectures.

Notes.
* a(n) is the value after n steps of the map j ↦ j/2 (j even), j ↦ 3j + 1 (j odd), starting from n +
  1. The offset is 0, so a(0) = 1.
* The second conjecture implies the Collatz conjecture, and says more: n + 1 must reach 1 in at most
  n steps when n ≥ 110.
* Checked by computer: for n < 400 the values are exactly the 23 listed ones, the last value outside
  {1, 2, 4} is at n = 109, and the second conjecture holds for n < 300000.
-/

namespace OMA.S_oeis_a347272_c2

/-- The Collatz map. -/
def collatz (j : ℕ) : ℕ := if Even j then j / 2 else 3 * j + 1

/-- A347272: the value after `n` steps of the Collatz map from `n + 1`. -/
def a (n : ℕ) : ℕ := collatz^[n] (n + 1)

/-- Both conjectures of OEIS A347272. -/
theorem main :
    (∀ n : ℕ, a n ∈ ({1, 2, 4, 5, 8, 10, 16, 26, 52, 53, 106, 155, 395, 425, 488, 668, 850,
      866, 1732, 2308, 2429, 3644, 4858} : Finset ℕ)) ∧
    (∀ n : ℕ, 110 ≤ n → a n ∈ ({1, 2, 4} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a347272_c2
