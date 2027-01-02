-- corrects: oeis-a265233
import Mathlib

/-!
# A265233: Mathar's recurrence for 3 X n arrays with n copies of 0..2, for n >= 4

Source: https://oeis.org/A265233

Number of 3 X n arrays containing n copies of 0..2 with no equal vertical neighbors and new values
introduced sequentially from 0. Data (offset 0): 1, 1, 7, 56, 495, 4686, 46456, 475392, ...

Conjecture (R. J. Mathar, Dec 08 2015):
n^2*a(n) +(-19*n^2+19*n-6)*a(n-1) +96*(n-1)^2*a(n-2) -144*(n-1)*(n-2)*a(n-3)=0.

Correction. The entry gives no range. The earlier edition `oeis-a265233` stated the recurrence for
every n >= 3, where it is false: at n = 3, the only case that uses a(0) = 1, the left side is -240.
(For n >= 1 the value a(n) is one sixth of the number of arrays without the "new values in order"
condition; the single empty array breaks this at n = 0.) This edition states the recurrence for
every n >= 4, as the data support. Nothing else is changed.

Formalization notes, as in the earlier edition:
* A 3 X n array is a map `A : Fin 3 → Fin n → Fin 3` (row, column ↦ entry). It is counted when each
  of 0, 1, 2 occurs exactly n times, no two vertically adjacent entries are equal, and new values are
  introduced sequentially from 0 in the reading order (row by row, left to right): every entry is at
  most 1 + the largest earlier entry. The cell (r, j) has reading position r*n + j.
* The recurrence is stated in `ℤ`; the subtractions in the indices are exact for n >= 4.
-/

namespace OMA.S_oeis_a265233_c2

/-- The conditions on a 3 X n array: n copies of each value, no equal vertical neighbors, and
new values introduced sequentially from 0 in reading order. -/
def Valid (n : ℕ) (A : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ v : Fin 3, (Finset.univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card = n) ∧
  (∀ (r : Fin 2) (j : Fin n), A r.castSucc j ≠ A r.succ j) ∧
  (∀ (r : Fin 3) (j : Fin n), (A r j : ℕ) ≤
    (Finset.univ.filter fun p : Fin 3 × Fin n =>
      (p.1 : ℕ) * n + p.2 < (r : ℕ) * n + j).sup fun p => (A p.1 p.2 : ℕ) + 1)

instance (n : ℕ) : DecidablePred (Valid n) := fun A =>
  inferInstanceAs (Decidable
    ((∀ v : Fin 3, (Finset.univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card = n) ∧
    (∀ (r : Fin 2) (j : Fin n), A r.castSucc j ≠ A r.succ j) ∧
    (∀ (r : Fin 3) (j : Fin n), (A r j : ℕ) ≤
      (Finset.univ.filter fun p : Fin 3 × Fin n =>
        (p.1 : ℕ) * n + p.2 < (r : ℕ) * n + j).sup fun p => (A p.1 p.2 : ℕ) + 1)))

/-- A265233(n): the number of such 3 X n arrays. -/
def a (n : ℕ) : ℕ := Fintype.card {A : Fin 3 → Fin n → Fin 3 // Valid n A}

/-- Mathar's recurrence, for every n ≥ 4. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    (n : ℤ) ^ 2 * a n + (-19 * (n : ℤ) ^ 2 + 19 * n - 6) * a (n - 1) +
      96 * ((n : ℤ) - 1) ^ 2 * a (n - 2) - 144 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a265233_c2
