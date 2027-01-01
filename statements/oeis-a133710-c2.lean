-- corrects: oeis-a133710
import Mathlib
namespace OMA.S_oeis_a133710_c2

/-!
https://oeis.org/A133710 and https://oeis.org/A133709

The labels are A,B,C. The seven possible membership patterns of an
element are A, B, C, AB, AC, BC, ABC in that order. The empty pattern
is excluded because the sets cover. On the support of occurring patterns,
the three rows must be nonempty and pairwise distinct.
-/
def rows : Fin 3 → Finset (Fin 7) :=
  ![{0,3,4,6}, {1,3,5,6}, {2,4,5,6}]

def valid (s : Finset (Fin 7)) : Bool :=
  decide ((∀ i, (s ∩ rows i).Nonempty) ∧ (∀ i j, s ∩ rows i = s ∩ rows j → i = j))

/-- Unlabeled elements are determined up to permutation by their pattern
multiplicities. Reserve one element for each pattern in the support,
then distribute the remaining elements as an unordered multiset. -/
def a (n : ℕ) : ℤ :=
  ∑ s : Finset (Fin 7), if valid s ∧ s.card ≤ n then
    (Fintype.card (Sym ↥s (n - s.card)) : ℤ) else 0

theorem main : (∀ n : ℕ, 8 ≤ n →
      a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
        21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) ∧
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ)) * (1 - PowerSeries.X) ^ 7 =
      PowerSeries.X ^ 2 * (3 + 14 * PowerSeries.X - 51 * PowerSeries.X ^ 2 +
        60 * PowerSeries.X ^ 3 - 31 * PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 5) := by
  sorry
end OMA.S_oeis_a133710_c2
