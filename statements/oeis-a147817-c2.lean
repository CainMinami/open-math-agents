-- corrects: oeis-a147817
import Mathlib

/-!
# A147817 — Colin Barker's generating function and recurrence

Source: https://oeis.org/A147817

The objects have distinct labels in {0, ..., n-1}. An ordered pair (u,v)
asserts that u must precede v. Consistency means that a single assignment of
ranks respects all the strict inequalities. This excludes loops and cycles.
Ties between unrelated objects can be broken by label. Only the four asserted
pairs are counted, without taking transitive closure or counting witnesses.
-/

namespace OMA.S_oeis_a147817_c2

open Finset PowerSeries

def Consistent (E : Finset (ℕ × ℕ)) : Prop :=
  ∃ r : ℕ → ℕ, ∀ e ∈ E, r e.1 < r e.2

noncomputable def graphs (V : Finset ℕ) (k : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((V ×ˢ V).powersetCard k).filter Consistent

noncomputable def a (n : ℕ) : ℚ := ((graphs (range n) 4).card : ℚ)

theorem main :
    (PowerSeries.mk a * (1 - X) ^ 9 =
      2 * X ^ 4 * (93 + 688 * X + 18 * X ^ 2 + 48 * X ^ 3 - 7 * X ^ 4)) ∧
    (∀ n : ℕ, 10 < n →
      a n = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4)
        + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8)
        + a (n - 9)) := by
  sorry

end OMA.S_oeis_a147817_c2
