-- corrects: oeis-a147821
import Mathlib

/-!
# Colin Barker's two conjectures for OEIS A147821
https://oeis.org/A147821

An arc (i,j) asserts i < j in the order being sought. Consistency means
there is a simultaneous assignment of ranks strictly increasing along
all arcs. This excludes loops and directed cycles. Only the set of five
assertions is counted, regardless of how many assignments realize it.
The n labels are 0 through n-1. Isolated labels are allowed.
-/

namespace OMA.S_oeis_a147821_c2

open Finset PowerSeries

def consistent (G : Finset (ℕ × ℕ)) : Prop :=
  ∃ r : ℕ → ℕ, ∀ e ∈ G, r e.1 < r e.2

noncomputable def graphs (V : Finset ℕ) (k : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((V ×ˢ V).powersetCard k).filter consistent

noncomputable def a (n : ℕ) : ℚ := (graphs (range n) 5).card

theorem main :
    (PowerSeries.mk a * (1 - X) ^ 11 =
      12 * X ^ 4 * (9 + 416 * X + 1826 * X ^ 2 + 46 * X ^ 3 +
        291 * X ^ 4 - 78 * X ^ 5 + 10 * X ^ 6)) ∧
    (∀ n : ℕ, 12 < n →
      a n = 11 * a (n - 1) - 55 * a (n - 2) + 165 * a (n - 3) -
        330 * a (n - 4) + 462 * a (n - 5) - 462 * a (n - 6) +
        330 * a (n - 7) - 165 * a (n - 8) + 55 * a (n - 9) -
        11 * a (n - 10) + a (n - 11)) := by
  sorry

end OMA.S_oeis_a147821_c2
