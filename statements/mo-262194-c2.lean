-- corrects: mo-262194
import Mathlib

/-!
# Ryser formula for inclusion-preserving bijections

Complement each target to identify it uniquely with a k-subset.
Inclusion then says that the source and the new target are disjoint.
This works throughout 2k ≤ n and includes the middle level.
The product counts allowed targets after deleting a set of columns.
Source: https://mathoverflow.net/questions/262194
Credit: @lee-young-jik
-/

namespace OMA.S_mo_262194_c2
open Finset

abbrev Level (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

def count (n k : ℕ) :=
  (univ.filter fun f : Level n k → Level n k =>
    Function.Bijective f ∧ ∀ x, Disjoint x.val (f x).val).card

theorem main : ∀ n k : ℕ, 2*k ≤ n →
    (count n k : ℤ) =
    ∑ D ∈ (univ : Finset (Level n k)).powerset, (-1 : ℤ)^D.card *
      ∏ x : Level n k, ((univ.filter fun y : Level n k =>
        Disjoint x.val y.val ∧ y ∉ D).card : ℤ) := by
  sorry
end OMA.S_mo_262194_c2
