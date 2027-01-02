-- corrects: oeis-a131396
import Mathlib

/-!
OEIS A131396 and A131397 in set form. The index k represents position k+1
in A131394, so k itself is the reported position minus one. The increasing
enumerations of the two sets give the respective sequences.

A131393 records that the published Rule 2 is defective. We quantify over
all candidate streams d with the known initial value, retaining the integer
permutation conjecture as a hypothesis.
-/

namespace OMA.S_oeis_a131396_c2

def A131396 (d : ℕ → ℤ) : Set ℕ := {k | 0 < d k}

def A131397 (d : ℕ → ℤ) : Set ℕ := {k | d k < 0}

theorem main : ∀ d : ℕ → ℤ, d 0 = 0 → Function.Bijective d →
    (A131396 d).Infinite ∧ (A131397 d).Infinite ∧
    Disjoint (A131396 d) (A131397 d) ∧
    A131396 d ∪ A131397 d = Set.Ioi 0 := by sorry

end OMA.S_oeis_a131396_c2
