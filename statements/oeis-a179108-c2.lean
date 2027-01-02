-- corrects: oeis-a179108
import Mathlib

/-!
OEIS A179108. We retain the entry's squarefree x and cubefree y.
As in the scan in A179107, a later equal distance displaces an earlier
one. Thus a surviving record beats every candidate to its right.
The proposed values and their order are those printed in A179108.
-/
namespace OMA.S_oeis_a179108_c2

def eligible (x y : ℕ) : Prop :=
  0 < x ∧ Squarefree x ∧ 0 < y ∧
  (∀ k : ℕ, 1 < k → ¬ k ^ 3 ∣ y) ∧ x ^ 3 < y ^ 2

def record (x : ℕ) : Prop :=
  ∃ y : ℕ, eligible x y ∧
    (∀ z, eligible x z → y ^ 2 - x ^ 3 ≤ z ^ 2 - x ^ 3) ∧
    ∀ u v, x < u → eligible u v → y ^ 2 - x ^ 3 < v ^ 2 - u ^ 3

open scoped Classical in
noncomputable def preceding (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter record

def term (n x : ℕ) : Prop :=
  record x ∧ (preceding x).card + 1 = n

theorem main : term 14 53197086958290 ∧
    term 15 12813608766102800 ∧
    term 16 810574762403977000 ∧
    term 17 471477085999389000 := by sorry

end OMA.S_oeis_a179108_c2
