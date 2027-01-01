-- corrects: oeis-a267700
import Mathlib

/-!
A267700, the two single-spoke trees.
https://oeis.org/A267700
We use David Applegate's OUTSECTION rules for A160720 and A266532
at https://oeis.org/A139250/a139250.anim.html (A147562 and A160120 classes).
The common central object is excluded. Tree stage one is global stage two.
Square coordinates are rotated and rescaled: (u,v) represents (u+v,u-v)
in the diagonal-neighbor convention. Triangular coordinates use unit axes
60 degrees apart. Each Y sends its three arms to the indicated lattice sites.
-/

namespace OMA.S_oeis_a267700_c2

abbrev Site := ℤ × ℤ

def square (p : Site) : Prop := -p.1 < p.2 ∧ p.2 < p.1

def triangle (p : Site) : Prop := 0 < p.1 ∧ -p.2 < p.1

/-- Axial square-grid moves away from the origin. -/
def squareEdge (p q : Site) : Prop :=
  (0 ≤ p.1 ∧ q = (p.1 + 1, p.2)) ∨
  (p.1 ≤ 0 ∧ q = (p.1 - 1, p.2)) ∨
  (0 ≤ p.2 ∧ q = (p.1, p.2 + 1)) ∨
  (p.2 ≤ 0 ∧ q = (p.1, p.2 - 1))

def radius (p : Site) : ℤ :=
  max (max (p.1 + 2*p.2) (p.1 - p.2)) (-2*p.1 - p.2)

/-- An arm may contribute only in a nondecreasing radial direction. -/
def yEdge (p q : Site) : Prop :=
  (q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2 + 1) ∨ q = (p.1, p.2 - 1)) ∧
  radius p ≤ radius q

/-- Retain old sites and add sites reached by exactly one active predecessor. -/
def tree (sector : Site → Prop) (edge : Site → Site → Prop) : ℕ → Set Site
  | 0 => ∅
  | 1 => {(1, 0)}
  | n + 2 => {q | q ∈ tree sector edge (n + 1) ∨
      (sector q ∧ ∃! p, p ∈ tree sector edge (n + 1) ∧ edge p q)}

theorem main : ∀ n : ℕ,
    (tree square squareEdge n).Finite ∧ (tree triangle yEdge n).Finite ∧
    (tree square squareEdge n).ncard = (tree triangle yEdge n).ncard := by sorry

end OMA.S_oeis_a267700_c2
