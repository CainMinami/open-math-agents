-- corrects: oeis-a298267
import Mathlib

/-!
A298267 (https://oeis.org/A298267), Colin Barker's two conjectures.
Index n denotes H(n+1), as in the data starting with H1 and the H2 image at index 1.

Combinatorial coordinates for the triangular grid. Ring r between H(r) and H(r+1)
has six trapezoids in cyclic order, each with 2r+1 triangles. Along each side
the triangles alternate outer and inner bases, starting and ending with outer.
Number the ring cyclically starting just AFTER the first outer triangle of side
zero (so that triangle is last). Consecutive cells including the wrap share
a sloping edge. The remaining edges join matching base segments of successive
rings. Segment j of side s has outer cell at unrotated position s(2r+1)+2j
and inner cell in the next ring at s(2r+3)+2j+1.
Any edge-connected seven distinct cells are allowed, with repetitions of shapes.
-/

namespace OMA.S_oeis_a298267_c2
open PowerSeries

def start (r : ℕ) := 6 * r ^ 2

def outerCell (r s j : ℕ) : ℕ :=
  let p := s * (2*r+1) + 2*j
  if p = 0 then start (r+1) - 1 else start r + p - 1

def edge (x y : ℕ) : Prop :=
  ∃ r : ℕ, (start r ≤ x ∧ x + 1 < start (r+1) ∧ y = x + 1) ∨
    (x = start (r+1) - 1 ∧ y = start r) ∨
    (∃ s j : ℕ, s < 6 ∧ j ≤ r ∧ x = outerCell r s j ∧
      y = start (r+1) + s * (2*r+3) + 2*j)

def packs (n k : ℕ) : Prop :=
  ∃ f : Fin k × Fin 7 → Fin (start (n+1)), Function.Injective f ∧
    ∀ i : Fin k, ∀ j : Fin 7, Relation.ReflTransGen
      (fun u v : Fin 7 => edge (f (i,u)) (f (i,v)) ∨ edge (f (i,v)) (f (i,u))) 0 j

noncomputable def a (n : ℕ) : ℤ := ↑(sSup {k : ℕ | packs n k})

theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - X) ^ 3 *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) =
      X * (1 + X) * (3 - 2 * X + 4 * X ^ 2 - 2 * X ^ 3 + 3 * X ^ 4)) ∧
    (∀ n : ℕ, 9 ≤ n → a n = 2 * a (n - 1) - a (n - 2) + a (n - 7) -
      2 * a (n - 8) + a (n - 9)) := by sorry

end OMA.S_oeis_a298267_c2
