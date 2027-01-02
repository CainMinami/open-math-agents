-- corrects: mo-477089
import Mathlib

/-!
MathOverflow 477089. A discrete subgroup is cocompact precisely when it has
finite covering radius. Two distinct cells share a facet when their intersection
contains a relatively open patch of their perpendicular bisector.
The criterion is a finite group labelling test. In any lattice basis one can
enumerate abelian group tables of the cluster size and the labels of the basis
vectors, then test the induced labels on the listed sites.
-/
namespace OMA.S_mo_477089_c2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (L : AddSubgroup (Space n))

def cell (p : L) : Set (Space n) :=
  {x | ∀ q : L, dist x (p : Space n) ≤ dist x (q : Space n)}

def sites : Set L :=
  {p | p = 0 ∨ (p ≠ 0 ∧ ∃ x : Space n, dist x 0 = dist x (p : Space n) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, dist y 0 = dist y (p : Space n) →
      y ∈ cell L 0 ∩ cell L p)}

def cluster : Set (Space n) := {x | ∃ p ∈ sites L, x ∈ cell L p}

def tile (t : L) : Set (Space n) := {x | x - (t : Space n) ∈ cluster L}

def tiles (H : AddSubgroup L) : Prop :=
  (∀ x : Space n, ∃ t ∈ H, x ∈ tile L t) ∧
  ∀ t ∈ H, ∀ u ∈ H, ∀ x, x ∈ interior (tile L t) → x ∈ interior (tile L u) → t = u

theorem main :
    ∀ (n : ℕ) (L : AddSubgroup (Space n)) [DiscreteTopology L],
    (∃ R : ℝ, ∀ x : Space n, ∃ p : L, dist x (p : Space n) ≤ R) →
    (sites L).Finite ∧
    ((∃ H : AddSubgroup L, H.FiniteIndex ∧ tiles L H) ↔
      ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (f : L →+ A),
        Function.Bijective (fun p : sites L => f p.val)) := by sorry

end OMA.S_mo_477089_c2
