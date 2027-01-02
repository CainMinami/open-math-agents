-- corrects: arxiv-2609.12983
import Mathlib

/-!
Invariance of rowmotion for variants of the Tamari lattice, https://arxiv.org/abs/2609.12983, by Ben Adenbaum,
Emily Barnard, Cesar Ceballos, Clement Cheneviere, Colin Defant, Sam Hopkins, Matthias Mueller, Martin Rubey and
Jessica Striker.

Question (Conjecture 6.1): if L1 and L2 are cross Tamari lattices of moon polyominoes related by row and column
permutations, then rowmotion behaves the same on both: there is a bijection Phi from L1 to L2 with
"Phi(Row(x)) = Row(Phi(x))" and with the same sum of down-degrees over the orbit of x and its image.

Partial answer, for an easy case that the paper already points out. `main` proves this when the second polyomino is obtained from the first one by reversing the order of
all rows and the order of all columns, that is, by the rotation by 180 degrees. The two lattices are then dual to
each other (this is derived, not assumed), and the bijection reverses each rowmotion orbit.
All other pairs of permuted moon polyominoes are not treated here; among them, stack polyominoes related by column
permutations are Theorem 1.1 of the paper, and the general conjecture stays open. The case proved here is stated without proof in Remark 6.3 of the
paper ("It is clear that a lattice and its dual have the same behavior of rowmotion").

Model: a cell (i, j) is the unit square with lower left corner (i, j). The elements of the cross Tamari lattice of F
are the maximal sets of pairwise compatible lattice points of F, two points being incompatible when one is strictly
southwest of the other and the rectangle they span lies in F. A rotation replaces q by the opposite corner q' of the
rectangle spanned by q, a point p above q and a point r to the right of q. The order is the
reflexive transitive closure of rotation. That this order is a semidistributive lattice is a theorem from the
literature; here it enters as the lattice structure on `L₁`, `L₂` and the hypothesis `Semidistributive L₁`.
Rowmotion is the permutation r for which the up labels of x are the down labels of r(x).

The earlier statement for this problem was Theorem 1.1 of the paper, which does not concern cross Tamari lattices.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2609_12983_c2

/-- Rows and columns are contiguous and any two columns are nested. -/
def IsMoon (F : Finset (ℤ × ℤ)) : Prop :=
  F.Nonempty ∧
  (∀ i i' k j : ℤ, (i, j) ∈ F → (i', j) ∈ F → i ≤ k → k ≤ i' → (k, j) ∈ F) ∧
  (∀ i j j' k : ℤ, (i, j) ∈ F → (i, j') ∈ F → j ≤ k → k ≤ j' → (i, k) ∈ F) ∧
  (∀ i i' : ℤ, (∀ j, (i, j) ∈ F → (i', j) ∈ F) ∨ (∀ j, (i', j) ∈ F → (i, j) ∈ F))

/-- The lattice points of `F`: the corners of its cells. -/
def points (F : Finset (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p | ∃ c ∈ F, (p.1 = c.1 ∨ p.1 = c.1 + 1) ∧ (p.2 = c.2 ∨ p.2 = c.2 + 1)}

/-- `p` is strictly southwest of `q` and the rectangle spanned by them lies in `F`. -/
def SWIn (F : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  p.1 < q.1 ∧ p.2 < q.2 ∧ ∀ i j : ℤ, p.1 ≤ i → i < q.1 → p.2 ≤ j → j < q.2 → (i, j) ∈ F

/-- Sets of pairwise compatible lattice points of `F`. -/
def Compatible (F : Finset (ℤ × ℤ)) (T : Set (ℤ × ℤ)) : Prop :=
  T ⊆ points F ∧ ∀ p ∈ T, ∀ q ∈ T, ¬ SWIn F p q

/-- The trees of `F`: maximal sets of pairwise compatible lattice points. -/
def CTree (F : Finset (ℤ × ℤ)) : Type :=
  {T : Set (ℤ × ℤ) // Maximal (Compatible F) T}

/-- Right rotation of trees: `q` is exchanged with the opposite corner of the rectangle on `p, q, r`. -/
def Rotation {F : Finset (ℤ × ℤ)} (T T' : CTree F) : Prop :=
  ∃ q q' : ℤ × ℤ, q.1 < q'.1 ∧ q.2 < q'.2 ∧ q ∈ T.1 ∧ q' ∈ T'.1 ∧
    (q.1, q'.2) ∈ T.1 ∧ (q'.1, q.2) ∈ T.1 ∧ T.1 \ {q} = T'.1 \ {q'}

/-- `L` is the cross Tamari lattice of `F`. -/
def IsCrossTamari (F : Finset (ℤ × ℤ)) (L : Type) [Lattice L] : Prop :=
  ∃ e : L ≃ CTree F, ∀ a b : L, a ≤ b ↔ Relation.ReflTransGen Rotation (e a) (e b)

def Semidistributive (L : Type) [Lattice L] : Prop :=
  (∀ x y z : L, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
  (∀ x y z : L, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)

/-- The cover `a ⋖ b` has label `j`. -/
def Label {L : Type} [Lattice L] (a b j : L) : Prop :=
  a ⋖ b ∧ IsLeast {z : L | z ⊔ a = b} j

/-- The labels going up from `x` are the labels going down from `r x`. -/
def IsRowmotion {L : Type} [Lattice L] (r : Equiv.Perm L) : Prop :=
  ∀ x j : L, (∃ y, Label x y j) ↔ ∃ y, Label y (r x) j

noncomputable def downDegree {L : Type} [Lattice L] (x : L) : ℕ :=
  {y : L | y ⋖ x}.ncard

open Classical in
noncomputable def orbit {L : Type} [Fintype L] (r : Equiv.Perm L) (x : L) : Finset L :=
  Finset.univ.filter fun y => r.SameCycle x y

/-- All rows and all columns in reverse order. -/
def rotated (F : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  F.image fun c => (-c.1 - 1, -c.2 - 1)

theorem main :
    ∀ (F : Finset (ℤ × ℤ)), IsMoon F →
      ∀ (L₁ L₂ : Type) [Fintype L₁] [Fintype L₂] [Lattice L₁] [Lattice L₂],
        IsCrossTamari F L₁ → IsCrossTamari (rotated F) L₂ → Semidistributive L₁ →
        ∀ (r₁ : Equiv.Perm L₁) (r₂ : Equiv.Perm L₂), IsRowmotion r₁ → IsRowmotion r₂ →
          IsMoon (rotated F) ∧
          ∃ Φ : L₁ ≃ L₂, (∀ x, Φ (r₁ x) = r₂ (Φ x)) ∧
            ∀ x, ∑ y ∈ orbit r₁ x, downDegree y = ∑ y ∈ orbit r₁ x, downDegree (Φ y) := by sorry

end OMA.S_arxiv_2609_12983_c2
