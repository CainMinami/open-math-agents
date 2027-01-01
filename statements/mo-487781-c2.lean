-- corrects: mo-487781
import Mathlib

/-!
# Spine of outer space (a local picture)
https://mathoverflow.net/questions/487781

We use spanning-tree coordinates (Culler and Vogtmann, Moduli of graphs
and automorphisms of free groups, Prop. 2.2.2 for the reduced spine). Collapse a
maximal tree, number and orient the remaining n edges. The marking in
these coordinates is an automorphism of the free group. Each tree edge
splits the 2n directions of the rose. Orient the split away from the
first direction. The true sides form a laminar family. Conversely make
one node for each true side and a root, join each side to its least
strict superset or the root, and attach each direction to the smallest
containing side or the root. Pair opposite directions to recover the
non-tree edges (including loops). The two size conditions exclude
vertices of valence below three. A tree edge is nonseparating exactly
when it splits a petal. Non-tree edges are always nonseparating.

Height is the number of tree edges. In any such coordinates a one-edge
expansion adds one compatible split, since the preimage of the chosen
maximal tree under the collapse is again a maximal tree.

Representatives are compared by their full marked translation length
spectra (Culler–Morgan rigidity for free minimal tree actions), with all
edges of length one. This forgets the chosen tree, numbering, orientations
and inner automorphisms. A cyclically reduced rose word traverses one
non-tree edge per letter and the unique tree path at each turn, crossing
exactly the splits separating the two directions of that turn.
-/

namespace OMA.S_mo_487781_c2

abbrev Dir (n : ℕ) := Fin n × Bool
abbrev Split (n : ℕ) := Dir n → Bool

variable {n : ℕ}

def opposite (a : Dir n) : Dir n := (a.1, !a.2)

def ideal (r : Bool) (s : Split n) : Prop :=
  (∀ i : Fin n, i.val = 0 → s (i, false) = false) ∧
  (∀ b : Bool, 2 ≤ (Finset.univ.filter fun a => s a = b).card) ∧
  (r = true → ∃ i : Fin n, s (i, false) ≠ s (i, true))

def compatible (s t : Split n) : Prop :=
  (∀ a, s a = true → t a = true) ∨
  (∀ a, t a = true → s a = true) ∨
  (∀ a, s a = true → t a = false)

def forest (r : Bool) (S : Finset (Split n)) : Prop :=
  (∀ s ∈ S, ideal r s) ∧ (S : Set (Split n)).Pairwise compatible

structure MarkedGraph (n : ℕ) (r : Bool) where
  marking : MulAut (FreeGroup (Fin n))
  tree : Finset (Split n)
  valid : forest r tree

variable {r : Bool}

def turns (w : List (Dir n)) := w.zip (w.drop 1 ++ w.take 1)

def cyclic (w : List (Dir n)) : Prop :=
  ∀ p ∈ turns w, opposite p.1 ≠ p.2

def crossings (s : Split n) (w : List (Dir n)) : ℕ :=
  ((turns w).filter fun p => s (opposite p.1) != s p.2).length

def loopLength (x : MarkedGraph n r) (w : List (Dir n)) : ℕ :=
  w.length + ∑ s ∈ x.tree, crossings s w

def sameMarkedGraph (x y : MarkedGraph n r) : Prop :=
  ∀ u v : List (Dir n), cyclic u → cyclic v →
    IsConj (x.marking.symm (FreeGroup.mk u)) (y.marking.symm (FreeGroup.mk v)) →
    loopLength x u = loopLength y v

def height (x : MarkedGraph n r) := x.tree.card

def expansions (t : ℕ) (x : MarkedGraph n r) : Set (MarkedGraph n r) :=
  {y | height y = t + 1 ∧
    ∃ (s : Split n) (_ : s ∉ x.tree) (h : forest r (insert s x.tree)),
      sameMarkedGraph ⟨x.marking, insert s x.tree, h⟩ y}

theorem main :
    ∀ (n : ℕ) (_ : 2 ≤ n) (reduced : Bool) (t m : ℕ)
      (_ : t < 2 * n - 3) (_ : 0 < m) (x : Fin m → MarkedGraph n reduced),
      Pairwise (fun i j => ¬ sameMarkedGraph (x i) (x j)) →
      (∀ i, height (x i) = t) →
      ∃ (l : Fin m) (y : MarkedGraph n reduced),
        y ∈ expansions t (x l) ∧
          ∀ i : Fin m, i ≠ l → y ∉ expansions t (x i) := by
  sorry

end OMA.S_mo_487781_c2
