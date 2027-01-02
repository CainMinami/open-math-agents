-- corrects: mo-385948
import Mathlib

/-!
Source https://mathoverflow.net/questions/385948/bunch-of-matrices-with-vanishing-permanents

A classification by orthogonality of two linear codes, together with a
matching obstruction that can be tested in polynomial time (Remark 2).

Split the columns at ANY cut, for instance into equal halves up to rounding.
On either side start with the constant word 1. For each new column take the
span of the coordinatewise products of the current basis with the two new
words, discarding dependent vectors. Test the two resulting bases against
each other with alternating signs. This uses only row sums and field linear
algebra. Neither code depends on the columns on the other side. In particular,
for a singleton side the test gives a linear system describing the entire
space of allowed replacement columns for BOTH matrices.

For a cheaper obstruction, draw an edge from column i to row t if its pair
spans the coordinate vector e_t. Delete two columns and two rows and check
for a perfect matching. Each successful check forces a local bilinear
constraint. If all partners of one deleted row work, the two column pairs
either miss that row or collapse to two lines related by a sign change.
-/

namespace OMA.S_mo_385948_c2

open Finset

variable {p n : ℕ}

def word (A : Matrix (Fin n) (Fin n) (ZMod p)) (j : Fin n) (S : Finset (Fin n)) :
    ZMod p := ∑ i, if i ∈ S then 0 else A i j

noncomputable def code (A B : Matrix (Fin n) (Fin n) (ZMod p)) (J : Finset (Fin n)) :
    Submodule (ZMod p) (Finset (Fin n) → ZMod p) :=
  ∏ j ∈ J, Submodule.span (ZMod p) {word A j, word B j}

def pencilZero (A B : Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  ∀ l m : Fin n → ZMod p, (A * Matrix.diagonal l + B * Matrix.diagonal m).permanent = 0

def exposes (A B : Matrix (Fin n) (Fin n) (ZMod p)) (j k r s : Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), σ j = r ∧ σ k = s ∧
    ∀ i, i ≠ j → i ≠ k → ∃ a b : ZMod p, ∀ t,
      A t i * a + B t i * b = if t = σ i then 1 else 0

def reflectedPair (A B : Matrix (Fin n) (Fin n) (ZMod p)) (j k r : Fin n) : Prop :=
  (A r j = 0 ∧ A r k = 0 ∧ B r j = 0 ∧ B r k = 0) ∨
  (A r j ≠ 0 ∧ A r k ≠ 0 ∧ B r j ≠ 0 ∧ B r k ≠ 0 ∧
    ∃ c d e : ZMod p, ∀ t,
      B t j = c * A t j ∧ B t k = d * A t k ∧
      A t k = e * (if t = r then A t j else -A t j))

theorem main : ∀ (p n : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (A B : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det → IsUnit B.det →
    (∀ J : Finset (Fin n), pencilZero A B ↔
      ∀ u ∈ code A B J, ∀ v ∈ code A B Jᶜ, (∑ S, (-1 : ZMod p) ^ S.card * (u S * v S)) = 0) ∧
    (pencilZero A B → ∀ j k : Fin n, j ≠ k → ∀ r : Fin n,
      (∀ s, s ≠ r → exposes A B j k r s →
        ∀ X ∈ ({A, B} : Set (Matrix (Fin n) (Fin n) (ZMod p))),
        ∀ Y ∈ ({A, B} : Set (Matrix (Fin n) (Fin n) (ZMod p))),
          X r j * Y s k + X s j * Y r k = 0) ∧
      ((∀ s, s ≠ r → exposes A B j k r s) → reflectedPair A B j k r)) := by sorry

end OMA.S_mo_385948_c2
