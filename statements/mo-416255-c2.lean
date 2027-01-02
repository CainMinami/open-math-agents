-- corrects: mo-416255
import Mathlib

/-!
# A plane partition model for the q-superfactorial
https://mathoverflow.net/questions/416255

Read rows k from n-1 down to 0, and columns j from 0 to k-1.
We count plane partitions between two fixed staircases by volume above the lower
one. The gap at column j is j. The same cells encode the commutation classes
of reduced words for the reversal, giving an upper bound at q = 1.

We use the crossing-order model. Each pair of strands crosses once. On any
three strands the outer pair crosses in the middle. This condition suffices
for adjacent swaps since in every three-strand restriction each swap is adjacent,
so no third strand can intervene. Classes are represented by their sets of
reversed triples. Indeed these determine the order of all crossings sharing a
strand. Two orders agreeing on these comparisons differ by commuting disjoint
crossings (move the desired first crossing to the front and repeat).
-/

namespace OMA.S_mo_416255_c2
open Polynomial

def floorHeight (n k j : ℕ) : ℕ := n * (k - j)

def Plane (n : ℕ) :=
  { h : (k : Fin n) → Fin k.val → Fin (n*n + n + 1) //
    (∀ k j, floorHeight n k.val j.val ≤ (h k j).val ∧
      (h k j).val ≤ floorHeight n k.val j.val + j.val) ∧
    ∀ k l j i, l.val ≤ k.val → j.val ≤ i.val → (h l i).val ≤ (h k j).val }

noncomputable instance (n : ℕ) : Fintype (Plane n) := by
  classical
  unfold Plane
  infer_instance

def excess {n : ℕ} (p : Plane n) (k : Fin n) (j : Fin k.val) : ℕ :=
  (p.val k j).val - floorHeight n k.val j.val

noncomputable def phi (n : ℕ) (q : ℕ[X]) : ℕ[X] :=
  ∏ k : Fin n, ∏ j : Fin k.val, ∑ i : Fin (j.val + 1), q ^ i.val

def CrossingOrder (n : ℕ) (t : ℕ → ℕ → ℕ) : Prop :=
  (∀ a b c d, a < b → b < n → c < d → d < n → t a b = t c d → a = c ∧ b = d) ∧
  ∀ a b c, a < b → b < c → c < n →
    (t a b < t a c ∧ t a c < t b c) ∨ (t b c < t a c ∧ t a c < t a b)

def CommClass (n : ℕ) :=
  { s : Set (ℕ × ℕ × ℕ) // ∃ t, CrossingOrder n t ∧
    ∀ i j k, (i,j,k) ∈ s ↔ i < j ∧ j < k ∧ k < n ∧ t j k < t i j }

noncomputable def reversedCount {n : ℕ} (c : CommClass n) (k j : ℕ) : ℕ := by
  classical
  exact ((Finset.range j).filter fun i => (i,j,k) ∈ c.val).card

theorem main : ∀ n : ℕ,
    (∑ p : Plane n, (Polynomial.X : ℕ[X]) ^ (∑ k, ∑ j, excess p k j)) =
      phi n Polynomial.X ∧
    ∃ f : CommClass n ↪ Plane n, ∀ c k j,
      excess (f c) k j = reversedCount c k.val j.val := by sorry

end OMA.S_mo_416255_c2
