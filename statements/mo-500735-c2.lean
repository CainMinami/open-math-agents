-- corrects: mo-500735
import Mathlib

/-!
# Size of Chowla sets

Source: https://mathoverflow.net/questions/500735

The lower bound applies to every nontrivial cyclic subgroup, recovering
the totient bound for cyclic groups. In the upper bound one may use
the largest element order in H for d. Taking H = G gives the maximum
element order minus one. A proper subgroup can improve this, e.g.
the subgroup of order six in a cyclic group of order twelve gives six.
The maximum over an empty family is zero.
-/

namespace OMA.S_mo_500735_c2

def Chowla {G : Type} [Group G] (s : Finset G) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, s.card < orderOf x

noncomputable def chowlaSize (G : Type) [Group G] [Fintype G] : ℕ := by
  classical
  exact (Finset.univ : Finset (Finset G)).sup fun s => if Chowla s then s.card else 0

theorem main : ∀ (G : Type) [Group G] [Fintype G],
    (∀ x : G, 1 < orderOf x → Nat.totient (orderOf x) ≤ chowlaSize G) ∧
    (∀ (H : Subgroup G) (d : ℕ), (∀ x ∈ H, orderOf x ≤ d) →
      chowlaSize G ≤ max (d - 1) (Fintype.card G - Nat.card H)) := by sorry

end OMA.S_mo_500735_c2
