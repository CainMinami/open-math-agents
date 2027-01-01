-- corrects: mo-94683
import Mathlib

/-!
# Groups with decomposable automorphism group

Source: https://mathoverflow.net/questions/94683

We answer the question about shared properties. For every nontrivial splitting
of Aut(G), pull the two direct factors back along the conjugation map of G.
Both resulting subgroups are nontrivial and characteristic. Their intersection
is the center and together they contain the derived subgroup. In particular,
when G is centerless these are proper characteristic subgroups with trivial
intersection, and when G is also perfect they generate G.
-/

namespace OMA.S_mo_94683_c2

theorem main : ∀ (G H K : Type) [Group G] [Finite G] [Group H] [Group K]
    [Nontrivial H] [Nontrivial K] (e : MulAut G ≃* H × K),
    ∃ A B : Subgroup G,
      (∀ x, x ∈ A ↔ (e (MulAut.conj x)).2 = 1) ∧
      (∀ x, x ∈ B ↔ (e (MulAut.conj x)).1 = 1) ∧
      A.Characteristic ∧ B.Characteristic ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧
      A ⊓ B = Subgroup.center G ∧ commutator G ≤ A ⊔ B ∧
      (Subgroup.center G = ⊥ → A ≠ ⊤ ∧ B ≠ ⊤) := by
  sorry

end OMA.S_mo_94683_c2
