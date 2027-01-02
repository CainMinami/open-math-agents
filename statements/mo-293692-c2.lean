-- corrects: mo-293692
import Mathlib

/-!
# Elements realizing all orders in quotients
Bruno Martelli, https://mathoverflow.net/questions/293692

The terminology applies to the generated subgroup. See Olshanskii and Sapir,
Non-amenable finitely presented torsion-by-cyclic groups (2002), introduction,
https://www.numdam.org/article/PMIHES_2003__96__43_0.pdf.
For a cyclic subgroup every subgroup is normal, so the congruence extension
property (CEP) asks that each subgroup arise by intersection with an ambient
normal subgroup. We also give an explicit family in free products of cyclic
groups, where both generators have finite order even in the abelianization.
-/

namespace OMA.S_mo_293692_c2

def Nice {G : Type} [Group G] (g : G) : Prop :=
  orderOf g = 0 ∧ ∀ k : ℕ, 0 < k →
    orderOf (QuotientGroup.mk' (Subgroup.normalClosure {g ^ k}) g) = k

def CyclicCEP {G : Type} [Group G] (g : G) : Prop :=
  ∀ L : Subgroup G, L ≤ Subgroup.zpowers g →
    ∃ N : Subgroup G, N.Normal ∧ Subgroup.zpowers g ⊓ N = L

/-- The standard presentation of C_(2a) * C_(2b) for positive a and b. -/
abbrev EvenProduct (a b : ℕ) :=
  PresentedGroup {FreeGroup.of false ^ (2 * a), FreeGroup.of true ^ (2 * b)}

theorem main :
    (∀ {G : Type} [Group G] (g : G), Nice g ↔ orderOf g = 0 ∧ CyclicCEP g) ∧
    (∀ {G : Type} [Group G] (g : G), Nice g ↔
      ∀ k : ℕ, 0 < k → ∃ N : Subgroup G, ∃ _ : N.Normal,
        orderOf (QuotientGroup.mk' N g) = k) ∧
    (∀ {G : Type} [Group G] (g : G) (N : Subgroup G) [N.Normal],
      Nice (QuotientGroup.mk' N g) → Nice g) ∧
    (∀ {G : Type} [Group G] (g : G), orderOf (Abelianization.of g) = 0 → Nice g) ∧
    (∀ a b : ℕ, 0 < a → 0 < b →
      Group.IsFinitelyPresented (EvenProduct a b) ∧
      ∀ m : ℕ, 0 < m →
        Nice (((PresentedGroup.of false : EvenProduct a b) * PresentedGroup.of true) ^ m)) := by
  sorry

end OMA.S_mo_293692_c2
