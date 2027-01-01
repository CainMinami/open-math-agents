import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Density split of the Θ(2,3,3) overlapping-C5 child `Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2`
(4-regular, 73 ≤ |V| ≤ 100, no C3/C4/C7/C8, C5 and C6 present, some Θ(2,3,3))
at 3 * ∑ c6Ord ≤ 20 * |V|, where c6Ord is written out as the ordered-triple count
(credit: Odysseus's C9-sibling split a8add998, Jay Trotter's Tier C 16 lemmas).
H1 (sparse C6) closes by the adapted N2\A dead-space count; H2 is the dense side.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let S6 := ∑ x : V, ((Finset.univ.filter fun t : V × V × V =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
        (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
        M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card)

    73 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
    Fintype.card V * (104 - Fintype.card V) ≤ 6 * ∑ x : V,
      ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
        (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
        (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
        M.Adj p.1 p.2).card →
    (∀ x : V, ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
      M.Adj p.1 p.2).card ≤ 12) →
    (∃ x z1 z2 z3 : V,
      (∃ u, M.Adj x u ∧ M.Adj u z1 ∧ z1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z2 ∧ z2 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z3 ∧ z3 ≠ x) ∧
      M.Adj z1 z2 ∧ M.Adj z1 z3 ∧ z2 ≠ z3) →
    3 * S6 ≤ 20 * Fintype.card V →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let S6 := ∑ x : V, ((Finset.univ.filter fun t : V × V × V =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
        (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
        M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card)

    73 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
    Fintype.card V * (104 - Fintype.card V) ≤ 6 * ∑ x : V,
      ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
        (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
        (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
        M.Adj p.1 p.2).card →
    (∀ x : V, ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
      M.Adj p.1 p.2).card ≤ 12) →
    (∃ x z1 z2 z3 : V,
      (∃ u, M.Adj x u ∧ M.Adj u z1 ∧ z1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z2 ∧ z2 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u z3 ∧ z3 ≠ x) ∧
      M.Adj z1 z2 ∧ M.Adj z1 z3 ∧ z2 ≠ z3) →
    20 * Fintype.card V < 3 * S6 →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 V _ M _ hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hno7 hdense hE12 htheta
  by_cases hs : 3 * (∑ x : V, ((Finset.univ.filter fun t : V × V × V =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
        (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
        M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card)) ≤ 20 * Fintype.card V
  · exact h1 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hno7 hdense hE12 htheta hs
  · exact h2 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hno7 hdense hE12 htheta (Nat.lt_of_not_le hs)

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
