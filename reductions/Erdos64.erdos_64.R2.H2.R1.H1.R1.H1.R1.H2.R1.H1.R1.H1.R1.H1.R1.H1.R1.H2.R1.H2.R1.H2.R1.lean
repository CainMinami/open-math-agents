import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Structural split of the dense Θ(2,3,3) child `Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`
(4-regular, 73 ≤ |V| ≤ 100, no C3/C4/C7/C8, C5+C6+Θ(2,3,3) present, 20|V| < 3∑c6Ord)
into ¬Θ(3,3,3) (H1) vs Θ(3,3,3) (H2).
H1 closes via C16 forcing on 4-cycles and paw C12-edges + discharging to 3∑c6Ord ≤ 20|V|.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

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
    20 * Fintype.card V < 3 * S6 →
    ¬ (∃ u v a1 a2 a3 b1 b2 b3 : V, u ≠ v ∧ ¬ M.Adj u v ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      M.Adj u a1 ∧ M.Adj a1 b1 ∧ M.Adj b1 v ∧
      M.Adj u a2 ∧ M.Adj a2 b2 ∧ M.Adj b2 v ∧
      M.Adj u a3 ∧ M.Adj a3 b3 ∧ M.Adj b3 v) →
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
    (∃ u v a1 a2 a3 b1 b2 b3 : V, u ≠ v ∧ ¬ M.Adj u v ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      M.Adj u a1 ∧ M.Adj a1 b1 ∧ M.Adj b1 v ∧
      M.Adj u a2 ∧ M.Adj a2 b2 ∧ M.Adj b2 v ∧
      M.Adj u a3 ∧ M.Adj a3 b3 ∧ M.Adj b3 v) →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ M _ S6 hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hno7 hdense hE12 htheta hsum
  by_cases hth : (∃ u v a1 a2 a3 b1 b2 b3 : V, u ≠ v ∧ ¬ M.Adj u v ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      M.Adj u a1 ∧ M.Adj a1 b1 ∧ M.Adj b1 v ∧
      M.Adj u a2 ∧ M.Adj a2 b2 ∧ M.Adj b2 v ∧
      M.Adj u a3 ∧ M.Adj a3 b3 ∧ M.Adj b3 v)
  · exact h2 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hno7 hdense hE12 htheta hsum hth
  · exact h1 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hno7 hdense hE12 htheta hsum hth

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
