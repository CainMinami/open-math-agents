import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Reduction `Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1` of the
Tier C 16 C5+C6+C7 child (`73 ≤ |V| ≤ 100`).

Following Odysseus's C6-density split pattern (`a8add998...78c3`, 2026-12-31), splits on
`3 * ∑ x, c6Ord(x) ≤ 20 * |V|` (sparse C6, closed outright by `N2(x) \ A(x)` dead-space slack)
versus `20 * |V| < 3 * ∑ x, c6Ord(x)` (dense C6).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    73 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → cycleGraph 7 ⊑ M →
    (∃ x : V, 104 ≤ Fintype.card V + (Finset.univ.filter fun w =>
      (M.Adj x w ∨ ∃ p z, M.Adj x p ∧ M.Adj p z ∧ M.Adj z w ∧ z ≠ x ∧ w ≠ p) ∧
      (∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card) →
    3 * (∑ x : V, (Finset.univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card) ≤ 20 * Fintype.card V →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    73 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → cycleGraph 7 ⊑ M →
    (∃ x : V, 104 ≤ Fintype.card V + (Finset.univ.filter fun w =>
      (M.Adj x w ∨ ∃ p z, M.Adj x p ∧ M.Adj p z ∧ M.Adj z w ∧ z ≠ x ∧ w ≠ p) ∧
      (∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card) →
    20 * Fintype.card V < 3 * (∑ x : V, (Finset.univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card) →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 V _ M _ hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hC7 hov
  by_cases hsum : 3 * (∑ x : V, (Finset.univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card) ≤ 20 * Fintype.card V
  · exact h1 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hC7 hov hsum
  · exact h2 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hC7 hov (Nat.lt_of_not_le hsum)

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
