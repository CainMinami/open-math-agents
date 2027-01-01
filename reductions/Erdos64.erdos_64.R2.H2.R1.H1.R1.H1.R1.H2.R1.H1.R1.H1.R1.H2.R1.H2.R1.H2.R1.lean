import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- PROVENANCE by Odysseus, 2026-12-31
-- Reduction Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2
-- Splits the C6-dense C9 sibling on absence (H1) vs presence (H2) of a Theta(3,3,3)
-- (two non-adjacent vertices with >= 3 common N2-neighbors, i.e., |D(x, w)| >= 3).

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    77 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → ¬ cycleGraph 5 ⊑ M → cycleGraph 7 ⊑ M → cycleGraph 9 ⊑ M →
    (∃ x : V, 104 ≤ Fintype.card V + (Finset.univ.filter fun w =>
      (∃ p z, M.Adj x p ∧ M.Adj p z ∧ M.Adj z w ∧ z ≠ x ∧ w ≠ p) ∧
      (∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card) →
    8 * Fintype.card V < (∑ x : V, (Finset.univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card) →
    (∀ x w : V, ¬ M.Adj x w →
      (Finset.univ.filter fun z => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧ M.Adj z w).card ≤ 2) →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    77 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → ¬ cycleGraph 5 ⊑ M → cycleGraph 7 ⊑ M → cycleGraph 9 ⊑ M →
    (∃ x : V, 104 ≤ Fintype.card V + (Finset.univ.filter fun w =>
      (∃ p z, M.Adj x p ∧ M.Adj p z ∧ M.Adj z w ∧ z ≠ x ∧ w ≠ p) ∧
      (∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card) →
    8 * Fintype.card V < (∑ x : V, (Finset.univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card) →
    (∃ x w : V, ¬ M.Adj x w ∧
      3 ≤ (Finset.univ.filter fun z => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧ M.Adj z w).card) →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ M _ hlo hhi hreg hno4 hno8 hnbip htri hC6 hno5 hC7 hC9 hov hsum
  by_cases hth : ∀ x w : V, ¬ M.Adj x w →
      (Finset.univ.filter fun z => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧ M.Adj z w).card ≤ 2
  · exact h1 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hno5 hC7 hC9 hov hsum hth
  · push Not at hth
    obtain ⟨x, w, hnw, h3⟩ := hth
    exact h2 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hno5 hC7 hC9 hov hsum ⟨x, w, hnw, h3⟩

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
