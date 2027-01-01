import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Reduction `Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1` of the
dense C5+C6+C7 tail (`73 ≤ |V| ≤ 100`, `20 * |V| < 3 * ∑ c6Ord`).

Splits at `∑ |bN1| + 2 * ∑ c6Ord + ∑ |A| ≤ 24 * |V|` (H1, closed via the sharpened
Odysseus `routeReach` dead-space bound `125 * |V| ≤ |V|^2 + ∑ |bN1| + 2 * ∑ c6Ord + ∑ |A|`)
versus `24 * |V| < ∑ |bN1| + 2 * ∑ c6Ord + ∑ |A|` (H2, C5-dense band).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let c6 (x : V) := (Finset.univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
    let bN1 (x : V) := (Finset.univ.filter fun y : V => M.Adj x y ∧
      ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧ z ≠ x ∧ q ≠ p).card
    let A (x : V) := (Finset.univ.filter fun z : V => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧
      ∃ w z', z' ≠ z ∧ z' ≠ x ∧ ¬ M.Adj x w ∧ (∃ p', M.Adj x p' ∧ M.Adj p' z') ∧
        M.Adj z w ∧ M.Adj z' w).card
    73 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → cycleGraph 7 ⊑ M →
    (∃ x : V, 104 ≤ Fintype.card V + (Finset.univ.filter fun w =>
      (M.Adj x w ∨ ∃ p z, M.Adj x p ∧ M.Adj p z ∧ M.Adj z w ∧ z ≠ x ∧ w ≠ p) ∧
      (∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card) →
    20 * Fintype.card V < 3 * ∑ x : V, c6 x →
    (∑ x : V, bN1 x) + 2 * (∑ x : V, c6 x) + (∑ x : V, A x) ≤ 24 * Fintype.card V →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let c6 (x : V) := (Finset.univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
    let bN1 (x : V) := (Finset.univ.filter fun y : V => M.Adj x y ∧
      ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧ z ≠ x ∧ q ≠ p).card
    let A (x : V) := (Finset.univ.filter fun z : V => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧
      ∃ w z', z' ≠ z ∧ z' ≠ x ∧ ¬ M.Adj x w ∧ (∃ p', M.Adj x p' ∧ M.Adj p' z') ∧
        M.Adj z w ∧ M.Adj z' w).card
    73 ≤ Fintype.card V → Fintype.card V ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → cycleGraph 7 ⊑ M →
    (∃ x : V, 104 ≤ Fintype.card V + (Finset.univ.filter fun w =>
      (M.Adj x w ∨ ∃ p z, M.Adj x p ∧ M.Adj p z ∧ M.Adj z w ∧ z ≠ x ∧ w ≠ p) ∧
      (∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card) →
    20 * Fintype.card V < 3 * ∑ x : V, c6 x →
    24 * Fintype.card V < (∑ x : V, bN1 x) + 2 * (∑ x : V, c6 x) + (∑ x : V, A x) →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 V _ M _ hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hC7 hov hc6
  by_cases hsum :
      (∑ x : V, (Finset.univ.filter fun y : V => M.Adj x y ∧
        ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧ z ≠ x ∧ q ≠ p).card) +
      2 * (∑ x : V, (Finset.univ.filter fun t : V × V × V =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
        (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
        M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card) +
      (∑ x : V, (Finset.univ.filter fun z : V => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧
        ∃ w z', z' ≠ z ∧ z' ≠ x ∧ ¬ M.Adj x w ∧ (∃ p', M.Adj x p' ∧ M.Adj p' z') ∧
          M.Adj z w ∧ M.Adj z' w).card) ≤ 24 * Fintype.card V
  · exact h1 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hC7 hov hc6 hsum
  · exact h2 V M hlo hhi hreg hno4 hno8 hnbip htri hC6 hC5 hC7 hov hc6 (Nat.lt_of_not_le hsum)

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
