import OMAReductions.R_Erdos583_erdos_583_R1_H2_R2_H1_R1_H2_R1
/-!
Separate the bounded cyclomatic ranks three through six from the
original residual with seven or more independent cycles.
The latter retains every original hypothesis.
-/
namespace OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1_H2_R1_H2_R1
open SimpleGraph Finset

/-- The full finite cyclomatic ranks three through six, without
any leaf/parity/spanning-tree restrictions. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → n+2 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ n+5 →
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      G.IsDecomposition D ∧ D.card ≤ (n + 1) / 2

/-- The genuinely unbounded residual, cyclomatic number at least seven. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ¬ G.IsAcyclic →
      (n + 1) / 2 < G.edgeFinset.card →
      (∀ w u₁ u₂ : Fin n, u₁ ≠ u₂ → G.degree u₁ = 1 → G.degree u₂ = 1 →
        ¬ (G.Adj w u₁ ∧ G.Adj w u₂)) →
      (∀ u w : Fin n, G.degree u = 1 → G.Adj w u → 3 ≤ G.degree w) →
      (∃ v : Fin n, Even (G.degree v)) →
      2 ≤ (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card →
      (Finset.univ.filter (fun v : Fin n => Even (G.degree v))).card <
        4 * (G.edgeFinset.card - (n - 1)) →
      (∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T ≤ G → T.IsTree →
        (n + 1) / 2 < (Finset.univ.filter (fun v : Fin n => Odd (T.degree v))).card / 2 +
          (G.edgeFinset \ T.edgeFinset).card) →
      n+6 ≤ G.edgeFinset.card →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        G.IsDecomposition D ∧
        D.card ≤ (n + 1) / 2


theorem main : H1 → H2 → OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn G inst hc ha hd ht hl he htwo hs htree hq
  by_cases hm : G.edgeFinset.card ≤ n+5
  · exact h1 n (by omega) G hc (by omega) hm
  · exact h2 n hn G hc ha hd ht hl he htwo hs htree (by omega)

end OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1_H2_R1_H2_R1
