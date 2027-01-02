import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5

/-
Proof of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R5.H1`
(Konig 1916). A regular bipartite graph of positive degree has a perfect matching (Hall). In a
bipartite cubic graph take one such matching M0, then a second one M1 in the 2-regular graph left
after deleting M0. The triple (M0, M1, M0) has no common edge.
-/

namespace OMA.FanRaspaudR5H1

open SimpleGraph Finset
open scoped Classical

/-- A regular bipartite graph of positive degree has a perfect matching. -/
lemma exists_perfectMatching {n d : ℕ} (hd : 0 < d) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hreg : ∀ v, H.degree v = d) (c : Fin n → Bool)
    (hbip : ∀ u v, H.Adj u v → c u ≠ c v) : ∃ M : H.Subgraph, M.IsPerfectMatching := by
  refine exists_isPerfectMatching_of_forall_ncard_le (p₁ := {v | c v})
    ⟨disjoint_compl_right, fun u v h => by have := hbip u v h; grind⟩ fun s => ?_
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Nat.le_of_mul_le_mul_right (card_mul_le_card_mul H.Adj
    (fun a ha => (hreg a).ge.trans <| card_le_card fun x hx => ?_)
    fun b _ => (hreg b) ▸ card_le_card fun x hx => ?_) hd
  · simp [bipartiteAbove] at ha hx ⊢
    exact ⟨⟨a, ha, hx⟩, hx⟩
  · simp [bipartiteBelow] at hx ⊢
    exact hx.2.symm

end OMA.FanRaspaudR5H1

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5.H1 := by
  classical
  intro n _ _ G _ hcub _ _ ⟨c, hbip⟩
  obtain ⟨M0, h0⟩ := OMA.FanRaspaudR5H1.exists_perfectMatching three_pos G hcub c hbip
  have h2 : ∀ v, (G.deleteEdges M0.edgeSet).degree v = 2 := fun v => by
    obtain ⟨w, hw, hu⟩ := h0.1 (h0.2 v)
    have e : (G.deleteEdges M0.edgeSet).neighborFinset v = (G.neighborFinset v).erase w := by
      ext u
      have : M0.Adj v u ↔ u = w := ⟨hu u, fun h => h ▸ hw⟩
      simp [this, and_comm]
    exact (congrArg _ e).trans <| (Finset.card_erase_of_mem <| by simpa using M0.adj_sub hw).trans <|
      congrArg (· - 1) (hcub v)
  obtain ⟨M1, h1⟩ := OMA.FanRaspaudR5H1.exists_perfectMatching two_pos _ h2 c
    fun u v h => hbip u v h.1
  refine ⟨![M0, G.toSubgraph M1.spanningCoe (M1.spanningCoe_le.trans sdiff_le), M0], fun i => ?_,
    Sym2.ind fun u v ⟨a, b, _⟩ => (SimpleGraph.deleteEdges_adj.mp (M1.adj_sub b)).2 a⟩
  fin_cases i
  exacts [h0, ⟨fun v _ => h1.1 (h1.2 v), fun _ => trivial⟩, h0]
