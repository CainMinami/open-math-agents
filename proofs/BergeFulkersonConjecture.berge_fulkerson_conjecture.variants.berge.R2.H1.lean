import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R2

/-
Proof of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge.R2.H1` (Konig 1916):
every finite bipartite cubic graph decomposes into three pairwise edge-disjoint perfect
matchings via Hall's Marriage Theorem (`SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le`),
which gives the required perfect-matching edge cover.
-/

namespace OMA.BergeR2H1

open SimpleGraph Finset BergeFulkersonConjecture
open scoped Classical

/-- In any `d`-regular (`d ≥ 1`) bipartite simple graph on `Fin n`, Hall's Marriage Theorem
yields a perfect matching. -/
lemma exists_perfectMatching_of_regular_bipartite {n d : ℕ} (hd : 1 ≤ d)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hreg : ∀ v : Fin n, H.degree v = d)
    (c : Fin n → Bool) (hbip : ∀ u v, H.Adj u v → c u ≠ c v) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨p, q, h⟩ := IsBipartite.exists_isBipartiteWith (Coloring.mk c (hbip _ _)).colorable
  refine exists_isPerfectMatching_of_forall_ncard_le h fun s => ?_
  obtain ⟨s, rfl⟩ := s.toFinite.exists_finset_coe
  rw [show (⋃ x ∈ (s : Set (Fin n)), H.neighborSet x) = s.biUnion (H.neighborFinset ·) by simp,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine Nat.le_of_mul_le_mul_right
    (card_mul_le_card_mul H.Adj (m := d) (n := d) (fun a ha => ?_) fun b _ => ?_) hd
  · rw [← hreg a, ← card_neighborFinset_eq_degree]
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨a, ha, hx⟩, (mem_neighborFinset ..).mp hx⟩
  · rw [← hreg b, ← card_neighborFinset_eq_degree]
    exact card_le_card fun x hx => (mem_neighborFinset ..).mpr (mem_filter.mp hx).2.symm

/-- Deleting a perfect matching from a `(d + 1)`-regular simple graph leaves a `d`-regular
simple graph. -/
lemma degree_delete_matching {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hreg : ∀ v : Fin n, H.degree v = d + 1)
    (M : H.Subgraph) (hpm : M.IsPerfectMatching) (v : Fin n) :
    (H \ M.spanningCoe).degree v = d := by
  classical
  obtain ⟨w, hw, hw_uniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hpm v
  have : (H \ M.spanningCoe).neighborFinset v = (H.neighborFinset v).erase w := by
    ext u
    simp [show M.Adj v u ↔ u = w from ⟨hw_uniq u, (· ▸ hw)⟩, and_comm]
  rw [← card_neighborFinset_eq_degree, this,
    card_erase_of_mem ((H.mem_neighborFinset v w).mpr (M.adj_sub hw)),
    card_neighborFinset_eq_degree, hreg, Nat.add_sub_cancel]

end OMA.BergeR2H1

open SimpleGraph in
theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R2.H1 := by
  classical
  intro n _ _ G _ hcub _ _ ⟨c, hbip⟩
  -- peel off a first perfect matching from G, then a second one; the rest is the third
  obtain ⟨M0, hM0⟩ := OMA.BergeR2H1.exists_perfectMatching_of_regular_bipartite
    (by omega : 1 ≤ 3) G hcub c hbip
  let G1 := G \ M0.spanningCoe
  have hG1 : ∀ v, G1.degree v = 2 := OMA.BergeR2H1.degree_delete_matching G hcub M0 hM0
  obtain ⟨M1, hM1⟩ := OMA.BergeR2H1.exists_perfectMatching_of_regular_bipartite
    (by omega : 1 ≤ 2) G1 hG1 c fun u v h => hbip u v h.1
  let G2 := G1 \ M1.spanningCoe
  have hG2 : ∀ v, G2.degree v = 1 := OMA.BergeR2H1.degree_delete_matching G1 hG1 M1 hM1
  let P : Fin 3 → G.Subgraph := ![M0,
    toSubgraph M1.spanningCoe (M1.spanningCoe_le.trans sdiff_le),
    toSubgraph G2 (sdiff_le.trans sdiff_le)]
  refine OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R2.cover_of_three_matchings
    G hcub P ?_ ?_
  · intro k
    fin_cases k
    · exact hM0
    · exact Subgraph.isPerfectMatching_iff.mpr (Subgraph.isPerfectMatching_iff.mp hM1 :)
    · exact Subgraph.isPerfectMatching_iff.mpr fun v => degree_eq_one_iff_existsUnique_adj.mp (hG2 v)
  · intro j k hjk u v ⟨hj, hk⟩
    have h1 : M1.Adj u v → ¬ M0.Adj u v := fun h => (M1.adj_sub h).2
    fin_cases j <;> fin_cases k
    exacts [hjk rfl, h1 hk hj, hk.1.2 hj, h1 hj hk, hjk rfl, hk.2 hj, hj.1.2 hk, hj.2 hk, hjk rfl]
