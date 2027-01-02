import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R4

/-! König's regular bipartite matching argument. We use Hall's theorem from
   Mathlib.Combinatorics.SimpleGraph.Hall (Vlad Tsyrklevich) and the doubling
   lemma cover_of_three_matchings from the parent R4 reduction. -/

open SimpleGraph BergeFulkersonConjecture
open OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R4

open scoped Classical

namespace OMA.BipartiteCubic

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Count ordered adjacent pairs between a set and its neighborhood. -/
private lemma expansion (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hd : 0 < d) (hr : ∀ x, H.degree x = d) (s : Set V) :
    s.ncard ≤ (⋃ x ∈ s, H.neighborSet x).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine Nat.le_of_mul_le_mul_right ?_ hd
  refine Finset.card_mul_le_card_mul H.Adj ?_ ?_
  · intro x hx
    rw [← hr x, ← H.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro y hy
    have h := (H.mem_neighborFinset x y).mp hy
    exact (Finset.mem_bipartiteAbove _).mpr
      ⟨Set.mem_toFinset.mpr (Set.mem_biUnion (Set.mem_toFinset.mp hx) h), h⟩
  · intro y _
    rw [← hr y, ← H.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro x hx
    exact (H.mem_neighborFinset y x).mpr ((Finset.mem_bipartiteBelow _).mp hx).2.symm

/-- Removing one perfect matching erases one neighbor at every vertex. -/
private lemma residual (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hr : ∀ x, H.degree x = d + 1) (M : H.Subgraph) (hm : M.IsPerfectMatching) (x : V) :
    (H \ M.spanningCoe).degree x = d := by
  classical
  obtain ⟨y, hy, hu⟩ := Subgraph.isPerfectMatching_iff.mp hm x
  have he : (H \ M.spanningCoe).neighborFinset x = (H.neighborFinset x).erase y := by
    ext z
    rw [mem_neighborFinset, sdiff_adj, Finset.mem_erase, mem_neighborFinset]
    exact ⟨fun h => ⟨fun hz => h.2 (hz.symm ▸ hy), h.1⟩,
      fun h => ⟨h.2, fun hz => h.1 (hu z hz)⟩⟩
  rw [← card_neighborFinset_eq_degree, he, Finset.card_erase_of_mem
    ((H.mem_neighborFinset x y).mpr (M.adj_sub hy)), card_neighborFinset_eq_degree, hr,
    Nat.add_sub_cancel]

/-- Repeatedly apply Hall and remove the resulting matching, keeping all
    matchings as subgraphs of the original graph. -/
private lemma decompose (G : SimpleGraph V) {s t : Set V} (hb : G.IsBipartiteWith s t)
    (d : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] (hG : H ≤ G)
    (hr : ∀ x, H.degree x = d) :
    ∃ P : Fin d → G.Subgraph, (∀ i, (P i).IsPerfectMatching) ∧
      (∀ i u v, (P i).Adj u v → H.Adj u v) ∧
      (∀ i j, i ≠ j → ∀ u v, ¬ ((P i).Adj u v ∧ (P j).Adj u v)) := by
  classical
  induction d generalizing H with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    have hbH : H.IsBipartiteWith s t := ⟨hb.disjoint, fun _ _ h => hb.mem_of_adj (hG h)⟩
    obtain ⟨M, hm⟩ := exists_isPerfectMatching_of_forall_ncard_le hbH
      (expansion H (Nat.succ_pos k) hr)
    obtain ⟨Q, hq, hsub, hdis⟩ := ih (H \ M.spanningCoe) (le_trans sdiff_le hG)
      (residual H hr M hm)
    let P := G.toSubgraph M.spanningCoe (le_trans M.spanningCoe_le hG)
    refine ⟨Fin.cons P Q, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, Subgraph.isPerfectMatching_iff]
        intro x
        obtain ⟨y, hy, hu⟩ := Subgraph.isPerfectMatching_iff.mp hm x
        exact ⟨y, hy, hu⟩
      | succ i => exact hq i
    · intro i u v h
      cases i using Fin.cases with
      | zero => exact M.adj_sub h
      | succ i => exact (hsub i u v h).1
    · intro i j hij u v h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact hij rfl
      · exact (hsub _ u v h.2).2 h.1
      · exact (hsub _ u v h.1).2 h.2
      · exact hdis _ _ (fun e => hij (congrArg Fin.succ e)) u v h

end OMA.BipartiteCubic

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R4.H1 := by
  intro n _ _ G _ hcub _ _ hb
  obtain ⟨c, hc⟩ := hb
  have hpart : G.IsBipartiteWith {x | c x = false} {x | c x = true} := by
    constructor
    · exact Set.disjoint_left.mpr fun x hx hy => Bool.false_ne_true (hx.symm.trans hy)
    · intro x y h
      have hne := hc x y h
      change c x = false ∧ c y = true ∨ c x = true ∧ c y = false
      cases hx : c x <;> cases hy : c y <;> simp_all
  obtain ⟨P, hp, _, hdis⟩ := OMA.BipartiteCubic.decompose G hpart 3 G le_rfl hcub
  exact cover_of_three_matchings G hcub P hp hdis
