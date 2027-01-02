import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric

-- Step ReconstructionConjecture.reconstruction_conjecture.variants.tree.R1.H3.R1.H1
-- Credit: @jared-jasinski

section

open SimpleGraph

-- In a tree, the length of any path equals the graph distance between its endpoints.
private lemma tree_path_length {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, h⟩ := hT.connected.exists_path_of_dist u v
  rw [← h, (hT.existsUnique_path u v).unique hp hq]

-- A diametral path of `G` misses a vertex, so the subgraph it induces also occurs in `H`.
private lemma diam_le_diam {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hTG : G.IsTree) (hTH : H.IsTree)
    (h3 : ∃ v : V, 3 ≤ (G.neighborSet v).ncard)
    (hsub : ∀ (U : Type) [Fintype U] (Q : SimpleGraph U), Fintype.card U < Fintype.card V →
      {S : Finset V | Nonempty (G.induce (S : Set V) ≃g Q)}.ncard =
        {T : Finset W | Nonempty (H.induce (T : Set W) ≃g Q)}.ncard) :
    G.diam ≤ H.diam := by
  classical
  have := hTG.connected.nonempty
  have := hTH.connected.nonempty
  obtain ⟨v₀, h3⟩ := h3
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hpl⟩ := hTG.connected.exists_path_of_dist u v
  obtain ⟨x, hx⟩ : ∃ x, x ∉ p.support := by
    by_contra! h
    have : G.neighborSet v₀ ⊆ {(p.takeUntil v₀ (h _)).penultimate, (p.dropUntil v₀ (h _)).snd} := by
      intro w hw
      have hw' := h w
      rw [← p.take_spec (h v₀), Walk.mem_support_append_iff] at hw'
      exact hw'.imp (hTG.isAcyclic.eq_penultimate_of_adj_end (hp.takeUntil _) hw)
        (hTG.isAcyclic.eq_snd_of_adj_start (hp.dropUntil _) hw)
    have := (Set.ncard_le_ncard this).trans (Set.ncard_insert_le _ _)
    simp at this
    omega
  let S := p.support.toFinset
  have hS : S.card < Fintype.card V := Finset.card_lt_univ_of_notMem (mt List.mem_toFinset.mp hx)
  obtain ⟨T, ⟨e⟩⟩ := Set.nonempty_of_ncard_ne_zero <|
    (hsub _ (G.induce (S : Set V)) (by simpa)).symm.trans_ne <|
      Set.ncard_ne_zero_of_mem (a := S) ⟨.refl⟩
  let f := (Embedding.induce (T : Set W)).comp e.symm.toEmbedding
  have hm : ∀ y ∈ p.support, y ∈ (S : Set V) := fun _ => List.mem_toFinset.mpr
  have hq : (p.induce _ hm).IsPath := .of_map (f := (Embedding.induce _).toHom) (by rwa [Walk.map_induce])
  have h := tree_path_length hTH (hq.map (f := f.toHom) f.injective)
  rw [Walk.length_map, ← Walk.length_map (Embedding.induce _).toHom, Walk.map_induce] at h
  rw [← huv, ← hpl]
  exact h.trans_le (H.dist_le_diam (H.connected_iff_ediam_ne_top.mp hTH.connected))

-- Jordan's unique center of a finite tree of even diameter.
private lemma unique_center {V : Type} [Fintype V] {G : SimpleGraph V} (hT : G.IsTree)
    (r : ℕ) (hd : G.diam = 2 * r) :
    ∃ c : V, G.eccent c = r ∧ ∀ x, x ≠ c → (r : ℕ∞) < G.eccent x := by
  classical
  have := hT.connected.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hpl⟩ := hT.connected.exists_path_of_dist u v
  have hu : G.dist (p.getVert r) u = r := by
    rw [G.dist_comm, ← tree_path_length hT (hp.take r), Walk.take_length]; omega
  have hv : G.dist (p.getVert r) v = r := by
    rw [← tree_path_length hT (hp.drop r), Walk.drop_length]; omega
  have hc := p.getVert_mem_support r
  generalize p.getVert r = c at hu hv hc
  have hs : ∀ x, G.dist x u = G.dist x c + r ∨ G.dist x v = G.dist x c + r := by
    intro x
    obtain ⟨q1, h1, -⟩ := hT.connected.exists_path_of_dist x u
    obtain ⟨q2, h2, -⟩ := hT.connected.exists_path_of_dist x v
    have key : ∀ {y} (q : G.Walk x y), q.IsPath → c ∈ q.support →
        G.dist x y = G.dist x c + G.dist c y := by
      intro y q hq h
      rw [← tree_path_length hT hq, ← tree_path_length hT (hq.takeUntil h),
        ← tree_path_length hT (hq.dropUntil h), ← Walk.length_append, q.take_spec h]
    have h : c ∈ (q1.reverse.append q2).support := by
      apply (q1.reverse.append q2).support_bypass_subset_support
      rwa [(hT.existsUnique_path u v).unique (Walk.bypass_isPath _) hp]
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at h
    have := h.imp (key q1 h1) (key q2 h2)
    rwa [hu, hv] at this
  have hE := G.connected_iff_ediam_ne_top.mp hT.connected
  have e : ∀ a b, (G.dist a b : ℕ∞) = G.edist a b := fun a b => (hT.connected a b).coe_dist_eq_edist
  refine ⟨c, le_antisymm ((G.eccent_le_iff _ _).mpr fun x => ?_) ?_, fun x hx => ?_⟩
  · rw [← e, Nat.cast_le, G.dist_comm]
    have := hs x
    have := G.dist_le_diam hE (u := x) (v := u)
    have := G.dist_le_diam hE (u := x) (v := v)
    omega
  · exact hu ▸ (e c u).trans_le G.edist_le_eccent
  · have := hT.connected.pos_dist_of_ne hx
    obtain ⟨y, hy⟩ : ∃ y, r < G.dist x y :=
      (hs x).elim (fun _ => ⟨u, by omega⟩) fun _ => ⟨v, by omega⟩
    exact (Nat.cast_lt.mpr hy).trans_le ((e x y).trans_le G.edist_le_eccent)

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_variants_tree_R1_H3_R1.H1 := by
  intro V W _ _ hV G H σ hTG hTH _ hdeg h3 heven hkelly
  have hc := Fintype.card_congr σ
  have h3H : ∃ w : W, 3 ≤ (H.neighborSet w).ncard := by
    obtain ⟨v₀, hv₀⟩ := h3
    exact ⟨σ v₀, hdeg v₀ ▸ hv₀⟩
  have hd : G.diam = H.diam := le_antisymm (diam_le_diam hTG hTH h3 hkelly)
    (diam_le_diam hTH hTG h3H fun U _ Q h => (hkelly U Q (hc ▸ h)).symm)
  obtain ⟨r, hr⟩ := heven
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have := connected_iff_diam_ne_zero.mp hTG.connected
  obtain ⟨cG, hG1, hG2⟩ := unique_center hTG r (by omega)
  obtain ⟨cH, hH1, hH2⟩ := unique_center hTH r (by omega)
  exact ⟨r, cG, cH, by omega, by omega, by omega, hG1, hH1, hG2, hH2⟩

end
