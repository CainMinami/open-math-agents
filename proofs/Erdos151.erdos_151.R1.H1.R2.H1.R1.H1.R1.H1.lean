import OMAReductions.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1

-- Credit: @Qwert-ly

open Finset SimpleGraph

namespace Erdos151H1Helper

-- Adding an edge between vertices without a common neighbor creates no triangle.
private lemma old_triangle_side {V : Type} (G : SimpleGraph V) (u v : V)
    (apart : ¬ ∃ w, G.Adj u w ∧ G.Adj v w) {x y z : V}
    (xy : (G ⊔ edge u v).Adj x y) (xz : (G ⊔ edge u v).Adj x z)
    (yz : (G ⊔ edge u v).Adj y z) : G.Adj x y := by
  rcases (sup_adj G (edge u v) x y).mp xy with h | added
  · exact h
  have inG {a : V} (az : (G ⊔ edge u v).Adj a z) (hu : u ≠ z) (hv : v ≠ z) :
      G.Adj a z := by
    rcases (sup_adj G (edge u v) a z).mp az with h | h
    · exact h
    rcases (edge_adj ..).mp h with ⟨h | h, _⟩
    · exact (hv h.2.symm).elim
    · exact (hu h.2.symm).elim
  rcases (edge_adj ..).mp added with ⟨h | h, _⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact (apart ⟨z, inG xz xz.ne yz.ne, inG yz xz.ne yz.ne⟩).elim
  · obtain ⟨rfl, rfl⟩ := h
    exact (apart ⟨z, inG yz yz.ne xz.ne, inG xz yz.ne xz.ne⟩).elim

-- Every pair in a clique of size at least three has a third vertex in the clique.
private lemma old_clique {n : ℕ} {L G : SimpleGraph (Fin n)}
    (old : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → L.Adj x y)
    {s : Finset (Fin n)} (hs : G.IsClique (s : Set (Fin n))) (hsize : 2 < s.card) :
    L.IsClique (s : Set (Fin n)) := by
  intro x hx y hy hxy
  have small : ({x, y} : Finset (Fin n)).card < s.card :=
    lt_of_le_of_lt Finset.card_le_two hsize
  obtain ⟨z, hz, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have hxz : x ≠ z := fun e => hout (mem_insert.mpr (.inl e.symm))
  have hyz : y ≠ z := fun e => hout (mem_insert.mpr (.inr (mem_singleton.mpr e.symm)))
  exact old (hs hx hy hxy) (hs hx hz hxz) (hs hy hz hyz)

private lemma saturate_triangles {n : ℕ} (L : SimpleGraph (Fin n)) :
    ∃ G : SimpleGraph (Fin n), L ≤ G ∧
      (∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → L.Adj x y) ∧
      (∀ t, L.IsBigMaximalClique t → G.IsBigMaximalClique t) ∧
      (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) := by
  let P (E : SimpleGraph (Fin n)) : Prop :=
    ∀ ⦃x y z⦄, E.Adj x y → E.Adj x z → E.Adj y z → L.Adj x y
  have base : P L := by
    intro x y z xy _ _
    exact xy
  obtain ⟨G, hLG, best⟩ := Finite.exists_le_maximal base
  have old : P G := best.1
  refine ⟨G, hLG, old, ?_, ?_⟩
  · intro t ht
    refine ⟨⟨ht.1.1.mono hLG, ?_⟩, ht.2⟩
    intro s hs hts
    by_contra hst
    -- A strict extension would already be a clique in L.
    have hsub : t ⊂ s := Finset.ssubset_def.mpr ⟨hts, hst⟩
    have hsize : 2 < s.card := lt_of_le_of_lt ht.2 (Finset.card_lt_card hsub)
    exact hst (ht.1.2 (old_clique old hs hsize) hts)
  · intro u v uv missing
    by_contra apart
    have extP : P (G ⊔ edge u v) := by
      intro x y z xy xz yz
      exact old (old_triangle_side G u v apart xy xz yz)
        (old_triangle_side G u v apart xz xy yz.symm)
        (old_triangle_side G u v apart yz xy.symm xz.symm)
    exact (lt_sup_edge G u v uv missing).not_ge (best.2 extP le_sup_left)

private lemma transversal_mono_cliques {n : ℕ} (L G : SimpleGraph (Fin n))
    (keep : ∀ t, L.IsBigMaximalClique t → G.IsBigMaximalClique t) :
    L.cliqueTransversalNumber ≤ G.cliqueTransversalNumber := by
  have ex : {k | ∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = k}.Nonempty := by
    refine ⟨univ.card, univ, ?_, rfl⟩
    intro t ht
    obtain ⟨x, _, hx, _, _⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x, hx, mem_univ _⟩
  obtain ⟨T, hits, size⟩ := Nat.sInf_mem ex
  exact csInf_le' ⟨T, (fun t ht => hits t (keep t ht)), size⟩

open scoped Classical in
private lemma bound_by_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.cliqueTransversalNumber ≤ n - (univ.filter (G.Adj v)).card := by
  let N := univ.filter (G.Adj v)
  have hits : G.IsCliqueTransversal Nᶜ := by
    intro t ht
    by_contra miss
    have adj (w : Fin n) (hw : w ∈ t) : G.Adj v w := by
      have hwN : w ∈ N := by
        by_contra hwN'
        exact miss ⟨w, hw, mem_compl.mpr hwN'⟩
      exact (mem_filter.mp hwN).2
    have hc : G.IsClique (↑(insert v t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun w hw _ => adj w hw)
    have hv : v ∈ t := ht.1.2 hc (subset_insert _ _) (mem_insert_self _ _)
    exact G.irrefl (adj v hv)
  exact csInf_le' ⟨Nᶜ, hits, by rw [card_compl, Fintype.card_fin]⟩

end Erdos151H1Helper

open Erdos151H1Helper

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1.H1
  intro n F hF bad
  classical
  let tau (J : SimpleGraph (Fin n)) := J.cliqueTransversalNumber
  let b := n - Erdos151.H n
  let c (J : SimpleGraph (Fin n)) := (J.cliqueFinset 3).card
  let P := univ.filter (fun J : SimpleGraph (Fin n) => J.CliqueFree 4 ∧ b < tau J)
  have nonempty : P.Nonempty := ⟨F, mem_filter.mpr ⟨mem_univ _, hF, bad⟩⟩
  obtain ⟨L, hL, hmin⟩ := Finset.exists_min_image P c nonempty
  obtain ⟨freeL, badL⟩ := (mem_filter.mp hL).2
  obtain ⟨G, _, old, keep, saturated⟩ := saturate_triangles L
  have oldN {k : ℕ} {s : Finset (Fin n)} (hk : 2 < k) (hs : G.IsNClique k s) :
      L.IsNClique k s := by
    have hsize : 2 < s.card := hs.card_eq.symm ▸ hk
    exact ⟨old_clique old hs.isClique hsize, hs.card_eq⟩
  have freeG : G.CliqueFree 4 := by
    intro s hs
    exact freeL s (oldN (by decide : 2 < 4) hs)
  have fewer : c G ≤ c L := by
    change (G.cliqueFinset 3).card ≤ (L.cliqueFinset 3).card
    apply Finset.card_le_card
    intro s hs
    exact mem_cliqueFinset_iff.mpr (oldN (by decide : 2 < 3) (mem_cliqueFinset_iff.mp hs))
  have badG : b < tau G := lt_of_lt_of_le badL (transversal_mono_cliques L G keep)
  refine ⟨G, freeG, badG, saturated, ?_, ?_⟩
  · intro v
    apply lt_of_not_ge
    intro h
    exact badG.not_ge ((bound_by_degree G v).trans (Nat.sub_le_sub_left h n))
  · intro J freeJ smaller
    have bound : tau J ≤ b := by
      by_contra h
      have hJ : J ∈ P := mem_filter.mpr ⟨mem_univ _, freeJ, lt_of_not_ge h⟩
      exact smaller.not_ge (fewer.trans (hmin J hJ))
    exact lt_of_le_of_lt bound badG
