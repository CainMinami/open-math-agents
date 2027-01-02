import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5

/-
Proof of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R5.H1` (Konig 1916):
every finite bipartite cubic graph decomposes into three pairwise edge-disjoint perfect
matchings via Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`),
yielding a Berge-Fulkerson 6-perfect-matching double cover.
-/

namespace OMA.FanRaspaudR5H1

open SimpleGraph Finset BergeFulkersonConjecture
open scoped Classical

/-- In any `d`-regular (`d ≥ 1`) bipartite simple graph on `Fin n`, both bipartition classes have
equal cardinality and Hall's Marriage Theorem yields an involution-defined perfect matching. -/
lemma exists_perfectMatching_of_regular_bipartite {n d : ℕ} (hd : 1 ≤ d)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hreg : ∀ v : Fin n, H.degree v = d)
    (c : Fin n → Bool) (hbip : ∀ u v, H.Adj u v → c u ≠ c v) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  classical
  let L := {u : Fin n // c u = false}
  let R := {v : Fin n // c v = true}
  let t : L → Finset R := fun u => Finset.univ.filter fun v : R => H.Adj u.1 v.1
  have ht_card : ∀ u : L, (t u).card = d := by
    intro u
    have hbij : (t u).card = (H.neighborFinset u.1).card := by
      refine Finset.card_bij (fun (v : R) _ => v.1) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv
        exact (H.mem_neighborFinset u.1 v.1).mpr hv.2
      · intro v1 _ v2 _ h
        exact Subtype.ext h
      · intro w hw
        have hadj : H.Adj u.1 w := (H.mem_neighborFinset u.1 w).mp hw
        have hcw : c w = true := by
          have hne := hbip u.1 w hadj
          rw [u.2] at hne
          cases h : c w <;> simp_all
        refine ⟨⟨w, hcw⟩, ?_, rfl⟩
        simp [t, hadj]
    rw [hbij]
    exact hreg u.1
  have hrev_card : ∀ v : R, (Finset.univ.filter fun u : L => H.Adj u.1 v.1).card = d := by
    intro v
    have hbij : (Finset.univ.filter fun u : L => H.Adj u.1 v.1).card =
        (H.neighborFinset v.1).card := by
      refine Finset.card_bij (fun (u : L) _ => u.1) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        exact (H.mem_neighborFinset v.1 u.1).mpr hu.2.symm
      · intro u1 _ u2 _ h
        exact Subtype.ext h
      · intro w hw
        have hadj : H.Adj v.1 w := (H.mem_neighborFinset v.1 w).mp hw
        have hcw : c w = false := by
          have hne := hbip v.1 w hadj
          rw [v.2] at hne
          cases h : c w <;> simp_all
        refine ⟨⟨w, hcw⟩, ?_, rfl⟩
        simp [hadj.symm]
    rw [hbij]
    exact hreg v.1
  have hLR_card : Fintype.card L = Fintype.card R := by
    have h1 : ∑ u : L, (t u).card =
        ((Finset.univ : Finset L) ×ˢ (Finset.univ : Finset R)
          |>.filter fun p => H.Adj p.1.1 p.2.1).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
    have h2 : ∑ v : R, (Finset.univ.filter fun u : L => H.Adj u.1 v.1).card =
        ((Finset.univ : Finset L) ×ˢ (Finset.univ : Finset R)
          |>.filter fun p => H.Adj p.1.1 p.2.1).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_filter]
    have hsumL : ∑ u : L, (t u).card = Fintype.card L * d := by
      simp [ht_card]
    have hsumR : ∑ v : R, (Finset.univ.filter fun u : L => H.Adj u.1 v.1).card =
        Fintype.card R * d := by
      simp [hrev_card]
    have heq : Fintype.card L * d = Fintype.card R * d := by
      rw [← hsumL, h1, ← h2, hsumR]
    exact Nat.eq_of_mul_eq_mul_right (by omega) heq
  have hhall : ∀ S : Finset L, S.card ≤ (S.biUnion t).card := by
    intro S
    have hleft : S.card * d = ∑ u ∈ S, (t u).card := by
      simp [ht_card]
    have hdouble : ∑ u ∈ S, (t u).card =
        ∑ v ∈ S.biUnion t, (S.filter fun u => H.Adj u.1 v.1).card := by
      have h1 : ∑ u ∈ S, (t u).card =
          ((S ×ˢ S.biUnion t).filter fun p => H.Adj p.1.1 p.2.1).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hsub : t u ⊆ S.biUnion t := Finset.subset_biUnion_of_mem t hu
        rw [← Finset.sum_subset hsub]
        · simp only [Finset.card_eq_sum_ones]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hadj : H.Adj u.1 v.1 := (Finset.mem_filter.mp hv).2
          simp [hadj]
        · intro v _ hvnot
          have hnot : ¬ H.Adj u.1 v.1 := fun hadj => hvnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
          simp [hnot]
      have h2 : ∑ v ∈ S.biUnion t, (S.filter fun u => H.Adj u.1 v.1).card =
          ((S ×ˢ S.biUnion t).filter fun p => H.Adj p.1.1 p.2.1).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_filter]
      exact h1.trans h2.symm
    have hright : ∑ v ∈ S.biUnion t, (S.filter fun u => H.Adj u.1 v.1).card ≤
        (S.biUnion t).card * d := by
      calc ∑ v ∈ S.biUnion t, (S.filter fun u => H.Adj u.1 v.1).card
          ≤ ∑ v ∈ S.biUnion t, (Finset.univ.filter fun u : L => H.Adj u.1 v.1).card := by
            refine Finset.sum_le_sum fun v _ => Finset.card_le_card ?_
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact hu.2
        _ = (S.biUnion t).card * d := by simp [hrev_card]
    have hmul : S.card * d ≤ (S.biUnion t).card * d := by
      rw [hleft, hdouble]
      exact hright
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hLR_card⟩
  let e : L ≃ R := Equiv.ofBijective f hf_bij
  have he_adj : ∀ u : L, H.Adj u.1 (e u).1 := fun u =>
    (Finset.mem_filter.mp (hf_mem u)).2
  let σ : Fin n → Fin n := fun x =>
    if hx : c x = false then (e ⟨x, hx⟩).1
    else (e.symm ⟨x, by cases h : c x <;> simp_all⟩).1
  have hσ_invol : ∀ x : Fin n, σ (σ x) = x := by
    intro x
    by_cases hx : c x = false
    · have h1 : σ x = (e ⟨x, hx⟩).1 := by simp [σ, hx]
      have hc1 : c (e ⟨x, hx⟩).1 = true := (e ⟨x, hx⟩).2
      have hne1 : c (e ⟨x, hx⟩).1 ≠ false := by rw [hc1]; decide
      rw [h1]
      dsimp only [σ]
      rw [dif_neg hne1]
      have hsub : (⟨(e ⟨x, hx⟩).1, by cases h : c (e ⟨x, hx⟩).1 <;> simp_all⟩ : R) = e ⟨x, hx⟩ :=
        Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
    · have hc : c x = true := by cases h : c x <;> simp_all
      have h1 : σ x = (e.symm ⟨x, hc⟩).1 := by simp [σ, hx]
      have hc1 : c (e.symm ⟨x, hc⟩).1 = false := (e.symm ⟨x, hc⟩).2
      rw [h1]
      simp only [σ, hc1, ↓reduceDIte]
      have hsub : (⟨(e.symm ⟨x, hc⟩).1, hc1⟩ : L) = e.symm ⟨x, hc⟩ := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
  have hσ_adj : ∀ x : Fin n, H.Adj x (σ x) := by
    intro x
    by_cases hx : c x = false
    · simp only [σ, hx, ↓reduceDIte]
      exact he_adj ⟨x, hx⟩
    · have hc : c x = true := by cases h : c x <;> simp_all
      dsimp only [σ]
      rw [dif_neg hx]
      have hadj := he_adj (e.symm ⟨x, hc⟩)
      simpa only [Equiv.apply_symm_apply] using hadj.symm
  let M : H.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => v = σ u
      adj_sub := fun {u v} h => h ▸ hσ_adj u
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v h => by rw [h, hσ_invol u]⟩ }
  refine ⟨M, ?_⟩
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro u
  exact ⟨σ u, rfl, fun w hw => hw⟩

/-- Deleting a perfect matching from a `(d + 1)`-regular simple graph leaves a `d`-regular
simple graph. -/
lemma degree_delete_matching {n d : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hreg : ∀ v : Fin n, H.degree v = d + 1)
    (M : H.Subgraph) (hpm : M.IsPerfectMatching) :
    let H' : SimpleGraph (Fin n) := H.deleteEdges M.edgeSet
    ∀ v : Fin n, H'.degree v = d := by
  classical
  intro H' v
  obtain ⟨w, hw, hw_uniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hpm v
  have hw_mem : w ∈ H.neighborFinset v := (H.mem_neighborFinset v w).mpr (M.adj_sub hw)
  have hfilt : H'.neighborFinset v = (H.neighborFinset v).erase w := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, H', SimpleGraph.deleteEdges_adj,
      Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨hHu, hnotM⟩
      exact ⟨fun h => hnotM (h ▸ hw), hHu⟩
    · rintro ⟨hne, hHu⟩
      exact ⟨hHu, fun hM => hne (hw_uniq u hM)⟩
  change (H'.neighborFinset v).card = d
  rw [hfilt, Finset.card_erase_of_mem hw_mem]
  have hdeg : (H.neighborFinset v).card = d + 1 := hreg v
  omega

end OMA.FanRaspaudR5H1

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5.H1 := by
  classical
  intro n _ _ G _ hcub _ _ ⟨c, hbip⟩
  -- Step 1: peel off first perfect matching M0 from 3-regular bipartite G
  obtain ⟨M0, hM0_pm⟩ :=
    OMA.FanRaspaudR5H1.exists_perfectMatching_of_regular_bipartite (by omega : 1 ≤ 3)
      G hcub c hbip
  let G1 : SimpleGraph (Fin n) := G.deleteEdges M0.edgeSet
  have hG1_reg : ∀ v : Fin n, G1.degree v = 2 :=
    OMA.FanRaspaudR5H1.degree_delete_matching G hcub M0 hM0_pm
  have hG1_bip : ∀ u v, G1.Adj u v → c u ≠ c v := fun u v h => hbip u v h.1
  -- Step 2: peel off second perfect matching M1 from 2-regular bipartite G1
  obtain ⟨M1', hM1'_pm⟩ :=
    OMA.FanRaspaudR5H1.exists_perfectMatching_of_regular_bipartite (by omega : 1 ≤ 2)
      G1 hG1_reg c hG1_bip
  let G2 : SimpleGraph (Fin n) := G1.deleteEdges M1'.edgeSet
  have hG2_reg : ∀ v : Fin n, G2.degree v = 1 :=
    OMA.FanRaspaudR5H1.degree_delete_matching G1 hG1_reg M1' hM1'_pm
  -- Lift M1' and G2 (which is 1-regular, hence already a perfect matching!) to subgraphs of G
  let M1 : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => M1'.Adj u v
      adj_sub := fun {u v} h => (M1'.adj_sub h).1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => M1'.symm.symm _ _ h⟩ }
  let M2 : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => G2.Adj u v
      adj_sub := fun {u v} h => h.1.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hM1_pm : M1.IsPerfectMatching := by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    exact SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM1'_pm v
  have hM2_pm : M2.IsPerfectMatching := by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    have hcard1 : (G2.neighborFinset v).card = 1 := hG2_reg v
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨w, ?_, fun u hu => ?_⟩
    · have hmem : w ∈ G2.neighborFinset v := by rw [hw]; simp
      exact (G2.mem_neighborFinset v w).mp hmem
    · have hmem : u ∈ G2.neighborFinset v := (G2.mem_neighborFinset v u).mpr hu
      rw [hw, Finset.mem_singleton] at hmem
      exact hmem
  let P : Fin 3 → G.Subgraph
    | ⟨0, _⟩ => M0
    | ⟨1, _⟩ => M1
    | ⟨2, _⟩ => M2
  refine OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5.cover_of_three_matchings
    G hcub P ?_ ?_
  · intro k
    fin_cases k
    · exact hM0_pm
    · exact hM1_pm
    · exact hM2_pm
  · intro j k hjk u v ⟨hj, hk⟩
    fin_cases j <;> fin_cases k <;> dsimp only [P, M1, M2] at hj hk
    · exact hjk rfl
    · have h1 := M1'.adj_sub hk
      rw [SimpleGraph.deleteEdges_adj] at h1
      exact h1.2 hj
    · have h1 : G2.Adj u v := hk
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj] at h1
      exact h1.1.2 hj
    · have h1 := M1'.adj_sub hj
      rw [SimpleGraph.deleteEdges_adj] at h1
      exact h1.2 hk
    · exact hjk rfl
    · have h1 : G2.Adj u v := hk
      rw [SimpleGraph.deleteEdges_adj] at h1
      exact h1.2 hj
    · have h1 : G2.Adj u v := hj
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj] at h1
      exact h1.1.2 hk
    · have h1 : G2.Adj u v := hj
      rw [SimpleGraph.deleteEdges_adj] at h1
      exact h1.2 hk
    · exact hjk rfl
