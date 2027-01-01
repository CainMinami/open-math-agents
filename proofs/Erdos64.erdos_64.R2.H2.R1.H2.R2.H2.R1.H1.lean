import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H2_R2_H2_R1

-- Credit: @sashaMSU

/-!
A square-free graph of minimum degree three cannot have order nine.
Handshaking gives a high-degree vertex and disjoint two-step branches
bound its degree by four. Its four nonneighbors induce minimum degree
at least two. A missing edge on these vertices would have two common
neighbors, while a clique is equally impossible.
-/

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro n G _ _ lo hi mind _ _ _ _ common
  exfalso
  have high : ∃ x, 4 ≤ G.degree x := by
    by_contra! h
    have reg (x) : G.degree x = 3 := by
      have := mind.trans (G.minDegree_le_degree x)
      have := h x
      omega
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [reg,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
    omega
  obtain ⟨x,hx⟩ := high
  let R := G.neighborFinset x
  let branch (a) := (G.neighborFinset a).erase x
  have dis : (R : Set (Fin n)).PairwiseDisjoint branch := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro y h k
    obtain ⟨yx,ay⟩ := mem_erase.mp h
    apply yx
    apply card_le_one.mp (common a b ne)
    · exact mem_inter.mpr ⟨ay,(mem_erase.mp k).2⟩
    · simp [R] at ha hb
      simp [ha.symm,hb.symm]
  have sub : R.biUnion branch ⊆ univ.erase x := by
    intro y hy
    obtain ⟨a,_,h⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩
  have two (a) (ha : a ∈ R) : 2 ≤ (branch a).card := by
    have adj := (G.mem_neighborFinset _ _).mp ha
    unfold branch
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr adj.symm),card_neighborFinset_eq_degree]
    have := mind.trans (G.minDegree_le_degree a)
    omega
  have hr : R.card = 4 := by
    have h := (sum_le_sum two).trans ((card_biUnion dis).symm.le.trans (card_le_card sub))
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    have eq : R.card = G.degree x := G.card_neighborFinset_eq_degree x
    omega
  let B := univ \ insert x R
  have size : B.card = 4 := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp [R]),hr]
    omega
  let N (a) := G.neighborFinset a ∩ B
  have deg (a) (ha : a ∈ B) : 2 ≤ (N a).card := by
    simp only [B,mem_sdiff,mem_insert,not_or] at ha
    have h := common a x ha.2.1
    have na : ¬ G.Adj a x := fun e => ha.2.2 ((G.mem_neighborFinset _ _).mpr e.symm)
    have cover : G.neighborFinset a ⊆ N a ∪ (G.neighborFinset a ∩ G.neighborFinset x) := by
      intro y hy
      by_cases hr' : y ∈ R
      · exact mem_union_right _ (mem_inter.mpr ⟨hy,hr'⟩)
      have ne : y ≠ x := fun e => na (e ▸ (G.mem_neighborFinset _ _).mp hy)
      exact mem_union_left _ (mem_inter.mpr ⟨hy,by simp [B,ne,hr']⟩)
    have ub := (card_le_card cover).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at ub
    have := mind.trans (G.minDegree_le_degree a)
    omega
  have clique (a) (ha : a ∈ B) (b) (hb : b ∈ B) (ne : a ≠ b) : G.Adj a b := by
    by_contra nab
    have upper : N a ∪ N b ⊆ (B.erase a).erase b := by
      intro y hy
      rcases mem_union.mp hy with h|h
      · obtain ⟨ay,yb⟩ := mem_inter.mp h
        have adj := (G.mem_neighborFinset _ _).mp ay
        exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨adj.ne.symm,yb⟩⟩
      · obtain ⟨by',yb⟩ := mem_inter.mp h
        have adj := (G.mem_neighborFinset _ _).mp by'
        exact mem_erase.mpr ⟨adj.ne.symm,mem_erase.mpr ⟨by rintro rfl; exact nab adj.symm,yb⟩⟩
    have u := card_le_card upper
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha,size] at u
    have l : (N a ∩ N b).card ≤ 1 :=
      (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans (common a b ne)
    have := card_union_add_card_inter (N a) (N b)
    have := deg a ha
    have := deg b hb
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have incl : (B.erase a).erase b ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
    intro y hy
    obtain ⟨yb,h⟩ := mem_erase.mp hy
    obtain ⟨ya,ym⟩ := mem_erase.mp h
    simp [clique a ha y ym ya.symm,clique b hb y ym yb.symm]
  have h := (card_le_card incl).trans (common a b ne)
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hb⟩),card_erase_of_mem ha,size] at h
  omega
