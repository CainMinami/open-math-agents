import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Source: the distance-layer counts from my PRs #426113 and #426230.
-- Credit: Sevro (work_sevro) and EO (eo_work) as acknowledged in #426230.

/-!
At distance two from x there are twelve vertices, with three edges each
going out of the radius-two ball. The far vertex v cannot receive any of
these edges. The remaining vertices have room for at most 32 of them.
-/

open SimpleGraph Finset OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro W G _ _ _ bound _ reg _ tri sq _ far _ _ h5
  obtain ⟨x,v,xv,nxv,d2,d3⟩ := far
  exfalso
  have pent : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a := by
    intro a b c d e ab bc cd de ea
    apply h5
    apply copy_five G a b c d e ab bc cd de ea
    all_goals grind only [SimpleGraph.Adj.ne]
  let R := G.neighborFinset x
  let branch := fun r => (G.neighborFinset r).erase x
  let L := R.biUnion branch
  have hr : R.card = 4 := by simp [R, reg]
  have first : ∀ r ∈ R, G.Adj x r := fun r h => (G.mem_neighborFinset x r).mp h
  have second : ∀ r b, b ∈ branch r ↔ b ≠ x ∧ G.Adj r b := by
    intro r b
    simp [branch]
  have dis : (R : Set W).PairwiseDisjoint branch := by
    intro r h s k ne
    refine Finset.disjoint_left.mpr fun b hb hc => ?_
    obtain ⟨nb, rb⟩ := (second r b).mp hb
    exact (sq x r b s (first r h) rb ((second s b).mp hc).2.symm
      (first s k).symm).elim nb.symm ne
  have hl : L.card = 12 := by
    unfold L
    rw [card_biUnion dis]
    calc
      _ = ∑ _r ∈ R, 3 := by
        apply sum_congr rfl
        intro r h
        have hx := (G.mem_neighborFinset r x).mpr (first r h).symm
        unfold branch
        rw [card_erase_of_mem hx, card_neighborFinset_eq_degree, reg]
      _ = _ := by simp [hr]
  have parents : ∀ b ∈ L, ∃ r ∈ R, G.Adj r b ∧ b ≠ x := by
    intro b hb
    obtain ⟨r, hr', br⟩ := mem_biUnion.mp hb
    exact ⟨r, hr', ((second r b).mp br).symm⟩
  choose! p hp using parents
  have sep : ∀ b ∈ L, b ∉ R := by
    intro b hb br
    obtain ⟨pr, pb, _⟩ := hp b hb
    exact tri _ _ _ (first _ pr) pb (first _ br).symm
  have xr : x ∉ R := fun h => (first x h).ne rfl
  have xl : x ∉ L := fun h => (hp x h).2.2 rfl
  have stable : ∀ b ∈ L, ∀ c ∈ L, ¬ G.Adj b c := by
    intro b hb c hc bc
    obtain ⟨pr, pb, _⟩ := hp b hb
    obtain ⟨qr, qc, _⟩ := hp c hc
    exact pent _ _ _ _ _ (first _ pr) pb bc qc.symm (first _ qr).symm
  have vr : v ∉ R := fun h => nxv (first _ h)
  have vl : v ∉ L := by
    intro h
    obtain ⟨pr,pv,_⟩ := hp v h
    exact d2 _ ⟨first _ pr,pv⟩
  let T := univ \ (insert v (insert x (R ∪ L)))
  have memT : ∀ y, y ∈ T ↔ y ≠ v ∧ y ≠ x ∧ y ∉ R ∧ y ∉ L := by
    intro y
    simp [T]
  have ht : T.card ≤ 8 := by
    have rl : Disjoint R L := Finset.disjoint_left.mpr fun b br bl => sep b bl br
    unfold T
    rw [card_sdiff_of_subset (subset_univ _), card_univ,
      card_insert_of_notMem (by simp [xv.symm, vr, vl]),
      card_insert_of_notMem (by simp [xr, xl]), card_union_of_disjoint rl, hr, hl]
    omega
  have deg : ∀ b ∈ L, 3 ≤ (T.filter (G.Adj b)).card := by
    intro b hb
    obtain ⟨pr, pb, bx⟩ := hp b hb
    have sub : (G.neighborFinset b).erase (p b) ⊆ T.filter (G.Adj b) := by
      intro c hc
      obtain ⟨ne, adj⟩ := mem_erase.mp hc
      have bc := (G.mem_neighborFinset _ _).mp adj
      refine mem_filter.mpr ⟨(memT c).mpr ⟨?_, ?_, ?_, fun h => stable b hb c h bc⟩, bc⟩
      · rintro rfl
        exact d3 _ _ ⟨first _ pr, pb, bc⟩
      · rintro rfl
        exact sep b hb ((G.mem_neighborFinset _ _).mpr bc.symm)
      · intro cr
        exact (sq _ _ _ _ (first _ cr) bc.symm pb.symm (first _ pr).symm).elim bx.symm ne
    have h := card_le_card sub
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr pb.symm),
      card_neighborFinset_eq_degree, reg] at h
    exact h

  have cap (y) (_ : y ∈ T) : (L.filter (fun b => G.Adj b y)).card ≤ 4 := by
    have sub : L.filter (fun b => G.Adj b y) ⊆ G.neighborFinset y :=
      fun b h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.symm
    simpa [reg] using card_le_card sub
  have h : 36 ≤ 32 := calc
    36 = ∑ _b ∈ L, 3 := by simp [hl]
    _ ≤ ∑ b ∈ L, (T.filter (G.Adj b)).card := sum_le_sum deg
    _ = ∑ y ∈ T, (L.filter (fun b => G.Adj b y)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := L) (t := T)
    _ ≤ ∑ _y ∈ T, 4 := sum_le_sum cap
    _ ≤ 32 := by simp only [sum_const, smul_eq_mul]; omega
  omega
