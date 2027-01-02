import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H1_R1_H1_R1

-- Credit: @sashaMSU
-- Source: adapted from my PRs #426113 and #426230.
-- Credit: Sevro (work_sevro) and EO (eo_work) as acknowledged in #426230.

/-!
At order 17 the root, its four neighbors and the twelve grandchildren
exhaust the graph. Every grandchild has three neighbors among the
grandchildren, all in different branches. A four-edge path through
these leaves can thus be chosen with its ends in different branches.
-/
open SimpleGraph Finset
namespace LayerCount
variable {W : Type} {G : SimpleGraph W}

private lemma around {n : ℕ} (v : Fin (n+2) → W) (inj : Function.Injective v)
    (adj : ∀ i, G.Adj (v i) (v (i+1))) : cycleGraph (n+2) ⊑ G := by
  refine ⟨⟨⟨v, ?_⟩, inj⟩⟩
  intro i j h
  rcases cycleGraph_adj.mp h with e|e
  · have eq : i = j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
    subst i
    exact (adj j).symm
  · have eq : j = i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
    subst j
    exact adj i

private lemma eight {x a b c d e f g : W} (nd : [x,a,b,c,d,e,f,g].Nodup)
    (h1 : G.Adj x a) (h2 : G.Adj a b) (h3 : G.Adj b c)
    (h4 : G.Adj c d) (h5 : G.Adj d e) (h6 : G.Adj e f)
    (h7 : G.Adj f g) (h8 : G.Adj g x) : cycleGraph 8 ⊑ G := by
  apply around (n := 6) [x,a,b,c,d,e,f,g].get (List.nodup_iff_injective_get.mp nd)
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

variable [DecidableRel G.Adj]


private lemma selectBranch [DecidableEq W] (L : Finset W) (p : W → W) (y b c : W)
    (many : 3 ≤ (L.filter (G.Adj y)).card)
    (inj : Set.InjOn p (↑(L.filter (G.Adj y)))) :
    ∃ a ∈ L, G.Adj y a ∧ p a ≠ p b ∧ p a ≠ p c := by
  have lt : ({p b, p c} : Finset W).card < ((L.filter (G.Adj y)).image p).card := by
    rw [card_image_of_injOn inj]
    exact lt_of_le_of_lt (card_insert_le _ _) (by rw [card_singleton]; omega)
  obtain ⟨u, hu, out⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
  simp only [mem_insert, mem_singleton, not_or] at out
  exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, out⟩

private lemma buildCycle [Fintype W] (x : W)
    (reg : ∀ v, G.degree v = 4)
    (sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (bound : Fintype.card W ≤ 17) : cycleGraph 8 ⊑ G := by
  classical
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
  have cover : insert x (R ∪ L) = univ := by
    have rl : Disjoint R L := Finset.disjoint_left.mpr fun b br bl => sep b bl br
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, card_insert_of_notMem (by simp [xr,xl]),card_union_of_disjoint rl,hr,hl]
    exact bound
  have deg : ∀ b ∈ L, 3 ≤ (L.filter (G.Adj b)).card := by
    intro b hb
    obtain ⟨pr,pb,bx⟩ := hp b hb
    have sub : (G.neighborFinset b).erase (p b) ⊆ L.filter (G.Adj b) := by
      intro c hc
      obtain ⟨ne,bc⟩ := mem_erase.mp hc
      have adj := (G.mem_neighborFinset _ _).mp bc
      refine mem_filter.mpr ⟨?_,adj⟩
      have h : c ∈ insert x (R ∪ L) := by rw [cover]; exact mem_univ _
      rcases mem_insert.mp h with rfl|h'
      · exact (sep b hb ((G.mem_neighborFinset _ _).mpr adj.symm)).elim
      rcases mem_union.mp h' with cr|cl
      · exact ((sq _ _ _ _ (first _ cr) adj.symm pb.symm (first _ pr).symm).elim bx.symm ne).elim
      · exact cl
    have card := card_le_card sub
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr pb.symm),
      card_neighborFinset_eq_degree,reg] at card
    exact card
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) (deg b hb))
  obtain ⟨yt, by'⟩ := mem_filter.mp hy
  obtain ⟨zt, bz⟩ := mem_filter.mp hz
  have dy := deg y yt
  have dz := deg z zt
  have inj : ∀ u ∈ L, Set.InjOn p (↑(L.filter (G.Adj u))) := by
    intro u hu a ha c hc eq
    obtain ⟨al, ua⟩ := mem_filter.mp ha
    obtain ⟨cl, uc⟩ := mem_filter.mp hc
    obtain ⟨pr, pa, _⟩ := hp a al
    have pc := (hp c cl).2.1
    rw [← eq] at pc
    exact (sq _ _ _ _ pa.symm pc uc.symm ua).resolve_right
      (fun e => sep u hu (e ▸ pr))
  obtain ⟨a, ha, ya, ab, _⟩ := selectBranch L p y b b dy (inj y yt)
  obtain ⟨c, hc, zc, cb, ca⟩ := selectBranch L p z b a dz (inj z zt)
  obtain ⟨ar, pa, ax⟩ := hp a ha
  obtain ⟨cr, pc, cx⟩ := hp c hc
  refine eight ?_ (first _ ar) pa ya.symm by'.symm bz zc pc.symm (first _ cr).symm
  have na := sep a ha
  have nb := sep b hb
  have nc := sep c hc
  have ny := sep y yt
  have nz := sep z zt
  have bx := (hp b hb).2.2
  have yx := (hp y yt).2.2
  have zx := (hp z zt).2.2
  have az : a ≠ z := by rintro rfl; exact tri _ _ _ by' ya bz.symm
  have cy : c ≠ y := by rintro rfl; exact tri _ _ _ bz zc by'.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true]
  repeat' apply And.intro
  all_goals grind only [SimpleGraph.Adj.ne]

end LayerCount

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H1_R1_H1_R1.H1 := by
  intro V G _ _ _ lower upper reg _ sq tri
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  exact ⟨3, by decide, LayerCount.buildCycle x reg sq tri upper⟩
