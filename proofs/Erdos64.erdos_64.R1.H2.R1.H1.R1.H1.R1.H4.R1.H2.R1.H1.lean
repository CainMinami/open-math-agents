import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1

/-!
# Saturation of the third distance layer

At most four vertices can lie beyond the second layer. The twelve edges
from that layer force equality everywhere. This gives a direct choice
of the outer path of the eight-cycle without labeling all vertices.
-/

-- Source: the accepted proof (Git blob 15463e2ba858bac507db18231eae325359130df7).
-- Credit: Sevro (work_sevro) and EO (eo_work) as acknowledged in that proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/426113

-- Step Erdos64.erdos_64.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H1
-- Credit: @sashaMSU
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
    (reg : ∀ v, G.degree v = 3)
    (sq : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (pent : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a) (bound : Fintype.card W ≤ 14) : cycleGraph 8 ⊑ G := by
  classical
  let R := G.neighborFinset x
  let branch := fun r => (G.neighborFinset r).erase x
  let L := R.biUnion branch
  have hr : R.card = 3 := by simp [R, reg]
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
  have hl : L.card = 6 := by
    unfold L
    rw [card_biUnion dis]
    calc
      _ = ∑ _r ∈ R, 2 := by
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
  let T := univ \ (insert x (R ∪ L))
  have memT : ∀ y, y ∈ T ↔ y ≠ x ∧ y ∉ R ∧ y ∉ L := by
    intro y
    simp [T]
  have ht : T.card ≤ 4 := by
    have rl : Disjoint R L := Finset.disjoint_left.mpr fun b br bl => sep b bl br
    unfold T
    rw [card_sdiff_of_subset (subset_univ _), card_univ,
      card_insert_of_notMem (by simp [xr, xl]), card_union_of_disjoint rl, hr, hl]
    omega
  have deg : ∀ b ∈ L, 2 ≤ (T.filter (G.Adj b)).card := by
    intro b hb
    obtain ⟨pr, pb, bx⟩ := hp b hb
    have sub : (G.neighborFinset b).erase (p b) ⊆ T.filter (G.Adj b) := by
      intro c hc
      obtain ⟨ne, adj⟩ := mem_erase.mp hc
      have bc := (G.mem_neighborFinset _ _).mp adj
      refine mem_filter.mpr ⟨(memT c).mpr ⟨?_, ?_, fun h => stable b hb c h bc⟩, bc⟩
      · rintro rfl
        exact sep b hb ((G.mem_neighborFinset _ _).mpr bc.symm)
      · intro cr
        exact (sq _ _ _ _ (first _ cr) bc.symm pb.symm (first _ pr).symm).elim bx.symm ne
    have h := card_le_card sub
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr pb.symm),
      card_neighborFinset_eq_degree, reg] at h
    exact h

  let S := fun y => L.filter (G.Adj y)
  have cap : ∀ y ∈ T, (S y).card ≤ 3 := by
    intro y _
    have sub : S y ⊆ G.neighborFinset y :=
      fun b h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
    simpa [reg] using card_le_card sub
  have full : ∀ y ∈ T, (S y).card = 3 := by
    apply (sum_eq_sum_iff_of_le cap).mp
    apply le_antisymm (sum_le_sum cap)
    calc
      _ ≤ ∑ _b ∈ L, 2 := by simp only [sum_const, smul_eq_mul, hl]; omega
      _ ≤ ∑ b ∈ L, (T.filter (G.Adj b)).card := sum_le_sum deg
      _ = ∑ y ∈ T, (S y).card := by
        refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
          (s := L) (t := T)).trans ?_
        apply sum_congr rfl
        intro y _
        congr 1
        ext b
        simp [S, bipartiteBelow, adj_comm]
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨y, hy, z, hz, yz⟩ := one_lt_card.mp (deg b hb)
  obtain ⟨yt, by'⟩ := mem_filter.mp hy
  obtain ⟨zt, bz⟩ := mem_filter.mp hz
  have yb := by'.symm
  have zb := bz.symm
  have dy := (full y yt).ge
  have dz := (full z zt).ge
  -- Two different neighbors of an endpoint lie on different branches, by square-freeness.
  have inj : ∀ u ∈ T, Set.InjOn p (↑(L.filter (G.Adj u))) := by
    intro u hu a ha c hc eq
    obtain ⟨al, ua⟩ := mem_filter.mp ha
    obtain ⟨cl, uc⟩ := mem_filter.mp hc
    obtain ⟨pr, pa, _⟩ := hp a al
    have pc := (hp c cl).2.1
    rw [← eq] at pc
    exact (sq _ _ _ _ pa.symm pc uc.symm ua).resolve_right
      (fun e => ((memT u).mp hu).2.1 (e ▸ pr))
  obtain ⟨a, ha, ya, ab, _⟩ := selectBranch L p y b b dy (inj y yt)
  obtain ⟨c, hc, zc, cb, ca⟩ := selectBranch L p z b a dz (inj z zt)
  obtain ⟨ar, pa, ax⟩ := hp a ha
  obtain ⟨cr, pc, cx⟩ := hp c hc
  refine eight ?_ (first _ ar) pa ya.symm yb zb.symm zc pc.symm (first _ cr).symm
  obtain ⟨yx, yr, yl⟩ := (memT y).mp yt
  obtain ⟨zx, zr, zl⟩ := (memT z).mp zt
  have na := sep a ha
  have nb := sep b hb
  have nc := sep c hc
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or,
    not_false_eq_true, and_true]
  repeat' apply And.intro
  all_goals grind only

end LayerCount

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro V G _ _ lower upper _ reg _ tri sq pent
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [reg, sum_const, card_univ, smul_eq_mul] at hs
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have cyc := LayerCount.buildCycle x reg sq tri pent (by omega)
  obtain ⟨v, w, hw, len⟩ := (cycleGraph_isContained_iff (by decide : 2 < 8)).mp cyc
  exact ⟨3, v, w, by decide, hw, len⟩

