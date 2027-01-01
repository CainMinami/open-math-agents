import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph
open scoped Classical

private theorem hc4_no_common_pair
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y) (hvy : G.Adj v y) : False := by
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact ⟨hux, hvx⟩
    · exact ⟨huy, hvy⟩
  have h2 : 2 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
    simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
  have h1 := hc4 u v huv
  omega

private theorem eight_cycle_from_octuple
    {V : Type} (G : SimpleGraph V)
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnd : [v1, v2, v3, v4, v5, v6, v7, v0].Nodup) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  let p : G.Walk v1 v0 :=
    SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h23
        (SimpleGraph.Walk.cons h34
          (SimpleGraph.Walk.cons h45
            (SimpleGraph.Walk.cons h56
              (SimpleGraph.Walk.cons h67
                (SimpleGraph.Walk.cons h70 SimpleGraph.Walk.nil))))))
  refine ⟨v0, SimpleGraph.Walk.cons h01 p, ?_, rfl⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨by rw [SimpleGraph.Walk.isPath_def]; exact hnd, ?_⟩
  simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, not_or, and_true]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨h12', h13', h14', h15', h16', h17', h10'⟩,
    ⟨h23', h24', h25', h26', h27', h20'⟩,
    ⟨h34', h35', h36', h37', h30'⟩,
    ⟨h45', h46', h47', h40'⟩,
    ⟨h56', h57', h50'⟩,
    ⟨h67', h60'⟩,
    h70'⟩
  refine ⟨⟨fun h => h10' h.1.symm, fun h => h20' h.symm⟩,
    ⟨fun h => h20' h.1.symm, fun h => h30' h.1.symm⟩,
    ⟨fun h => h30' h.1.symm, fun h => h40' h.1.symm⟩,
    ⟨fun h => h40' h.1.symm, fun h => h50' h.1.symm⟩,
    ⟨fun h => h50' h.1.symm, fun h => h60' h.1.symm⟩,
    ⟨fun h => h60' h.1.symm, fun h => h70' h.1.symm⟩,
    ⟨fun h => h70' h.1.symm, fun h => h17' h.2⟩⟩

private theorem two_reg_eight_no_closed_sub
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (L : Finset V) (hLcard : L.card = 8)
    (hLdeg : ∀ v ∈ L, (G.neighborFinset v ∩ L).card = 2)
    (C : Finset V) (hCL : C ⊆ L) (hCcard : C.card = 5 ∨ C.card = 6 ∨ C.card = 7)
    (hclosed : ∀ v ∈ C, G.neighborFinset v ∩ L ⊆ C) : False := by
  let R := L \ C
  have hRcard : R.card = 8 - C.card := by
    change (L \ C).card = 8 - C.card
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCL, hLcard]
  have hRclosed : ∀ v ∈ R, G.neighborFinset v ∩ L ⊆ R := by
    intro v hv w hw
    have hvL : v ∈ L := (Finset.mem_sdiff.mp hv).1
    have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
    have hwL : w ∈ L := (Finset.mem_inter.mp hw).2
    have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1
    refine Finset.mem_sdiff.mpr ⟨hwL, fun hwC => hvC ?_⟩
    exact hclosed w hwC (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvw.symm, hvL⟩)
  have hR_le : ∀ v ∈ R, 2 ≤ (R \ {v}).card := by
    intro v hv
    have hvL : v ∈ L := (Finset.mem_sdiff.mp hv).1
    have hsub : G.neighborFinset v ∩ L ⊆ R \ {v} := by
      intro w hw
      refine Finset.mem_sdiff.mpr ⟨hRclosed v hv hw, ?_⟩
      simp only [Finset.mem_singleton]
      intro hEq; subst hEq
      exact G.loopless.irrefl w ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1)
    have := Finset.card_le_card hsub
    rw [hLdeg v hvL] at this
    exact this
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  rcases hRne with ⟨r0, hr0⟩
  have hr0_le := hR_le r0 hr0
  have hRsub : (R \ {r0}).card = R.card - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hr0), Finset.card_singleton]
  rcases hCcard with h5 | h6 | h7
  · have hR3 : R.card = 3 := by omega
    have hr0_2 : (R \ {r0}).card = 2 := by omega
    rcases Finset.card_eq_two.mp hr0_2 with ⟨r1, r2, hr12, hReq⟩
    have hR_eq : R = {r0, r1, r2} := by
      ext w
      by_cases hw : w = r0
      · subst hw; simp [hr0]
      · have : w ∈ R \ {r0} ↔ w ∈ R := by simp [hw]
        rw [← this, hReq]; simp [hw]
    have hnbr0 : G.neighborFinset r0 ∩ L = {r1, r2} := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        have hm : w ∈ R \ {r0} := Finset.mem_sdiff.mpr ⟨hRclosed r0 hr0 hw, by
          simp only [Finset.mem_singleton]
          intro hEq; subst hEq
          exact G.loopless.irrefl w ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1)⟩
        rwa [hReq] at hm
      · rw [Finset.card_pair hr12, hLdeg r0 (Finset.mem_sdiff.mp hr0).1]
    have hr1_mem : r1 ∈ R := by rw [hR_eq]; simp
    have h01 : G.Adj r0 r1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (by rw [hnbr0]; simp)).1
    have h02 : G.Adj r0 r2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (by rw [hnbr0]; simp)).1
    have hr1_sub : G.neighborFinset r1 ∩ L ⊆ {r0, r2} := by
      intro w hw
      have hwR := hRclosed r1 hr1_mem hw
      rw [hR_eq] at hwR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
      rcases hwR with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1) (G.loopless.irrefl _)
      · exact Or.inr rfl
    have hnbr1 : G.neighborFinset r1 ∩ L = {r0, r2} := by
      apply Finset.eq_of_subset_of_card_le hr1_sub
      rw [hLdeg r1 (Finset.mem_sdiff.mp hr1_mem).1]
      exact le_trans (Finset.card_insert_le _ _) (by simp)
    have h12 : G.Adj r1 r2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (by rw [hnbr1]; simp)).1
    exact htri r0 r1 r2 h01 h12 h02.symm
  · omega
  · omega

/- Case A: a 2-regular, triangle-free, C4-free induced subgraph on 8 vertices contains a C8. -/
private theorem caseA_two_reg_eight_has_c8
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (L : Finset V) (hLcard : L.card = 8)
    (hLdeg : ∀ v ∈ L, (G.neighborFinset v ∩ L).card = 2) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  have hother : ∀ {u w : V}, u ∈ L → w ∈ G.neighborFinset u ∩ L →
      ∃ z ∈ G.neighborFinset u ∩ L, z ≠ w := by
    intro u w hu hw
    have hcard := hLdeg u hu
    have hrem : ((G.neighborFinset u ∩ L) \ {w}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hw),
          Finset.card_singleton, hcard]
    rcases Finset.card_eq_one.mp hrem with ⟨z, hz⟩
    have hzm : z ∈ (G.neighborFinset u ∩ L) \ {w} := by rw [hz]; simp
    exact ⟨z, (Finset.mem_sdiff.mp hzm).1, by simpa using (Finset.mem_sdiff.mp hzm).2⟩
  have hpair_eq : ∀ {u x y : V}, u ∈ L → x ∈ G.neighborFinset u ∩ L →
      y ∈ G.neighborFinset u ∩ L → x ≠ y → G.neighborFinset u ∩ L = {x, y} := by
    intro u x y hu hx hy hxy
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · rw [Finset.card_pair hxy, hLdeg u hu]
  rcases hLne with ⟨x0, hx0⟩
  have hx0_ne : (G.neighborFinset x0 ∩ L).Nonempty := Finset.card_pos.mp (by rw [hLdeg x0 hx0]; omega)
  rcases hx0_ne with ⟨x1, hx1_m⟩
  have h01 : G.Adj x0 x1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx1_m).1
  have hx1 : x1 ∈ L := (Finset.mem_inter.mp hx1_m).2
  have h10_m : x0 ∈ G.neighborFinset x1 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h01.symm, hx0⟩
  rcases hother hx1 h10_m with ⟨x2, hx2_m, hx20⟩
  have h12 : G.Adj x1 x2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx2_m).1
  have hx2 : x2 ∈ L := (Finset.mem_inter.mp hx2_m).2
  have h21_m : x1 ∈ G.neighborFinset x2 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h12.symm, hx1⟩
  rcases hother hx2 h21_m with ⟨x3, hx3_m, hx31⟩
  have h23 : G.Adj x2 x3 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx3_m).1
  have hx3 : x3 ∈ L := (Finset.mem_inter.mp hx3_m).2
  have hx30 : x3 ≠ x0 := fun h => htri x0 x1 x2 h01 h12 (h ▸ h23)
  have h32_m : x2 ∈ G.neighborFinset x3 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h23.symm, hx2⟩
  rcases hother hx3 h32_m with ⟨x4, hx4_m, hx42⟩
  have h34 : G.Adj x3 x4 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx4_m).1
  have hx4 : x4 ∈ L := (Finset.mem_inter.mp hx4_m).2
  have hx41 : x4 ≠ x1 := fun h => htri x1 x2 x3 h12 h23 (h ▸ h34)
  have hx40 : x4 ≠ x0 := fun h => hc4_no_common_pair G hc4 hx20.symm hx31.symm h01 h12.symm (h ▸ h34.symm) h23
  have h43_m : x3 ∈ G.neighborFinset x4 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h34.symm, hx3⟩
  rcases hother hx4 h43_m with ⟨x5, hx5_m, hx53⟩
  have h45 : G.Adj x4 x5 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx5_m).1
  have hx5 : x5 ∈ L := (Finset.mem_inter.mp hx5_m).2
  have hx52 : x5 ≠ x2 := fun h => htri x2 x3 x4 h23 h34 (h ▸ h45)
  have hx51 : x5 ≠ x1 := fun h => hc4_no_common_pair G hc4 hx31.symm hx42.symm h12 h23.symm (h ▸ h45.symm) h34
  have hN1 : G.neighborFinset x1 ∩ L = {x0, x2} := hpair_eq hx1 h10_m hx2_m hx20.symm
  have hN2 : G.neighborFinset x2 ∩ L = {x1, x3} := hpair_eq hx2 h21_m hx3_m hx31.symm
  have hN3 : G.neighborFinset x3 ∩ L = {x2, x4} := hpair_eq hx3 h32_m hx4_m hx42.symm
  have hN4 : G.neighborFinset x4 ∩ L = {x3, x5} := hpair_eq hx4 h43_m hx5_m hx53.symm
  have hx50 : x5 ≠ x0 := by
    intro h; subst h
    have hN0 : G.neighborFinset x5 ∩ L = {x1, x4} :=
      hpair_eq hx0 hx1_m (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h45.symm, hx4⟩) hx41.symm
    refine two_reg_eight_no_closed_sub G htri L hLcard hLdeg {x5, x1, x2, x3, x4} ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    · have hc : ({x5, x1, x2, x3, x4} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h34.ne]
        · simp [h23.ne, hx42.symm]
        · simp [h12.ne, hx31.symm, hx41.symm]
        · simp [h01.ne, hx20.symm, hx30.symm, hx40.symm]
      simp [hc]
    · intro v hv w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · rw [hN0] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN1] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN2] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN3] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN4] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
  have h54_m : x4 ∈ G.neighborFinset x5 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h45.symm, hx4⟩
  rcases hother hx5 h54_m with ⟨x6, hx6_m, hx64⟩
  have h56 : G.Adj x5 x6 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx6_m).1
  have hx6 : x6 ∈ L := (Finset.mem_inter.mp hx6_m).2
  have hN5 : G.neighborFinset x5 ∩ L = {x4, x6} := hpair_eq hx5 h54_m hx6_m hx64.symm
  have hx63 : x6 ≠ x3 := fun h => htri x3 x4 x5 h34 h45 (h ▸ h56)
  have hx62 : x6 ≠ x2 := fun h => hc4_no_common_pair G hc4 hx42.symm hx53.symm h23 h34.symm (h ▸ h56.symm) h45
  have hx61 : x6 ≠ x1 := by
    intro h; subst h
    have : x5 ∈ G.neighborFinset x6 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h56.symm, hx5⟩
    rw [hN1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h; exact hx50 h; exact hx52 h
  have hx60 : x6 ≠ x0 := by
    intro h; subst h
    have hN0 : G.neighborFinset x6 ∩ L = {x1, x5} :=
      hpair_eq hx0 hx1_m (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h56.symm, hx5⟩) hx51.symm
    refine two_reg_eight_no_closed_sub G htri L hLcard hLdeg {x6, x1, x2, x3, x4, x5} ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · have hc : ({x6, x1, x2, x3, x4, x5} : Finset V).card = 6 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h45.ne]
        · simp [h34.ne, hx53.symm]
        · simp [h23.ne, hx42.symm, hx52.symm]
        · simp [h12.ne, hx31.symm, hx41.symm, hx51.symm]
        · simp [h01.ne, hx20.symm, hx30.symm, hx40.symm, hx50.symm]
      simp [hc]
    · intro v hv w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hN0] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN1] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN2] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN3] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN4] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN5] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
  have h65_m : x5 ∈ G.neighborFinset x6 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h56.symm, hx5⟩
  rcases hother hx6 h65_m with ⟨x7, hx7_m, hx75⟩
  have h67 : G.Adj x6 x7 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx7_m).1
  have hx7 : x7 ∈ L := (Finset.mem_inter.mp hx7_m).2
  have hN6 : G.neighborFinset x6 ∩ L = {x5, x7} := hpair_eq hx6 h65_m hx7_m hx75.symm
  have hx74 : x7 ≠ x4 := fun h => htri x4 x5 x6 h45 h56 (h ▸ h67)
  have hx73 : x7 ≠ x3 := fun h => hc4_no_common_pair G hc4 hx53.symm hx64.symm h34 h45.symm (h ▸ h67.symm) h56
  have hx72 : x7 ≠ x2 := by
    intro h; subst h
    have : x6 ∈ G.neighborFinset x7 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h67.symm, hx6⟩
    rw [hN2] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h; exact hx61 h; exact hx63 h
  have hx71 : x7 ≠ x1 := by
    intro h; subst h
    have : x6 ∈ G.neighborFinset x7 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h67.symm, hx6⟩
    rw [hN1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h; exact hx60 h; exact hx62 h
  have hx70 : x7 ≠ x0 := by
    intro h; subst h
    have hN0 : G.neighborFinset x7 ∩ L = {x1, x6} :=
      hpair_eq hx0 hx1_m (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h67.symm, hx6⟩) hx61.symm
    refine two_reg_eight_no_closed_sub G htri L hLcard hLdeg {x7, x1, x2, x3, x4, x5, x6} ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · have hc : ({x7, x1, x2, x3, x4, x5, x6} : Finset V).card = 7 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h56.ne]
        · simp [h45.ne, hx64.symm]
        · simp [h34.ne, hx53.symm, hx63.symm]
        · simp [h23.ne, hx42.symm, hx52.symm, hx62.symm]
        · simp [h12.ne, hx31.symm, hx41.symm, hx51.symm, hx61.symm]
        · simp [h01.ne, hx20.symm, hx30.symm, hx40.symm, hx50.symm, hx60.symm]
      simp [hc]
    · intro v hv w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hN0] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN1] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN2] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN3] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN4] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN5] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
      · rw [hN6] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> simp
  have hLeq : L = {x0, x1, x2, x3, x4, x5, x6, x7} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hLcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h67.ne]
      · simp [h56.ne, hx75.symm]
      · simp [h45.ne, hx64.symm, hx74.symm]
      · simp [h34.ne, hx53.symm, hx63.symm, hx73.symm]
      · simp [h23.ne, hx42.symm, hx52.symm, hx62.symm, hx72.symm]
      · simp [h12.ne, hx31.symm, hx41.symm, hx51.symm, hx61.symm, hx71.symm]
      · simp [h01.ne, hx20.symm, hx30.symm, hx40.symm, hx50.symm, hx60.symm, hx70.symm]
  have h76_m : x6 ∈ G.neighborFinset x7 ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h67.symm, hx6⟩
  rcases hother hx7 h76_m with ⟨y, hy_m, hy6⟩
  have h7y : G.Adj x7 y := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hy_m).1
  have hyL : y ∈ L := (Finset.mem_inter.mp hy_m).2
  rw [hLeq] at hyL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyL
  have h70 : G.Adj x7 x0 := by
    rcases hyL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h7y
    · exfalso
      have : x7 ∈ G.neighborFinset y ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h7y.symm, hx7⟩
      rw [hN1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h; exact hx70 h; exact hx72 h
    · exfalso
      have : x7 ∈ G.neighborFinset y ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h7y.symm, hx7⟩
      rw [hN2] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h; exact hx71 h; exact hx73 h
    · exfalso
      have : x7 ∈ G.neighborFinset y ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h7y.symm, hx7⟩
      rw [hN3] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h; exact hx72 h; exact hx74 h
    · exfalso
      have : x7 ∈ G.neighborFinset y ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h7y.symm, hx7⟩
      rw [hN4] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h; exact hx73 h; exact hx75 h
    · exfalso
      have : x7 ∈ G.neighborFinset y ∩ L := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h7y.symm, hx7⟩
      rw [hN5] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h; exact hx74 h; exact h67.ne h.symm
    · exact absurd rfl hy6
    · exact absurd h7y (G.loopless.irrefl _)
  refine eight_cycle_from_octuple G h01 h12 h23 h34 h45 h56 h67 h70 ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨h12.ne, hx31.symm, hx41.symm, hx51.symm, hx61.symm, hx71.symm, h01.ne'⟩,
    ⟨h23.ne, hx42.symm, hx52.symm, hx62.symm, hx72.symm, hx20⟩,
    ⟨h34.ne, hx53.symm, hx63.symm, hx73.symm, hx30⟩,
    ⟨h45.ne, hx64.symm, hx74.symm, hx40⟩,
    ⟨h56.ne, hx75.symm, hx50⟩,
    ⟨h67.ne, hx60⟩,
    hx70⟩

/- Case B: given a0 ∈ E0 of degree 4 in a 13-vertex Moore decomposition (Fin 13 ≃ V),
   a1's third neighbor is b2 or b3, giving an explicit 8-cycle v0-u1-a1-bi-ui-ai-a0-u0-v0.
   Vertex indices: 0=v0, 1..4=u0..u3, 5=a0, 6=b0, 7=a1, 8=b1, 9=a2, 10=b2, 11=a3, 12=b3. -/
private theorem caseB_deg4_in_L2_has_c8
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hminDeg : 3 ≤ G.minDegree)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (f : Fin 13 ≃ V)
    (hv0 : ∀ i : Fin 4, G.Adj (f 0) (f ⟨i.val + 1, by omega⟩))
    (hNv0 : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4})
    (hNu0 : G.neighborFinset (f 1) = {f 0, f 5, f 6})
    (hNu1 : G.neighborFinset (f 2) = {f 0, f 7, f 8})
    (hNu2 : G.neighborFinset (f 3) = {f 0, f 9, f 10})
    (hNu3 : G.neighborFinset (f 4) = {f 0, f 11, f 12})
    (ha0a1 : G.Adj (f 5) (f 7)) (ha0a2 : G.Adj (f 5) (f 9)) (ha0a3 : G.Adj (f 5) (f 11)) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  have hu0a0 : G.Adj (f 1) (f 5) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNu0]; simp)
  have hu0b0 : G.Adj (f 1) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNu0]; simp)
  have hu1a1 : G.Adj (f 2) (f 7) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNu1]; simp)
  have hu1b1 : G.Adj (f 2) (f 8) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNu1]; simp)
  have hu2a2 : G.Adj (f 3) (f 9) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNu2]; simp)
  have hu2b2 : G.Adj (f 3) (f 10) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNu2]; simp)
  have hu3a3 : G.Adj (f 4) (f 11) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNu3]; simp)
  have hu3b3 : G.Adj (f 4) (f 12) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNu3]; simp)
  have ha1_sub : G.neighborFinset (f 7) ⊆ {f 2, f 5, f 10, f 12} := by
    intro w hw
    have hadj : G.Adj (f 7) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    obtain ⟨i, rfl⟩ := f.surjective w
    fin_cases i
    · exfalso
      have hm : f 7 ∈ G.neighborFinset (f 0) := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      rw [hNv0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h <;> exact absurd (f.injective h) (by decide)
    · exfalso
      have hm : f 7 ∈ G.neighborFinset (f 1) := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      rw [hNu0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> exact absurd (f.injective h) (by decide)
    · simp
    · exfalso
      have hm : f 7 ∈ G.neighborFinset (f 3) := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      rw [hNu2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> exact absurd (f.injective h) (by decide)
    · exfalso
      have hm : f 7 ∈ G.neighborFinset (f 4) := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      rw [hNu3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> exact absurd (f.injective h) (by decide)
    · simp
    · exact absurd (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide))
        hu0a0 ha0a1.symm hu0b0 hadj) False.elim
    · exact absurd hadj (G.loopless.irrefl _)
    · exact absurd hadj (fun h => htri (f 2) (f 7) (f 8) hu1a1 h hu1b1.symm)
    · exact absurd hadj (fun h => htri (f 5) (f 7) (f 9) ha0a1 h ha0a2.symm)
    · simp
    · exact absurd hadj (fun h => htri (f 5) (f 7) (f 11) ha0a1 h ha0a3.symm)
    · simp
  have ha1_hit : G.Adj (f 7) (f 10) ∨ G.Adj (f 7) (f 12) := by
    by_contra h
    push Not at h
    have hsub : G.neighborFinset (f 7) ⊆ {f 2, f 5} := by
      intro w hw
      have hm := ha1_sub hw
      have hadj : G.Adj (f 7) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hadj h.1
      · exact absurd hadj h.2
    have h3 : 3 ≤ (G.neighborFinset (f 7)).card := by
      rw [G.card_neighborFinset_eq_degree]
      exact le_trans hminDeg (G.minDegree_le_degree (f 7))
    have hle2 : (G.neighborFinset (f 7)).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
    omega
  rcases ha1_hit with hb2 | hb3
  · -- Subcase B1: v0 - u1 - a1 - b2 - u2 - a2 - a0 - u0 - v0
    refine eight_cycle_from_octuple G (hv0 1) hu1a1 hb2 hu2b2.symm hu2a2 ha0a2.symm hu0a0.symm (hv0 0).symm ?_
    exact List.Nodup.map f.injective (by decide : ([2, 7, 10, 3, 9, 5, 1, 0] : List (Fin 13)).Nodup)
  · -- Subcase B2: v0 - u1 - a1 - b3 - u3 - a3 - a0 - u0 - v0
    refine eight_cycle_from_octuple G (hv0 1) hu1a1 hb3 hu3b3.symm hu3a3 ha0a3.symm hu0a0.symm (hv0 0).symm ?_
    exact List.Nodup.map f.injective (by decide : ([2, 7, 12, 4, 11, 5, 1, 0] : List (Fin 13)).Nodup)

/- Helper: build the Fin 13 ≃ V equivalence from the 13-vertex Moore decomposition
   centered at v0, with a0 = f 5 ∈ E0 having degree 4 and neighbors a1, a2, a3 in E1, E2, E3. -/
private theorem card_ne_thirteen_of_girth5_noncubic
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hcard : Fintype.card V = 13)
    (hminDeg : 3 ≤ G.minDegree)
    (hmoore : ∀ v, 1 + 3 * G.degree v ≤ Fintype.card V)
    (hhi : ∃ v, 3 < G.degree v)
    (hind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (hc8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    False := by
  rcases hhi with ⟨v0, hv0_gt⟩
  have hv0_deg : G.degree v0 = 4 := by have := hmoore v0; omega
  have hNv0_card : (G.neighborFinset v0).card = 4 := by rw [G.card_neighborFinset_eq_degree, hv0_deg]
  -- Enumerate N(v0) as u : Fin 4 ↪ V
  have hNv0_equiv : Nonempty (Fin 4 ≃ G.neighborFinset v0) :=
    ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hNv0_card])).symm⟩
  rcases hNv0_equiv with ⟨eU⟩
  let u : Fin 4 → V := fun i => (eU i).val
  have hu_inj : Function.Injective u := fun i j h => eU.injective (Subtype.ext h)
  have hu_adj : ∀ i : Fin 4, G.Adj v0 (u i) := fun i => (SimpleGraph.mem_neighborFinset _ _ _).mp (eU i).property
  have hu_deg : ∀ i : Fin 4, G.degree (u i) = 3 := fun i => by
    rcases hind (hu_adj i) with h | h <;> omega
  have hu_nadj : ∀ i j : Fin 4, ¬ G.Adj (u i) (u j) := fun i j h => htri v0 (u i) (u j) (hu_adj i) h (hu_adj j).symm
  let S0 : Finset V := insert v0 (G.neighborFinset v0)
  have hv0_not_N : v0 ∉ G.neighborFinset v0 := fun h =>
    G.loopless.irrefl v0 ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
  have hS0_card : S0.card = 5 := by
    rw [Finset.card_insert_of_notMem hv0_not_N, hNv0_card]
  have hNv0_eq : G.neighborFinset v0 = {u 0, u 1, u 2, u 3} := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := eU.surjective ⟨w, hw⟩
      have hwi : u i = w := congrArg Subtype.val hi
      subst hwi
      fin_cases i <;> simp [u]
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact (eU _).property
  let E : Fin 4 → Finset V := fun i => G.neighborFinset (u i) \ S0
  have hE_card : ∀ i : Fin 4, (E i).card = 2 := by
    intro i
    have hinter : S0 ∩ G.neighborFinset (u i) = {v0} := by
      ext w
      simp only [Finset.mem_inter, S0, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨rfl | hwN, hwu⟩
        · rfl
        · obtain ⟨j, hj⟩ := eU.surjective ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwN⟩
          have hwj : u j = w := congrArg Subtype.val hj
          rw [← hwj] at hwu
          exact absurd hwu.symm (hu_nadj j i)
      · rintro rfl
        exact ⟨Or.inl rfl, (hu_adj i).symm⟩
    change (G.neighborFinset (u i) \ S0).card = 2
    rw [Finset.card_sdiff, hinter, Finset.card_singleton, G.card_neighborFinset_eq_degree, hu_deg i]
  have hE_disj : ∀ {i j : Fin 4}, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [E, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw1 hw2
    have hv0w : v0 ≠ w := fun h => hw1.2 (by simp [S0, h])
    exact hc4_no_common_pair G hc4 (hu_inj.ne hij) hv0w (hu_adj i).symm (hu_adj j).symm hw1.1 hw2.1
  let L2 : Finset V := E 0 ∪ E 1 ∪ E 2 ∪ E 3
  have hL2_card : L2.card = 8 := by
    have hd1 : Disjoint (E 0) (E 1) := hE_disj (by decide)
    have hd2 : Disjoint (E 0 ∪ E 1) (E 2) :=
      Finset.disjoint_union_left.mpr ⟨hE_disj (by decide), hE_disj (by decide)⟩
    have hd3 : Disjoint (E 0 ∪ E 1 ∪ E 2) (E 3) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hE_disj (by decide), hE_disj (by decide)⟩, hE_disj (by decide)⟩
    change (E 0 ∪ E 1 ∪ E 2 ∪ E 3).card = 8
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1, hE_card 0, hE_card 1, hE_card 2, hE_card 3]
  have hS0_L2_disj : Disjoint S0 L2 := by
    refine Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩,
         Finset.disjoint_sdiff⟩,
       Finset.disjoint_sdiff⟩
  have hV_eq : S0 ∪ L2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hS0_L2_disj, hS0_card, hL2_card, hcard]
  have hNu_eq : ∀ i : Fin 4, G.neighborFinset (u i) = insert v0 (E i) := by
    intro i
    ext w
    simp only [E, Finset.mem_insert, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    constructor
    · intro hw
      by_cases hwv : w = v0
      · exact Or.inl hwv
      · refine Or.inr ⟨hw, fun hwS => ?_⟩
        simp only [S0, Finset.mem_insert] at hwS
        rcases hwS with rfl | hwN
        · exact hwv rfl
        · obtain ⟨j, hj⟩ := eU.surjective ⟨w, hwN⟩
          have hwj : u j = w := congrArg Subtype.val hj
          rw [← hwj] at hw
          exact hu_nadj i j hw
    · rintro (rfl | ⟨hw, _⟩)
      · exact (hu_adj i).symm
      · exact hw
  have hL2_in_S0 : ∀ i : Fin 4, ∀ w ∈ E i, G.neighborFinset w ∩ S0 = {u i} := by
    intro i w hw
    have hw_notS : w ∉ S0 := (Finset.mem_sdiff.mp hw).2
    have hwu : G.Adj (u i) w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hw).1
    ext x
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hwx, hxS⟩
      simp only [S0, Finset.mem_insert] at hxS
      rcases hxS with rfl | hxN
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mpr hwx.symm)
          (fun h => hw_notS (Finset.mem_insert_of_mem h))
      · obtain ⟨j, hj⟩ := eU.surjective ⟨x, hxN⟩
        have hxj : u j = x := congrArg Subtype.val hj
        rw [← hxj] at hwx ⊢
        by_contra hji
        have hwEj : w ∈ E j := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwx.symm, hw_notS⟩
        exact Finset.disjoint_left.mp (hE_disj (fun h => hji (congrArg u h.symm))) hw hwEj
    · rintro rfl
      exact ⟨hwu.symm, Finset.mem_insert_of_mem (eU i).property⟩
  -- Now split into Case A (all w ∈ L2 have degree 3) vs Case B (some w ∈ L2 has degree 4)!
  by_cases hAll3 : ∀ w ∈ L2, G.degree w = 3
  · -- Case A: every w ∈ L2 has 2 neighbors in L2 → 2-regular girth ≥ 5 on 8 vertices → C8!
    have hL2_deg : ∀ w ∈ L2, (G.neighborFinset w ∩ L2).card = 2 := by
      intro w hw
      have hwE : ∃ i : Fin 4, w ∈ E i := by
        simp only [L2, Finset.mem_union] at hw
        rcases hw with ((h | h) | h) | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
      rcases hwE with ⟨i, hwi⟩
      have hpart : G.neighborFinset w = (G.neighborFinset w ∩ S0) ∪ (G.neighborFinset w ∩ L2) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          have hxU : x ∈ S0 ∪ L2 := by rw [hV_eq]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hxU with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hdisj_int : Disjoint (G.neighborFinset w ∩ S0) (G.neighborFinset w ∩ L2) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hS0_L2_disj)
      have hsum : (G.neighborFinset w).card = (G.neighborFinset w ∩ S0).card + (G.neighborFinset w ∩ L2).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_union_of_disjoint hdisj_int
      rw [G.card_neighborFinset_eq_degree, hAll3 w hw, hL2_in_S0 i w hwi, Finset.card_singleton] at hsum
      omega
    exact hc8 (caseA_two_reg_eight_has_c8 G hc4 htri L2 hL2_card hL2_deg)
  · -- Case B: some a0 ∈ L2 has degree 4!
    push Not at hAll3
    rcases hAll3 with ⟨a0, ha0_L2, ha0_ne3⟩
    have ha0_deg : G.degree a0 = 4 := by
      have h3 : 3 ≤ G.degree a0 := le_trans hminDeg (G.minDegree_le_degree a0)
      have h4 := hmoore a0
      omega
    -- Find which pair E i0 contains a0, and reindex Fin 4 so i0 becomes 0!
    have ha0_pair : ∃ i0 : Fin 4, a0 ∈ E i0 := by
      simp only [L2, Finset.mem_union] at ha0_L2
      rcases ha0_L2 with ((h | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    rcases ha0_pair with ⟨i0, ha0_Ei0⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i0
    let u' : Fin 4 → V := fun k => u (σ k)
    let E' : Fin 4 → Finset V := fun k => E (σ k)
    have ha0_E0 : a0 ∈ E' 0 := by simp [E', σ, ha0_Ei0]
    have hE'_card : ∀ k, (E' k).card = 2 := fun k => hE_card (σ k)
    have hE'_disj : ∀ {j k : Fin 4}, j ≠ k → Disjoint (E' j) (E' k) :=
      fun hjk => hE_disj (σ.injective.ne hjk)
    -- Every neighbor of a0 in L2 lies in E' 1, E' 2, or E' 3, with ≤ 1 in each!
    have ha0_in_E0 : Disjoint (G.neighborFinset a0) (E' 0) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 : G.Adj a0 w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw1
      have h2 : G.Adj (u' 0) a0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp ha0_E0).1
      have h3 : G.Adj (u' 0) w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hw2).1
      exact htri (u' 0) a0 w h2 h1 h3.symm
    have ha0_le1 : ∀ k : Fin 4, k ≠ 0 → (G.neighborFinset a0 ∩ E' k).card ≤ 1 := by
      intro k hk
      by_contra hgt
      have hge2 : 2 ≤ (G.neighborFinset a0 ∩ E' k).card := by omega
      rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset a0 ∩ E' k).card) with ⟨x, hx, y, hy, hxy⟩
      have hx1 : G.Adj a0 x := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx).1
      have hy1 : G.Adj a0 y := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hy).1
      have hx2 : G.Adj (u' k) x := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).1
      have hy2 : G.Adj (u' k) y := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1
      have ha0_uk : a0 ≠ u' k := fun h => (Finset.mem_sdiff.mp ha0_E0).2 (h ▸ Finset.mem_insert_of_mem (eU (σ k)).property)
      exact hc4_no_common_pair G hc4 ha0_uk hxy hx1 hx2 hy1 hy2
    -- Count: (G.neighborFinset a0 ∩ L2).card = 3, and it's partitioned into E' 1, E' 2, E' 3!
    have hL2_eq' : L2 = E' 0 ∪ E' 1 ∪ E' 2 ∪ E' 3 := by
      ext w
      simp only [L2, E', Finset.mem_union]
      constructor
      · intro hw
        have : ∃ j : Fin 4, w ∈ E j := by
          rcases hw with ((h | h) | h) | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
        rcases this with ⟨j, hj⟩
        have hmem : w ∈ E (σ (σ.symm j)) := by simpa using hj
        generalize hm : σ.symm j = m at hmem
        fin_cases m
        · exact Or.inl (Or.inl (Or.inl hmem))
        · exact Or.inl (Or.inl (Or.inr hmem))
        · exact Or.inl (Or.inr hmem)
        · exact Or.inr hmem
      · intro hw
        have : ∃ k : Fin 4, w ∈ E (σ k) := by
          rcases hw with ((h | h) | h) | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
        rcases this with ⟨k, hk⟩
        generalize hm : σ k = m at hk
        fin_cases m
        · exact Or.inl (Or.inl (Or.inl hk))
        · exact Or.inl (Or.inl (Or.inr hk))
        · exact Or.inl (Or.inr hk)
        · exact Or.inr hk
    have ha0_L2_card : (G.neighborFinset a0 ∩ L2).card = 3 := by
      have hpart : G.neighborFinset a0 = (G.neighborFinset a0 ∩ S0) ∪ (G.neighborFinset a0 ∩ L2) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          have hxU : x ∈ S0 ∪ L2 := by rw [hV_eq]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hxU with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hdisj_int : Disjoint (G.neighborFinset a0 ∩ S0) (G.neighborFinset a0 ∩ L2) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hS0_L2_disj)
      have hsum : (G.neighborFinset a0).card = (G.neighborFinset a0 ∩ S0).card + (G.neighborFinset a0 ∩ L2).card := by
        conv_lhs => rw [hpart]; exact Finset.card_union_of_disjoint hdisj_int
      rw [G.card_neighborFinset_eq_degree, ha0_deg, hL2_in_S0 i0 a0 ha0_Ei0, Finset.card_singleton] at hsum
      omega
    have ha0_part3 : G.neighborFinset a0 ∩ L2 =
        (G.neighborFinset a0 ∩ E' 1) ∪ (G.neighborFinset a0 ∩ E' 2) ∪ (G.neighborFinset a0 ∩ E' 3) := by
      ext w
      simp only [hL2_eq', Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hw1, ((h0 | h1) | h2) | h3⟩
        · exact absurd h0 (Finset.disjoint_left.mp ha0_in_E0 hw1)
        · exact Or.inl (Or.inl ⟨hw1, h1⟩)
        · exact Or.inl (Or.inr ⟨hw1, h2⟩)
        · exact Or.inr ⟨hw1, h3⟩
      · rintro ((⟨hw1, h1⟩ | ⟨hw1, h2⟩) | ⟨hw1, h3⟩)
        · exact ⟨hw1, Or.inl (Or.inl (Or.inr h1))⟩
        · exact ⟨hw1, Or.inl (Or.inr h2)⟩
        · exact ⟨hw1, Or.inr h3⟩
    have hd12 : Disjoint (G.neighborFinset a0 ∩ E' 1) (G.neighborFinset a0 ∩ E' 2) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (hE'_disj (by decide)))
    have hd123 : Disjoint ((G.neighborFinset a0 ∩ E' 1) ∪ (G.neighborFinset a0 ∩ E' 2)) (G.neighborFinset a0 ∩ E' 3) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left Finset.inter_subset_right
           (Finset.disjoint_of_subset_right Finset.inter_subset_right (hE'_disj (by decide))),
         Finset.disjoint_of_subset_left Finset.inter_subset_right
           (Finset.disjoint_of_subset_right Finset.inter_subset_right (hE'_disj (by decide)))⟩
    have hsum3 : (G.neighborFinset a0 ∩ E' 1).card + (G.neighborFinset a0 ∩ E' 2).card +
        (G.neighborFinset a0 ∩ E' 3).card = 3 := by
      rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, ← ha0_part3, ha0_L2_card]
    have hc1 := ha0_le1 1 (by decide)
    have hc2 := ha0_le1 2 (by decide)
    have hc3 := ha0_le1 3 (by decide)
    rcases Finset.card_eq_one.mp (by omega : (G.neighborFinset a0 ∩ E' 1).card = 1) with ⟨a1, ha1_eq⟩
    rcases Finset.card_eq_one.mp (by omega : (G.neighborFinset a0 ∩ E' 2).card = 1) with ⟨a2, ha2_eq⟩
    rcases Finset.card_eq_one.mp (by omega : (G.neighborFinset a0 ∩ E' 3).card = 1) with ⟨a3, ha3_eq⟩
    have ha1_m : a1 ∈ G.neighborFinset a0 ∩ E' 1 := by rw [ha1_eq]; simp
    have ha2_m : a2 ∈ G.neighborFinset a0 ∩ E' 2 := by rw [ha2_eq]; simp
    have ha3_m : a3 ∈ G.neighborFinset a0 ∩ E' 3 := by rw [ha3_eq]; simp
    have ha0a1 : G.Adj a0 a1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha1_m).1
    have ha0a2 : G.Adj a0 a2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha2_m).1
    have ha0a3 : G.Adj a0 a3 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha3_m).1
    have ha1_E : a1 ∈ E' 1 := (Finset.mem_inter.mp ha1_m).2
    have ha2_E : a2 ∈ E' 2 := (Finset.mem_inter.mp ha2_m).2
    have ha3_E : a3 ∈ E' 3 := (Finset.mem_inter.mp ha3_m).2
    -- Extract partner b0, b1, b2, b3 of each a_k in E' k
    have hpartner : ∀ (k : Fin 4) (a : V), a ∈ E' k → ∃ b, E' k = {a, b} ∧ a ≠ b := by
      intro k a ha
      have h1 : (E' k \ {a}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr ha),
            Finset.card_singleton, hE'_card k]
      rcases Finset.card_eq_one.mp h1 with ⟨b, hb⟩
      have hbm : b ∈ E' k \ {a} := by rw [hb]; simp
      have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hbm).2 (by simp [h])
      refine ⟨b, ?_, hab⟩
      ext w
      by_cases hwa : w = a
      · subst hwa; simp [ha]
      · have : w ∈ E' k \ {a} ↔ w ∈ E' k := by simp [hwa]
        rw [← this, hb]; simp [hwa]
    rcases hpartner 0 a0 ha0_E0 with ⟨b0, hE0_eq, hab0⟩
    rcases hpartner 1 a1 ha1_E with ⟨b1, hE1_eq, hab1⟩
    rcases hpartner 2 a2 ha2_E with ⟨b2, hE2_eq, hab2⟩
    rcases hpartner 3 a3 ha3_E with ⟨b3, hE3_eq, hab3⟩
    -- Build f : Fin 13 ≃ V!
    let g : Fin 13 → V
      | ⟨0, _⟩ => v0
      | ⟨1, _⟩ => u' 0
      | ⟨2, _⟩ => u' 1
      | ⟨3, _⟩ => u' 2
      | ⟨4, _⟩ => u' 3
      | ⟨5, _⟩ => a0
      | ⟨6, _⟩ => b0
      | ⟨7, _⟩ => a1
      | ⟨8, _⟩ => b1
      | ⟨9, _⟩ => a2
      | ⟨10, _⟩ => b2
      | ⟨11, _⟩ => a3
      | ⟨12, _⟩ => b3
    have hg_surj : Function.Surjective g := by
      intro w
      have hw : w ∈ S0 ∪ L2 := by rw [hV_eq]; exact Finset.mem_univ w
      rcases Finset.mem_union.mp hw with hwS | hwL
      · simp only [S0, Finset.mem_insert] at hwS
        rcases hwS with rfl | hwN
        · exact ⟨0, rfl⟩
        · obtain ⟨j, hj⟩ := eU.surjective ⟨w, hwN⟩
          have hwj : u (σ (σ.symm j)) = w := by simpa using congrArg Subtype.val hj
          have : ∃ k : Fin 4, u' k = w := ⟨σ.symm j, hwj⟩
          rcases this with ⟨k, rfl⟩
          fin_cases k
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
      · rw [hL2_eq', hE0_eq, hE1_eq, hE2_eq, hE3_eq] at hwL
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hwL
        rcases hwL with (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | (rfl | rfl)
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
        · exact ⟨7, rfl⟩
        · exact ⟨8, rfl⟩
        · exact ⟨9, rfl⟩
        · exact ⟨10, rfl⟩
        · exact ⟨11, rfl⟩
        · exact ⟨12, rfl⟩
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, by rw [Fintype.card_fin, hcard]⟩
    let f : Fin 13 ≃ V := Equiv.ofBijective g hg_bij
    have hNv0' : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4} := by
      change G.neighborFinset v0 = {u' 0, u' 1, u' 2, u' 3}
      ext w
      constructor
      · intro hw
        obtain ⟨j, hj⟩ := eU.surjective ⟨w, hw⟩
        have hwj : u' (σ.symm j) = w := by simpa [u'] using congrArg Subtype.val hj
        generalize hm : σ.symm j = m at hwj
        rw [← hwj]; fin_cases m <;> simp
      · intro hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact (eU _).property
    have hNu0' : G.neighborFinset (f 1) = {f 0, f 5, f 6} := by
      change G.neighborFinset (u (σ 0)) = {v0, a0, b0}; rw [hNu_eq, show E (σ 0) = E' 0 from rfl, hE0_eq]
    have hNu1' : G.neighborFinset (f 2) = {f 0, f 7, f 8} := by
      change G.neighborFinset (u (σ 1)) = {v0, a1, b1}; rw [hNu_eq, show E (σ 1) = E' 1 from rfl, hE1_eq]
    have hNu2' : G.neighborFinset (f 3) = {f 0, f 9, f 10} := by
      change G.neighborFinset (u (σ 2)) = {v0, a2, b2}; rw [hNu_eq, show E (σ 2) = E' 2 from rfl, hE2_eq]
    have hNu3' : G.neighborFinset (f 4) = {f 0, f 11, f 12} := by
      change G.neighborFinset (u (σ 3)) = {v0, a3, b3}; rw [hNu_eq, show E (σ 3) = E' 3 from rfl, hE3_eq]
    have hv0' : ∀ k : Fin 4, G.Adj (f 0) (f ⟨k.val + 1, by omega⟩) := by
      intro k; fin_cases k <;> exact hu_adj _
    exact hc8 (caseB_deg4_in_L2_has_c8 G hminDeg hc4 htri f hv0' hNv0' hNu0' hNu1' hNu2' hNu3' ha0a1 ha0a2 ha0a3)

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ _ hge13 hle13 hminDeg hmoore hhi hind _ _ _ _ hc4 hc8 htri _ _
  exact False.elim (card_ne_thirteen_of_girth5_noncubic G (by omega) hminDeg hmoore hhi hind hc4 hc8 htri)
