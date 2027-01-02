import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1_H1_R1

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

/- Subcase 1a: ¬ Adj (f 10) (f 11), N(f 10) = {4,6,8}, N(f 11) = {4,7,9}. -/
private theorem case1a_has_c8
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (f : Fin 12 ≃ V)
    (hN0 : G.neighborFinset (f 0) = {f 1, f 2, f 3})
    (hN1 : G.neighborFinset (f 1) = {f 0, f 4, f 5})
    (hN2 : G.neighborFinset (f 2) = {f 0, f 6, f 7})
    (hN3 : G.neighborFinset (f 3) = {f 0, f 8, f 9})
    (hN10 : G.neighborFinset (f 10) = {f 4, f 6, f 8})
    (hN11 : G.neighborFinset (f 11) = {f 4, f 7, f 9}) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  have h01 : G.Adj (f 0) (f 1) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN0]; simp)
  have h03 : G.Adj (f 0) (f 3) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN0]; simp)
  have h15 : G.Adj (f 1) (f 5) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN1]; simp)
  have h26 : G.Adj (f 2) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN2]; simp)
  have h27 : G.Adj (f 2) (f 7) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN2]; simp)
  have h38 : G.Adj (f 3) (f 8) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN3]; simp)
  have h39 : G.Adj (f 3) (f 9) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN3]; simp)
  have h10_4 : G.Adj (f 10) (f 4) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h10_6 : G.Adj (f 10) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h10_8 : G.Adj (f 10) (f 8) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h11_4 : G.Adj (f 11) (f 4) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have h11_7 : G.Adj (f 11) (f 7) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have h11_9 : G.Adj (f 11) (f 9) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have hnot_in : ∀ (a b : Fin 12) (S : Finset V), G.neighborFinset (f a) = S →
      f b ∉ S → ¬ G.Adj (f b) (f a) := fun a b S hS hmem hadj =>
    hmem (hS ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm)
  -- f 5 has 2 neighbors in {6,7,8,9}, at most 1 in {6,7} and at most 1 in {8,9}
  have h5_sub : G.neighborFinset (f 5) ⊆ {f 1, f 6, f 7, f 8, f 9} := by
    intro w hw; have hadj : G.Adj (f 5) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    obtain ⟨i, rfl⟩ := f.surjective w
    fin_cases i
    · exact absurd hadj (hnot_in 0 5 _ hN0 (by simp [f.injective.eq_iff]))
    · simp
    · exact absurd hadj (hnot_in 2 5 _ hN2 (by simp [f.injective.eq_iff]))
    · exact absurd hadj (hnot_in 3 5 _ hN3 (by simp [f.injective.eq_iff]))
    · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN1]; simp : f 4 ∈ G.neighborFinset (f 1))).symm (htf (f 1) (f 5) (f 4) h15 hadj)
    · exact absurd hadj (G.loopless.irrefl _)
    · simp
    · simp
    · simp
    · simp
    · exact absurd hadj (hnot_in 10 5 _ hN10 (by simp [f.injective.eq_iff]))
    · exact absurd hadj (hnot_in 11 5 _ hN11 (by simp [f.injective.eq_iff]))
  have h5_67 : G.Adj (f 5) (f 6) ∨ G.Adj (f 5) (f 7) := by
    by_contra h; push Not at h
    have hsub : G.neighborFinset (f 5) ⊆ {f 1, f 8, f 9} := by
      intro w hw; have hm := h5_sub hw; have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hadj h.1
      · exact absurd hadj h.2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have h3 : (G.neighborFinset (f 5)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
    have heq : G.neighborFinset (f 5) = {f 1, f 8, f 9} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
    have h58 : G.Adj (f 5) (f 8) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
    have h59 : G.Adj (f 5) (f 9) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
    exact hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h58 h38 h59 h39
  have h5_89 : G.Adj (f 5) (f 8) ∨ G.Adj (f 5) (f 9) := by
    by_contra h; push Not at h
    have hsub : G.neighborFinset (f 5) ⊆ {f 1, f 6, f 7} := by
      intro w hw; have hm := h5_sub hw; have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hadj h.1
      · exact absurd hadj h.2
    have h3 : (G.neighborFinset (f 5)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
    have heq : G.neighborFinset (f 5) = {f 1, f 6, f 7} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
    have h56 : G.Adj (f 5) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
    have h57 : G.Adj (f 5) (f 7) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
    exact hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h56 h26 h57 h27
  rcases h5_67 with h56 | h57
  · have h59 : G.Adj (f 5) (f 9) := by
      rcases h5_89 with h58 | h59
      · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h56 h10_6 h58 h10_8)
      · exact h59
    have h78 : G.Adj (f 7) (f 8) := by
      have hsub : G.neighborFinset (f 7) ⊆ {f 2, f 11, f 8} := by
        intro w hw; have hadj : G.Adj (f 7) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        obtain ⟨i, rfl⟩ := f.surjective w
        fin_cases i
        · exact absurd hadj (hnot_in 0 7 _ hN0 (by simp [f.injective.eq_iff]))
        · exact absurd hadj (hnot_in 1 7 _ hN1 (by simp [f.injective.eq_iff]))
        · simp
        · exact absurd hadj (hnot_in 3 7 _ hN3 (by simp [f.injective.eq_iff]))
        · exact absurd h11_4.symm (htf (f 11) (f 7) (f 4) h11_7 hadj)
        · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h26 h56 h27 hadj.symm)
        · exact absurd h26.symm (htf (f 2) (f 7) (f 6) h27 hadj)
        · exact absurd hadj (G.loopless.irrefl _)
        · simp
        · exact absurd h11_9.symm (htf (f 11) (f 7) (f 9) h11_7 hadj)
        · exact absurd hadj (hnot_in 10 7 _ hN10 (by simp [f.injective.eq_iff]))
        · simp
      have h3 : (G.neighborFinset (f 7)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
      have heq : G.neighborFinset (f 7) = {f 2, f 11, f 8} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
    -- 0 - 1 - 5 - 9 - 11 - 7 - 8 - 3 - 0
    refine eight_cycle_from_octuple G h01 h15 h59 h11_9.symm h11_7 h78 h38.symm h03.symm ?_
    exact List.Nodup.map f.injective (by decide : ([1, 5, 9, 11, 7, 8, 3, 0] : List (Fin 12)).Nodup)
  · have h58 : G.Adj (f 5) (f 8) := by
      rcases h5_89 with h58 | h59
      · exact h58
      · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h57 h11_7 h59 h11_9)
    have h69 : G.Adj (f 6) (f 9) := by
      have hsub : G.neighborFinset (f 6) ⊆ {f 2, f 10, f 9} := by
        intro w hw; have hadj : G.Adj (f 6) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        obtain ⟨i, rfl⟩ := f.surjective w
        fin_cases i
        · exact absurd hadj (hnot_in 0 6 _ hN0 (by simp [f.injective.eq_iff]))
        · exact absurd hadj (hnot_in 1 6 _ hN1 (by simp [f.injective.eq_iff]))
        · simp
        · exact absurd hadj (hnot_in 3 6 _ hN3 (by simp [f.injective.eq_iff]))
        · exact absurd h10_4.symm (htf (f 10) (f 6) (f 4) h10_6 hadj)
        · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h26 hadj.symm h27 h57)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd h27.symm (htf (f 2) (f 6) (f 7) h26 hadj)
        · exact absurd h10_8.symm (htf (f 10) (f 6) (f 8) h10_6 hadj)
        · simp
        · simp
        · exact absurd hadj (hnot_in 11 6 _ hN11 (by simp [f.injective.eq_iff]))
      have h3 : (G.neighborFinset (f 6)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
      have heq : G.neighborFinset (f 6) = {f 2, f 10, f 9} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
    -- 0 - 1 - 5 - 8 - 10 - 6 - 9 - 3 - 0
    refine eight_cycle_from_octuple G h01 h15 h58 h10_8.symm h10_6 h69 h39.symm h03.symm ?_
    exact List.Nodup.map f.injective (by decide : ([1, 5, 8, 10, 6, 9, 3, 0] : List (Fin 12)).Nodup)

/- Subcase 1b: ¬ Adj (f 10) (f 11), N(f 10) = {4,6,8}, N(f 11) = {5,7,9}. -/
private theorem case1b_has_c8
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (f : Fin 12 ≃ V)
    (hN0 : G.neighborFinset (f 0) = {f 1, f 2, f 3})
    (hN1 : G.neighborFinset (f 1) = {f 0, f 4, f 5})
    (hN2 : G.neighborFinset (f 2) = {f 0, f 6, f 7})
    (hN3 : G.neighborFinset (f 3) = {f 0, f 8, f 9})
    (hN10 : G.neighborFinset (f 10) = {f 4, f 6, f 8})
    (hN11 : G.neighborFinset (f 11) = {f 5, f 7, f 9}) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  have h01 : G.Adj (f 0) (f 1) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN0]; simp)
  have h02 : G.Adj (f 0) (f 2) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN0]; simp)
  have h03 : G.Adj (f 0) (f 3) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN0]; simp)
  have h14 : G.Adj (f 1) (f 4) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN1]; simp)
  have h15 : G.Adj (f 1) (f 5) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN1]; simp)
  have h26 : G.Adj (f 2) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN2]; simp)
  have h27 : G.Adj (f 2) (f 7) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN2]; simp)
  have h38 : G.Adj (f 3) (f 8) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN3]; simp)
  have h39 : G.Adj (f 3) (f 9) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN3]; simp)
  have h10_4 : G.Adj (f 10) (f 4) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h10_6 : G.Adj (f 10) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h10_8 : G.Adj (f 10) (f 8) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h11_5 : G.Adj (f 11) (f 5) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have h11_7 : G.Adj (f 11) (f 7) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have h11_9 : G.Adj (f 11) (f 9) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have hnot_in : ∀ (a b : Fin 12) (S : Finset V), G.neighborFinset (f a) = S →
      f b ∉ S → ¬ G.Adj (f b) (f a) := fun a b S hS hmem hadj =>
    hmem (hS ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm)
  have h4_hit : G.Adj (f 4) (f 7) ∨ G.Adj (f 4) (f 9) := by
    by_contra h; push Not at h
    have hsub : G.neighborFinset (f 4) ⊆ {f 1, f 10} := by
      intro w hw; have hadj : G.Adj (f 4) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      obtain ⟨i, rfl⟩ := f.surjective w
      fin_cases i
      · exact absurd hadj (hnot_in 0 4 _ hN0 (by simp [f.injective.eq_iff]))
      · simp
      · exact absurd hadj (hnot_in 2 4 _ hN2 (by simp [f.injective.eq_iff]))
      · exact absurd hadj (hnot_in 3 4 _ hN3 (by simp [f.injective.eq_iff]))
      · exact absurd hadj (G.loopless.irrefl _)
      · exact absurd h15.symm (htf (f 1) (f 4) (f 5) h14 hadj)
      · exact absurd h10_6.symm (htf (f 10) (f 4) (f 6) h10_4 hadj)
      · exact absurd hadj h.1
      · exact absurd h10_8.symm (htf (f 10) (f 4) (f 8) h10_4 hadj)
      · exact absurd hadj h.2
      · simp
      · exact absurd hadj (hnot_in 11 4 _ hN11 (by simp [f.injective.eq_iff]))
    have h3 : (G.neighborFinset (f 4)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
    have hle : (G.neighborFinset _).card ≤ 2 := le_trans (Finset.card_le_card hsub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
    omega
  rcases h4_hit with h47 | h49
  · have h69 : G.Adj (f 6) (f 9) := by
      by_contra hno69
      have h65 : G.Adj (f 6) (f 5) := by
        have hsub : G.neighborFinset (f 6) ⊆ {f 2, f 10, f 5} := by
          intro w hw; have hadj : G.Adj (f 6) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          obtain ⟨i, rfl⟩ := f.surjective w
          fin_cases i
          · exact absurd hadj (hnot_in 0 6 _ hN0 (by simp [f.injective.eq_iff]))
          · exact absurd hadj (hnot_in 1 6 _ hN1 (by simp [f.injective.eq_iff]))
          · simp
          · exact absurd hadj (hnot_in 3 6 _ hN3 (by simp [f.injective.eq_iff]))
          · exact absurd h10_4.symm (htf (f 10) (f 6) (f 4) h10_6 hadj)
          · simp
          · exact absurd hadj (G.loopless.irrefl _)
          · exact absurd h27.symm (htf (f 2) (f 6) (f 7) h26 hadj)
          · exact absurd h10_8.symm (htf (f 10) (f 6) (f 8) h10_6 hadj)
          · exact absurd hadj hno69
          · simp
          · exact absurd hadj (hnot_in 11 6 _ hN11 (by simp [f.injective.eq_iff]))
        have h3 : (G.neighborFinset (f 6)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
        have heq : G.neighborFinset (f 6) = {f 2, f 10, f 5} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
      have hN5 : G.neighborFinset (f 5) = {f 1, f 11, f 6} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl | rfl; exact h15.symm; exact h11_5.symm; exact h65.symm
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      have h8_sub : G.neighborFinset (f 8) ⊆ {f 3, f 10} := by
        intro w hw; have hadj : G.Adj (f 8) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        obtain ⟨i, rfl⟩ := f.surjective w
        fin_cases i
        · exact absurd hadj (hnot_in 0 8 _ hN0 (by simp [f.injective.eq_iff]))
        · exact absurd hadj (hnot_in 1 8 _ hN1 (by simp [f.injective.eq_iff]))
        · exact absurd hadj (hnot_in 2 8 _ hN2 (by simp [f.injective.eq_iff]))
        · simp
        · exact absurd h10_4.symm (htf (f 10) (f 8) (f 4) h10_8 hadj)
        · exact absurd hadj (hnot_in 5 8 _ hN5 (by simp [f.injective.eq_iff]))
        · exact absurd h10_6.symm (htf (f 10) (f 8) (f 6) h10_8 hadj)
        · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_4 h47.symm h10_8 hadj.symm)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd h39.symm (htf (f 3) (f 8) (f 9) h38 hadj)
        · simp
        · exact absurd hadj (hnot_in 11 8 _ hN11 (by simp [f.injective.eq_iff]))
      have h3 : (G.neighborFinset (f 8)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
      have hle : (G.neighborFinset _).card ≤ 2 := le_trans (Finset.card_le_card h8_sub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
      omega
    -- 0 - 1 - 4 - 7 - 11 - 9 - 6 - 2 - 0
    refine eight_cycle_from_octuple G h01 h14 h47 h11_7.symm h11_9 h69.symm h26.symm h02.symm ?_
    exact List.Nodup.map f.injective (by decide : ([1, 4, 7, 11, 9, 6, 2, 0] : List (Fin 12)).Nodup)
  · have h87 : G.Adj (f 8) (f 7) := by
      by_contra hno87
      have h85 : G.Adj (f 8) (f 5) := by
        have hsub : G.neighborFinset (f 8) ⊆ {f 3, f 10, f 5} := by
          intro w hw; have hadj : G.Adj (f 8) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          obtain ⟨i, rfl⟩ := f.surjective w
          fin_cases i
          · exact absurd hadj (hnot_in 0 8 _ hN0 (by simp [f.injective.eq_iff]))
          · exact absurd hadj (hnot_in 1 8 _ hN1 (by simp [f.injective.eq_iff]))
          · exact absurd hadj (hnot_in 2 8 _ hN2 (by simp [f.injective.eq_iff]))
          · simp
          · exact absurd h10_4.symm (htf (f 10) (f 8) (f 4) h10_8 hadj)
          · simp
          · exact absurd h10_6.symm (htf (f 10) (f 8) (f 6) h10_8 hadj)
          · exact absurd hadj hno87
          · exact absurd hadj (G.loopless.irrefl _)
          · exact absurd h39.symm (htf (f 3) (f 8) (f 9) h38 hadj)
          · simp
          · exact absurd hadj (hnot_in 11 8 _ hN11 (by simp [f.injective.eq_iff]))
        have h3 : (G.neighborFinset (f 8)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
        have heq : G.neighborFinset (f 8) = {f 3, f 10, f 5} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
      have hN5 : G.neighborFinset (f 5) = {f 1, f 11, f 8} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]
          rcases hw with rfl | rfl | rfl; exact h15.symm; exact h11_5.symm; exact h85.symm
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      have h6_sub : G.neighborFinset (f 6) ⊆ {f 2, f 10} := by
        intro w hw; have hadj : G.Adj (f 6) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        obtain ⟨i, rfl⟩ := f.surjective w
        fin_cases i
        · exact absurd hadj (hnot_in 0 6 _ hN0 (by simp [f.injective.eq_iff]))
        · exact absurd hadj (hnot_in 1 6 _ hN1 (by simp [f.injective.eq_iff]))
        · simp
        · exact absurd hadj (hnot_in 3 6 _ hN3 (by simp [f.injective.eq_iff]))
        · exact absurd h10_4.symm (htf (f 10) (f 6) (f 4) h10_6 hadj)
        · exact absurd hadj (hnot_in 5 6 _ hN5 (by simp [f.injective.eq_iff]))
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd h27.symm (htf (f 2) (f 6) (f 7) h26 hadj)
        · exact absurd h10_8.symm (htf (f 10) (f 6) (f 8) h10_6 hadj)
        · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_4 h49.symm h10_6 hadj.symm)
        · simp
        · exact absurd hadj (hnot_in 11 6 _ hN11 (by simp [f.injective.eq_iff]))
      have h3 : (G.neighborFinset (f 6)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
      have hle : (G.neighborFinset _).card ≤ 2 := le_trans (Finset.card_le_card h6_sub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
      omega
    -- 0 - 1 - 4 - 9 - 11 - 7 - 8 - 3 - 0
    refine eight_cycle_from_octuple G h01 h14 h49 h11_9.symm h11_7 h87.symm h38.symm h03.symm ?_
    exact List.Nodup.map f.injective (by decide : ([1, 4, 9, 11, 7, 8, 3, 0] : List (Fin 12)).Nodup)

/- Subcase 2a: Adj (f 10) (f 11), N(f 10) = {11,4,6}, N(f 11) = {10,5,7}. -/
private theorem case2a_has_c8
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (f : Fin 12 ≃ V)
    (hN0 : G.neighborFinset (f 0) = {f 1, f 2, f 3})
    (hN1 : G.neighborFinset (f 1) = {f 0, f 4, f 5})
    (hN2 : G.neighborFinset (f 2) = {f 0, f 6, f 7})
    (hN3 : G.neighborFinset (f 3) = {f 0, f 8, f 9})
    (hN10 : G.neighborFinset (f 10) = {f 11, f 4, f 6})
    (hN11 : G.neighborFinset (f 11) = {f 10, f 5, f 7}) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  have h01 : G.Adj (f 0) (f 1) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN0]; simp)
  have h02 : G.Adj (f 0) (f 2) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN0]; simp)
  have h14 : G.Adj (f 1) (f 4) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN1]; simp)
  have h15 : G.Adj (f 1) (f 5) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN1]; simp)
  have h26 : G.Adj (f 2) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN2]; simp)
  have h27 : G.Adj (f 2) (f 7) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN2]; simp)
  have h38 : G.Adj (f 3) (f 8) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN3]; simp)
  have h39 : G.Adj (f 3) (f 9) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN3]; simp)
  have h10_11 : G.Adj (f 10) (f 11) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h10_4 : G.Adj (f 10) (f 4) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h10_6 : G.Adj (f 10) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h11_5 : G.Adj (f 11) (f 5) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have h11_7 : G.Adj (f 11) (f 7) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have hnot_in : ∀ (a b : Fin 12) (S : Finset V), G.neighborFinset (f a) = S →
      f b ∉ S → ¬ G.Adj (f b) (f a) := fun a b S hS hmem hadj =>
    hmem (hS ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm)
  have h4_hit : G.Adj (f 4) (f 8) ∨ G.Adj (f 4) (f 9) := by
    by_contra h; push Not at h
    have hsub : G.neighborFinset (f 4) ⊆ {f 1, f 10} := by
      intro w hw; have hadj : G.Adj (f 4) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      obtain ⟨i, rfl⟩ := f.surjective w
      fin_cases i
      · exact absurd hadj (hnot_in 0 4 _ hN0 (by simp [f.injective.eq_iff]))
      · simp
      · exact absurd hadj (hnot_in 2 4 _ hN2 (by simp [f.injective.eq_iff]))
      · exact absurd hadj (hnot_in 3 4 _ hN3 (by simp [f.injective.eq_iff]))
      · exact absurd hadj (G.loopless.irrefl _)
      · exact absurd h15.symm (htf (f 1) (f 4) (f 5) h14 hadj)
      · exact absurd h10_6.symm (htf (f 10) (f 4) (f 6) h10_4 hadj)
      · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_4 hadj.symm h10_11 h11_7.symm)
      · exact absurd hadj h.1
      · exact absurd hadj h.2
      · simp
      · exact absurd hadj (hnot_in 11 4 _ hN11 (by simp [f.injective.eq_iff]))
    have h3 : (G.neighborFinset (f 4)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
    have hle : (G.neighborFinset _).card ≤ 2 := le_trans (Finset.card_le_card hsub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
    omega
  rcases h4_hit with h48 | h49
  · have h69 : G.Adj (f 6) (f 9) := by
      have hsub : G.neighborFinset (f 6) ⊆ {f 2, f 10, f 9} := by
        intro w hw; have hadj : G.Adj (f 6) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        obtain ⟨i, rfl⟩ := f.surjective w
        fin_cases i
        · exact absurd hadj (hnot_in 0 6 _ hN0 (by simp [f.injective.eq_iff]))
        · exact absurd hadj (hnot_in 1 6 _ hN1 (by simp [f.injective.eq_iff]))
        · simp
        · exact absurd hadj (hnot_in 3 6 _ hN3 (by simp [f.injective.eq_iff]))
        · exact absurd h10_4.symm (htf (f 10) (f 6) (f 4) h10_6 hadj)
        · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_6 hadj.symm h10_11 h11_5.symm)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd h27.symm (htf (f 2) (f 6) (f 7) h26 hadj)
        · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_4.symm h10_6.symm h48 hadj)
        · simp
        · simp
        · exact absurd hadj (hnot_in 11 6 _ hN11 (by simp [f.injective.eq_iff]))
      have h3 : (G.neighborFinset (f 6)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
      have heq : G.neighborFinset (f 6) = {f 2, f 10, f 9} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
    -- 0 - 1 - 4 - 8 - 3 - 9 - 6 - 2 - 0
    refine eight_cycle_from_octuple G h01 h14 h48 h38.symm h39 h69.symm h26.symm h02.symm ?_
    exact List.Nodup.map f.injective (by decide : ([1, 4, 8, 3, 9, 6, 2, 0] : List (Fin 12)).Nodup)
  · have h68 : G.Adj (f 6) (f 8) := by
      have hsub : G.neighborFinset (f 6) ⊆ {f 2, f 10, f 8} := by
        intro w hw; have hadj : G.Adj (f 6) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        obtain ⟨i, rfl⟩ := f.surjective w
        fin_cases i
        · exact absurd hadj (hnot_in 0 6 _ hN0 (by simp [f.injective.eq_iff]))
        · exact absurd hadj (hnot_in 1 6 _ hN1 (by simp [f.injective.eq_iff]))
        · simp
        · exact absurd hadj (hnot_in 3 6 _ hN3 (by simp [f.injective.eq_iff]))
        · exact absurd h10_4.symm (htf (f 10) (f 6) (f 4) h10_6 hadj)
        · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_6 hadj.symm h10_11 h11_5.symm)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd h27.symm (htf (f 2) (f 6) (f 7) h26 hadj)
        · simp
        · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_4.symm h10_6.symm h49 hadj)
        · simp
        · exact absurd hadj (hnot_in 11 6 _ hN11 (by simp [f.injective.eq_iff]))
      have h3 : (G.neighborFinset (f 6)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
      have heq : G.neighborFinset (f 6) = {f 2, f 10, f 8} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
    -- 0 - 1 - 4 - 9 - 3 - 8 - 6 - 2 - 0
    refine eight_cycle_from_octuple G h01 h14 h49 h39.symm h38 h68.symm h26.symm h02.symm ?_
    exact List.Nodup.map f.injective (by decide : ([1, 4, 9, 3, 8, 6, 2, 0] : List (Fin 12)).Nodup)

/- Subcase 2b: Adj (f 10) (f 11), N(f 10) = {11,4,6}, N(f 11) = {10,5,8}. -/
private theorem case2b_has_c8
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (f : Fin 12 ≃ V)
    (hN0 : G.neighborFinset (f 0) = {f 1, f 2, f 3})
    (hN1 : G.neighborFinset (f 1) = {f 0, f 4, f 5})
    (hN2 : G.neighborFinset (f 2) = {f 0, f 6, f 7})
    (hN3 : G.neighborFinset (f 3) = {f 0, f 8, f 9})
    (hN10 : G.neighborFinset (f 10) = {f 11, f 4, f 6})
    (hN11 : G.neighborFinset (f 11) = {f 10, f 5, f 8}) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  have h01 : G.Adj (f 0) (f 1) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN0]; simp)
  have h03 : G.Adj (f 0) (f 3) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN0]; simp)
  have h14 : G.Adj (f 1) (f 4) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN1]; simp)
  have h15 : G.Adj (f 1) (f 5) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN1]; simp)
  have h26 : G.Adj (f 2) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN2]; simp)
  have h27 : G.Adj (f 2) (f 7) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN2]; simp)
  have h39 : G.Adj (f 3) (f 9) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN3]; simp)
  have h10_11 : G.Adj (f 10) (f 11) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h10_4 : G.Adj (f 10) (f 4) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h10_6 : G.Adj (f 10) (f 6) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN10]; simp)
  have h11_5 : G.Adj (f 11) (f 5) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have h11_8 : G.Adj (f 11) (f 8) := (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hN11]; simp)
  have hnot_in : ∀ (a b : Fin 12) (S : Finset V), G.neighborFinset (f a) = S →
      f b ∉ S → ¬ G.Adj (f b) (f a) := fun a b S hS hmem hadj =>
    hmem (hS ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm)
  have h69 : G.Adj (f 6) (f 9) := by
    have hsub : G.neighborFinset (f 6) ⊆ {f 2, f 10, f 9} := by
      intro w hw; have hadj : G.Adj (f 6) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      obtain ⟨i, rfl⟩ := f.surjective w
      fin_cases i
      · exact absurd hadj (hnot_in 0 6 _ hN0 (by simp [f.injective.eq_iff]))
      · exact absurd hadj (hnot_in 1 6 _ hN1 (by simp [f.injective.eq_iff]))
      · simp
      · exact absurd hadj (hnot_in 3 6 _ hN3 (by simp [f.injective.eq_iff]))
      · exact absurd h10_4.symm (htf (f 10) (f 6) (f 4) h10_6 hadj)
      · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_6 hadj.symm h10_11 h11_5.symm)
      · exact absurd hadj (G.loopless.irrefl _)
      · exact absurd h27.symm (htf (f 2) (f 6) (f 7) h26 hadj)
      · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_6 hadj.symm h10_11 h11_8.symm)
      · simp
      · simp
      · exact absurd hadj (hnot_in 11 6 _ hN11 (by simp [f.injective.eq_iff]))
    have h3 : (G.neighborFinset (f 6)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
    have heq : G.neighborFinset (f 6) = {f 2, f 10, f 9} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
  have h47 : G.Adj (f 4) (f 7) := by
    have hsub : G.neighborFinset (f 4) ⊆ {f 1, f 10, f 7} := by
      intro w hw; have hadj : G.Adj (f 4) w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      obtain ⟨i, rfl⟩ := f.surjective w
      fin_cases i
      · exact absurd hadj (hnot_in 0 4 _ hN0 (by simp [f.injective.eq_iff]))
      · simp
      · exact absurd hadj (hnot_in 2 4 _ hN2 (by simp [f.injective.eq_iff]))
      · exact absurd hadj (hnot_in 3 4 _ hN3 (by simp [f.injective.eq_iff]))
      · exact absurd hadj (G.loopless.irrefl _)
      · exact absurd h15.symm (htf (f 1) (f 4) (f 5) h14 hadj)
      · exact absurd h10_6.symm (htf (f 10) (f 4) (f 6) h10_4 hadj)
      · simp
      · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_4 hadj.symm h10_11 h11_8.symm)
      · exact False.elim (hc4_no_common_pair G hc4 (f.injective.ne (by decide)) (f.injective.ne (by decide)) h10_4.symm h10_6.symm hadj h69)
      · simp
      · exact absurd hadj (hnot_in 11 4 _ hN11 (by simp [f.injective.eq_iff]))
    have h3 : (G.neighborFinset (f 4)).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
    have heq : G.neighborFinset (f 4) = {f 1, f 10, f 7} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact le_trans (Finset.card_insert_le _ _) (by simp))
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [heq]; simp)
  -- 0 - 1 - 4 - 7 - 2 - 6 - 9 - 3 - 0
  refine eight_cycle_from_octuple G h01 h14 h47 h27.symm h26 h69 h39.symm h03.symm ?_
  exact List.Nodup.map f.injective (by decide : ([1, 4, 7, 2, 6, 9, 3, 0] : List (Fin 12)).Nodup)

private theorem card_ne_twelve_of_cubic_girth5
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hcard : Fintype.card V = 12)
    (hdeg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (hc8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) : False := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hne
  have hNv0_card : (G.neighborFinset v0).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
  rcases (⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hNv0_card])).symm⟩ : Nonempty (Fin 3 ≃ G.neighborFinset v0)) with ⟨eU⟩
  let u : Fin 3 → V := fun i => (eU i).val
  have hu_inj : Function.Injective u := fun i j h => eU.injective (Subtype.ext h)
  have hu_adj : ∀ i : Fin 3, G.Adj v0 (u i) := fun i => (SimpleGraph.mem_neighborFinset _ _ _).mp (eU i).property
  let S0 : Finset V := insert v0 (G.neighborFinset v0)
  have hv0_not_N : v0 ∉ G.neighborFinset v0 := fun h => G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
  have hS0_card : S0.card = 4 := by rw [Finset.card_insert_of_notMem hv0_not_N, hNv0_card]
  let E : Fin 3 → Finset V := fun i => (G.neighborFinset (u i)).erase v0
  have hE_card : ∀ i : Fin 3, (E i).card = 2 := fun i => by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr (hu_adj i).symm),
        G.card_neighborFinset_eq_degree, hdeg]
  have hE_disj_S0 : ∀ i : Fin 3, Disjoint S0 (E i) := by
    intro i; rw [Finset.disjoint_left]; intro w hwS hwE
    have hwu : G.Adj (u i) w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hwE)
    have hwv : w ≠ v0 := (Finset.mem_erase.mp hwE).1
    rcases Finset.mem_insert.mp hwS with rfl | hwN
    · exact hwv rfl
    · exact htf v0 (u i) w (hu_adj i) hwu ((SimpleGraph.mem_neighborFinset _ _ _).mp hwN).symm
  have hE_disj : ∀ {i j : Fin 3}, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hw1 hw2
    exact hc4_no_common_pair G hc4 (hu_inj.ne hij) (Finset.mem_erase.mp hw1).1.symm
      (hu_adj i).symm (hu_adj j).symm
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hw1))
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase hw2))
  let L2 : Finset V := E 0 ∪ E 1 ∪ E 2
  have hL2_card : L2.card = 6 := by
    have hd01 : Disjoint (E 0) (E 1) := hE_disj (by decide)
    have hd012 : Disjoint (E 0 ∪ E 1) (E 2) := Finset.disjoint_union_left.mpr ⟨hE_disj (by decide), hE_disj (by decide)⟩
    change (E 0 ∪ E 1 ∪ E 2).card = 6
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hE_card 0, hE_card 1, hE_card 2]
  have hS0_L2 : Disjoint S0 L2 :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hE_disj_S0 0, hE_disj_S0 1⟩, hE_disj_S0 2⟩
  let R : Finset V := Finset.univ \ (S0 ∪ L2)
  have hR_card : R.card = 2 := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := S0 ∪ L2) (t := Finset.univ))
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_union_of_disjoint hS0_L2, hS0_card, hL2_card] at h1
    change (Finset.univ \ (S0 ∪ L2)).card = 2
    omega
  rcases Finset.card_eq_two.mp hR_card with ⟨r0, r1, hr01, hR_eq⟩
  have hr_not_SL : ∀ r ∈ R, r ∉ S0 ∧ r ∉ L2 := fun r hr => by
    have h := (Finset.mem_sdiff.mp hr).2; simp only [Finset.mem_union, not_or] at h; exact h
  have hr_sub_LR : ∀ r ∈ R, G.neighborFinset r ⊆ L2 ∪ R := by
    intro r hr w hw
    have hrw : G.Adj r w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    have hrS := (hr_not_SL r hr).1; have hrL := (hr_not_SL r hr).2
    by_cases hwS : w ∈ S0
    · exfalso; rcases Finset.mem_insert.mp hwS with rfl | hwN
      · exact hrS (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hrw.symm))
      · obtain ⟨i, hi⟩ := eU.surjective ⟨w, hwN⟩
        have hwi : u i = w := congrArg Subtype.val hi
        rw [← hwi] at hrw
        have hr_notv0 : r ≠ v0 := fun h => hrS (by simp [S0, h])
        have hrEi : r ∈ E i := Finset.mem_erase.mpr ⟨hr_notv0, (SimpleGraph.mem_neighborFinset _ _ _).mpr hrw.symm⟩
        apply hrL; fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hrEi)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hrEi)
        · exact Finset.mem_union_right _ hrEi
    · by_cases hwL : w ∈ L2
      · exact Finset.mem_union_left _ hwL
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwS, hwL]⟩)
  have hr_le1 : ∀ r ∈ R, ∀ i : Fin 3, (G.neighborFinset r ∩ E i).card ≤ 1 := by
    intro r hr i; by_contra hgt
    rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset r ∩ E i).card) with ⟨x, hx, y, hy, hxy⟩
    have hru : r ≠ u i := fun h => (hr_not_SL r hr).1 (h ▸ Finset.mem_insert_of_mem (eU i).property)
    exact hc4_no_common_pair G hc4 hru hxy
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hx).2))
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hy).1)
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hy).2))
  -- Build Fin 12 ≃ V helper for any choice of permutation σ : Fin 3 ≃ Fin 3 and ordered pairs (a_k, b_k) of E (σ k)
  have mkEquiv : ∀ (σ : Equiv.Perm (Fin 3)) (a b : Fin 3 → V),
      (∀ k, E (σ k) = {a k, b k}) →
      ∃ f : Fin 12 ≃ V,
        f 0 = v0 ∧ f 1 = u (σ 0) ∧ f 2 = u (σ 1) ∧ f 3 = u (σ 2) ∧
        f 4 = a 0 ∧ f 5 = b 0 ∧ f 6 = a 1 ∧ f 7 = b 1 ∧ f 8 = a 2 ∧ f 9 = b 2 ∧
        f 10 = r0 ∧ f 11 = r1 ∧
        G.neighborFinset (f 0) = {f 1, f 2, f 3} ∧
        G.neighborFinset (f 1) = {f 0, f 4, f 5} ∧
        G.neighborFinset (f 2) = {f 0, f 6, f 7} ∧
        G.neighborFinset (f 3) = {f 0, f 8, f 9} := by
    intro σ a b hEab
    let g : Fin 12 → V
      | ⟨0, _⟩ => v0 | ⟨1, _⟩ => u (σ 0) | ⟨2, _⟩ => u (σ 1) | ⟨3, _⟩ => u (σ 2)
      | ⟨4, _⟩ => a 0 | ⟨5, _⟩ => b 0 | ⟨6, _⟩ => a 1 | ⟨7, _⟩ => b 1
      | ⟨8, _⟩ => a 2 | ⟨9, _⟩ => b 2 | ⟨10, _⟩ => r0 | ⟨11, _⟩ => r1
    have hsurj : Function.Surjective g := by
      intro w
      by_cases hwS : w ∈ S0
      · rcases Finset.mem_insert.mp hwS with rfl | hwN
        · exact ⟨0, rfl⟩
        · obtain ⟨j, hj⟩ := eU.surjective ⟨w, hwN⟩
          have hwj : u (σ (σ.symm j)) = w := by simpa [u] using congrArg Subtype.val hj
          generalize hm : σ.symm j = m at hwj
          fin_cases m
          · exact ⟨1, hwj⟩
          · exact ⟨2, hwj⟩
          · exact ⟨3, hwj⟩
      · by_cases hwL : w ∈ L2
        · have : ∃ j : Fin 3, w ∈ E j := by
            simp only [L2, Finset.mem_union] at hwL
            rcases hwL with (h | h) | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩
          rcases this with ⟨j, hj⟩
          have hm : w ∈ E (σ (σ.symm j)) := by simpa using hj
          generalize hk : σ.symm j = k at hm
          rw [hEab k] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          fin_cases k
          · rcases hm with rfl | rfl; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩
          · rcases hm with rfl | rfl; exact ⟨6, rfl⟩; exact ⟨7, rfl⟩
          · rcases hm with rfl | rfl; exact ⟨8, rfl⟩; exact ⟨9, rfl⟩
        · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwS, hwL]⟩
          rw [hR_eq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl; exact ⟨10, rfl⟩; exact ⟨11, rfl⟩
    let f : Fin 12 ≃ V := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hsurj, by rw [Fintype.card_fin, hcard]⟩)
    have hNu : ∀ k : Fin 3, G.neighborFinset (u (σ k)) = {v0, a k, b k} := fun k => by
      have := Finset.insert_erase ((SimpleGraph.mem_neighborFinset _ _ _).mpr (hu_adj (σ k)).symm)
      rw [← this]; change insert v0 (E (σ k)) = {v0, a k, b k}; rw [hEab k]
    have hNv0 : G.neighborFinset v0 = {u (σ 0), u (σ 1), u (σ 2)} := by
      ext w; constructor
      · intro hw; obtain ⟨j, hj⟩ := eU.surjective ⟨w, hw⟩
        have hwj : u (σ (σ.symm j)) = w := by simpa [u] using congrArg Subtype.val hj
        generalize hm : σ.symm j = m at hwj; rw [← hwj]; fin_cases m <;> simp
      · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact (eU _).property
    exact ⟨f, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNv0, hNu 0, hNu 1, hNu 2⟩
  have hpartner : ∀ (i : Fin 3) (x : V), x ∈ E i → ∃ y, E i = {x, y} := by
    intro i x hx
    have h1 : (E i \ {x}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hx), Finset.card_singleton, hE_card i]
    rcases Finset.card_eq_one.mp h1 with ⟨y, hy⟩
    refine ⟨y, ?_⟩; ext w; by_cases hwx : w = x
    · subst hwx; simp [hx]
    · have : w ∈ E i \ {x} ↔ w ∈ E i := by simp [hwx]
      rw [← this, hy]; simp [hwx]
  have hr0_R : r0 ∈ R := by rw [hR_eq]; simp
  have hr1_R : r1 ∈ R := by rw [hR_eq]; simp
  have hr_sum_E : ∀ r ∈ R, (G.neighborFinset r ∩ L2).card =
      (G.neighborFinset r ∩ E 0).card + (G.neighborFinset r ∩ E 1).card + (G.neighborFinset r ∩ E 2).card := by
    intro r _
    have hpart : G.neighborFinset r ∩ L2 =
        (G.neighborFinset r ∩ E 0) ∪ (G.neighborFinset r ∩ E 1) ∪ (G.neighborFinset r ∩ E 2) := by
      ext w; simp only [L2, Finset.mem_inter, Finset.mem_union]; tauto
    have hd01 : Disjoint (G.neighborFinset r ∩ E 0) (G.neighborFinset r ∩ E 1) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (hE_disj (by decide)))
    have hd012 : Disjoint ((G.neighborFinset r ∩ E 0) ∪ (G.neighborFinset r ∩ E 1)) (G.neighborFinset r ∩ E 2) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left Finset.inter_subset_right
           (Finset.disjoint_of_subset_right Finset.inter_subset_right (hE_disj (by decide))),
         Finset.disjoint_of_subset_left Finset.inter_subset_right
           (Finset.disjoint_of_subset_right Finset.inter_subset_right (hE_disj (by decide)))⟩
    rw [hpart, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  by_cases h1011 : G.Adj r0 r1
  · -- Case 2: G.Adj r0 r1 → each of r0, r1 has 2 neighbors in L2 (in 2 distinct E_i)
    have hr_L2_card : ∀ r ∈ R, (G.neighborFinset r ∩ L2).card = 2 := by
      intro r hr
      have hsub := hr_sub_LR r hr
      have hother : ∃ r' ∈ R, r' ≠ r ∧ G.Adj r r' := by
        rw [hR_eq] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact ⟨r1, hr1_R, hr01.symm, h1011⟩
        · exact ⟨r0, hr0_R, hr01, h1011.symm⟩
      rcases hother with ⟨r', hr'R, hr'ne, hrr'⟩
      have hinterR : G.neighborFinset r ∩ R = {r'} := by
        ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hrw, hwR⟩
          rw [hR_eq] at hr hwR hr'R; simp only [Finset.mem_insert, Finset.mem_singleton] at hr hwR hr'R
          rcases hr with rfl | rfl <;> rcases hwR with rfl | rfl <;> rcases hr'R with rfl | rfl
          · exact absurd hrw (G.loopless.irrefl _)
          · exact absurd hrw (G.loopless.irrefl _)
          · exact absurd rfl hr'ne
          · rfl
          · rfl
          · exact absurd rfl hr'ne
          · exact absurd hrw (G.loopless.irrefl _)
          · exact absurd hrw (G.loopless.irrefl _)
        · rintro rfl; exact ⟨hrr', hr'R⟩
      have hpart : G.neighborFinset r = (G.neighborFinset r ∩ L2) ∪ (G.neighborFinset r ∩ R) := by
        ext w; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hw; rcases Finset.mem_union.mp (hsub hw) with h | h; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint (G.neighborFinset r ∩ L2) (G.neighborFinset r ∩ R) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right
            (Finset.disjoint_of_subset_left Finset.subset_union_right Finset.disjoint_sdiff))
      have hsum : (G.neighborFinset r).card = (G.neighborFinset r ∩ L2).card + (G.neighborFinset r ∩ R).card := by
        conv_lhs => rw [hpart]; exact Finset.card_union_of_disjoint hdisj
      rw [G.card_neighborFinset_eq_degree, hdeg, hinterR, Finset.card_singleton] at hsum; omega
    -- Pick the unique i_miss where r0 has 0 neighbors; swap i_miss to index 2!
    have hsum0 := hr_sum_E r0 hr0_R; rw [hr_L2_card r0 hr0_R] at hsum0
    have hc00 := hr_le1 r0 hr0_R 0; have hc01 := hr_le1 r0 hr0_R 1; have hc02 := hr_le1 r0 hr0_R 2
    have hmiss : ∃ im : Fin 3, (G.neighborFinset r0 ∩ E im).card = 0 := by
      by_cases h0 : (G.neighborFinset r0 ∩ E 0).card = 0; exact ⟨0, h0⟩
      by_cases h1 : (G.neighborFinset r0 ∩ E 1).card = 0; exact ⟨1, h1⟩
      exact ⟨2, by omega⟩
    rcases hmiss with ⟨im, him⟩
    let σ0 : Equiv.Perm (Fin 3) := Equiv.swap 2 im
    have hσ0_0 : (G.neighborFinset r0 ∩ E (σ0 0)).card = 1 := by
      have hm : σ0 2 = im := by simp [σ0]
      have : (G.neighborFinset r0 ∩ E (σ0 0)).card + (G.neighborFinset r0 ∩ E (σ0 1)).card +
             (G.neighborFinset r0 ∩ E (σ0 2)).card = 2 := by
        fin_cases im <;> simp [σ0, Equiv.swap_apply_def] <;> omega
      have ha := hr_le1 r0 hr0_R (σ0 0); have hb := hr_le1 r0 hr0_R (σ0 1); rw [hm, him] at this; omega
    have hσ0_1 : (G.neighborFinset r0 ∩ E (σ0 1)).card = 1 := by
      have hm : σ0 2 = im := by simp [σ0]
      have : (G.neighborFinset r0 ∩ E (σ0 0)).card + (G.neighborFinset r0 ∩ E (σ0 1)).card +
             (G.neighborFinset r0 ∩ E (σ0 2)).card = 2 := by
        fin_cases im <;> simp [σ0, Equiv.swap_apply_def] <;> omega
      have ha := hr_le1 r0 hr0_R (σ0 0); have hb := hr_le1 r0 hr0_R (σ0 1); rw [hm, him] at this; omega
    rcases Finset.card_eq_one.mp hσ0_0 with ⟨a0, ha0_eq⟩
    rcases Finset.card_eq_one.mp hσ0_1 with ⟨a1, ha1_eq⟩
    have ha0_m : a0 ∈ G.neighborFinset r0 ∩ E (σ0 0) := by rw [ha0_eq]; simp
    have ha1_m : a1 ∈ G.neighborFinset r0 ∩ E (σ0 1) := by rw [ha1_eq]; simp
    have hr0a0 : G.Adj r0 a0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha0_m).1
    have hr0a1 : G.Adj r0 a1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha1_m).1
    rcases hpartner (σ0 0) a0 (Finset.mem_inter.mp ha0_m).2 with ⟨b0, hb0_eq⟩
    rcases hpartner (σ0 1) a1 (Finset.mem_inter.mp ha1_m).2 with ⟨b1, hb1_eq⟩
    -- Now check r1's 2 neighbors in L2 (disjoint from {a0, a1} by htf with r0!)
    have hsum1 := hr_sum_E r1 hr1_R; rw [hr_L2_card r1 hr1_R] at hsum1
    have h1_sum_σ : (G.neighborFinset r1 ∩ E (σ0 0)).card + (G.neighborFinset r1 ∩ E (σ0 1)).card +
        (G.neighborFinset r1 ∩ E (σ0 2)).card = 2 := by
      fin_cases im <;> simp [σ0, Equiv.swap_apply_def] <;> omega
    have h1_0le := hr_le1 r1 hr1_R (σ0 0); have h1_1le := hr_le1 r1 hr1_R (σ0 1); have h1_2le := hr_le1 r1 hr1_R (σ0 2)
    have hr1_not_a0 : ¬ G.Adj r1 a0 := fun h => htf r0 r1 a0 h1011 h hr0a0.symm
    have hr1_not_a1 : ¬ G.Adj r1 a1 := fun h => htf r0 r1 a1 h1011 h hr0a1.symm
    by_cases h1_2zero : (G.neighborFinset r1 ∩ E (σ0 2)).card = 0
    · -- Subcase 2a: r1 hits b0 ∈ E(σ0 0) and b1 ∈ E(σ0 1)!
      rcases Finset.card_eq_one.mp (by omega : (G.neighborFinset r1 ∩ E (σ0 0)).card = 1) with ⟨x0, hx0⟩
      rcases Finset.card_eq_one.mp (by omega : (G.neighborFinset r1 ∩ E (σ0 1)).card = 1) with ⟨x1, hx1⟩
      have hx0m : x0 ∈ G.neighborFinset r1 ∩ E (σ0 0) := by rw [hx0]; simp
      have hx1m : x1 ∈ G.neighborFinset r1 ∩ E (σ0 1) := by rw [hx1]; simp
      have hr1b0 : G.Adj r1 b0 := by
        have h1 := (Finset.mem_inter.mp hx0m).2; rw [hb0_eq] at h1
        rcases Finset.mem_insert.mp h1 with rfl | h
        · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx0m).1) hr1_not_a0
        · rw [Finset.mem_singleton.mp h] at hx0m; exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx0m).1
      have hr1b1 : G.Adj r1 b1 := by
        have h1 := (Finset.mem_inter.mp hx1m).2; rw [hb1_eq] at h1
        rcases Finset.mem_insert.mp h1 with rfl | h
        · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx1m).1) hr1_not_a1
        · rw [Finset.mem_singleton.mp h] at hx1m; exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx1m).1
      rcases Finset.card_eq_two.mp (hE_card (σ0 2)) with ⟨a2, b2, _, hb2_eq⟩
      let a : Fin 3 → V | ⟨0,_⟩ => a0 | ⟨1,_⟩ => a1 | ⟨2,_⟩ => a2
      let b : Fin 3 → V | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2
      rcases mkEquiv σ0 a b (fun k => by fin_cases k <;> assumption) with
        ⟨f, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hN0, hN1, hN2, hN3⟩
      have hN10 : G.neighborFinset (f 10) = {f 11, f 4, f 6} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf10, hf11]; exact h1011
          · rw [hf10, hf4]; exact hr0a0
          · rw [hf10, hf6]; exact hr0a1
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      have hN11 : G.neighborFinset (f 11) = {f 10, f 5, f 7} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf11, hf10]; exact h1011.symm
          · rw [hf11, hf5]; exact hr1b0
          · rw [hf11, hf7]; exact hr1b1
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      exact hc8 (case2a_has_c8 G hdeg htf hc4 f hN0 hN1 hN2 hN3 hN10 hN11)
    · -- Subcase 2b: r1 hits a2 ∈ E(σ0 2) and either b0 ∈ E(σ0 0) or b1 ∈ E(σ0 1)!
      rcases Finset.card_eq_one.mp (by omega : (G.neighborFinset r1 ∩ E (σ0 2)).card = 1) with ⟨a2, ha2_eq⟩
      have ha2_m : a2 ∈ G.neighborFinset r1 ∩ E (σ0 2) := by rw [ha2_eq]; simp
      have hr1a2 : G.Adj r1 a2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha2_m).1
      rcases hpartner (σ0 2) a2 (Finset.mem_inter.mp ha2_m).2 with ⟨b2, hb2_eq⟩
      by_cases h1_0one : (G.neighborFinset r1 ∩ E (σ0 0)).card = 1
      · rcases Finset.card_eq_one.mp h1_0one with ⟨x0, hx0⟩
        have hx0m : x0 ∈ G.neighborFinset r1 ∩ E (σ0 0) := by rw [hx0]; simp
        have hr1b0 : G.Adj r1 b0 := by
          have h1 := (Finset.mem_inter.mp hx0m).2; rw [hb0_eq] at h1
          rcases Finset.mem_insert.mp h1 with rfl | h
          · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx0m).1) hr1_not_a0
          · rw [Finset.mem_singleton.mp h] at hx0m; exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx0m).1
        let a : Fin 3 → V | ⟨0,_⟩ => a0 | ⟨1,_⟩ => a1 | ⟨2,_⟩ => a2
        let b : Fin 3 → V | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2
        rcases mkEquiv σ0 a b (fun k => by fin_cases k <;> assumption) with
          ⟨f, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hN0, hN1, hN2, hN3⟩
        have hN10 : G.neighborFinset (f 10) = {f 11, f 4, f 6} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
            · rw [hf10, hf11]; exact h1011
            · rw [hf10, hf4]; exact hr0a0
            · rw [hf10, hf6]; exact hr0a1
          · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [f.injective.eq_iff]
            · simp [f.injective.eq_iff]
        have hN11 : G.neighborFinset (f 11) = {f 10, f 5, f 8} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
            · rw [hf11, hf10]; exact h1011.symm
            · rw [hf11, hf5]; exact hr1b0
            · rw [hf11, hf8]; exact hr1a2
          · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [f.injective.eq_iff]
            · simp [f.injective.eq_iff]
        exact hc8 (case2b_has_c8 G hdeg htf hc4 f hN0 hN1 hN2 hN3 hN10 hN11)
      · -- r1 hits b1 ∈ E(σ0 1): swap 0 ↔ 1!
        rcases Finset.card_eq_one.mp (by omega : (G.neighborFinset r1 ∩ E (σ0 1)).card = 1) with ⟨x1, hx1⟩
        have hx1m : x1 ∈ G.neighborFinset r1 ∩ E (σ0 1) := by rw [hx1]; simp
        have hr1b1 : G.Adj r1 b1 := by
          have h1 := (Finset.mem_inter.mp hx1m).2; rw [hb1_eq] at h1
          rcases Finset.mem_insert.mp h1 with rfl | h
          · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx1m).1) hr1_not_a1
          · rw [Finset.mem_singleton.mp h] at hx1m; exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx1m).1
        let σ1 : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1).trans σ0
        let a : Fin 3 → V | ⟨0,_⟩ => a1 | ⟨1,_⟩ => a0 | ⟨2,_⟩ => a2
        let b : Fin 3 → V | ⟨0,_⟩ => b1 | ⟨1,_⟩ => b0 | ⟨2,_⟩ => b2
        rcases mkEquiv σ1 a b (fun k => by fin_cases k <;> simp [σ1, Equiv.swap_apply_def, a, b, hb0_eq, hb1_eq, hb2_eq]) with
          ⟨f, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hN0, hN1, hN2, hN3⟩
        have hN10 : G.neighborFinset (f 10) = {f 11, f 4, f 6} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
            · rw [hf10, hf11]; exact h1011
            · rw [hf10, hf4]; exact hr0a1
            · rw [hf10, hf6]; exact hr0a0
          · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [f.injective.eq_iff]
            · simp [f.injective.eq_iff]
        have hN11 : G.neighborFinset (f 11) = {f 10, f 5, f 8} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
            · rw [hf11, hf10]; exact h1011.symm
            · rw [hf11, hf5]; exact hr1b1
            · rw [hf11, hf8]; exact hr1a2
          · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [f.injective.eq_iff]
            · simp [f.injective.eq_iff]
        exact hc8 (case2b_has_c8 G hdeg htf hc4 f hN0 hN1 hN2 hN3 hN10 hN11)
  · -- Case 1: ¬ G.Adj r0 r1 → each of r0, r1 has 3 neighbors in L2 (exactly 1 per E_i)!
    have hr_L2_card : ∀ r ∈ R, (G.neighborFinset r ∩ L2).card = 3 := by
      intro r hr
      have hsub : G.neighborFinset r ⊆ L2 := by
        intro w hw
        rcases Finset.mem_union.mp (hr_sub_LR r hr hw) with h | h
        · exact h
        · exfalso; have hrw := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rw [hR_eq] at hr h; simp only [Finset.mem_insert, Finset.mem_singleton] at hr h
          rcases hr with rfl | rfl <;> rcases h with rfl | rfl
          · exact G.loopless.irrefl _ hrw
          · exact h1011 hrw
          · exact h1011 hrw.symm
          · exact G.loopless.irrefl _ hrw
      rw [Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree, hdeg]
    have hr_each1 : ∀ r ∈ R, ∀ i : Fin 3, (G.neighborFinset r ∩ E i).card = 1 := by
      intro r hr i
      have hs := hr_sum_E r hr; rw [hr_L2_card r hr] at hs
      have h0 := hr_le1 r hr 0; have h1 := hr_le1 r hr 1; have h2 := hr_le1 r hr 2
      fin_cases i
      · change (G.neighborFinset r ∩ E 0).card = 1; omega
      · change (G.neighborFinset r ∩ E 1).card = 1; omega
      · change (G.neighborFinset r ∩ E 2).card = 1; omega
    rcases Finset.card_eq_one.mp (hr_each1 r0 hr0_R 0) with ⟨a0, ha0_eq⟩
    rcases Finset.card_eq_one.mp (hr_each1 r0 hr0_R 1) with ⟨a1, ha1_eq⟩
    rcases Finset.card_eq_one.mp (hr_each1 r0 hr0_R 2) with ⟨a2, ha2_eq⟩
    have ha0_m : a0 ∈ G.neighborFinset r0 ∩ E 0 := by rw [ha0_eq]; simp
    have ha1_m : a1 ∈ G.neighborFinset r0 ∩ E 1 := by rw [ha1_eq]; simp
    have ha2_m : a2 ∈ G.neighborFinset r0 ∩ E 2 := by rw [ha2_eq]; simp
    have hr0a0 : G.Adj r0 a0 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha0_m).1
    have hr0a1 : G.Adj r0 a1 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha1_m).1
    have hr0a2 : G.Adj r0 a2 := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha2_m).1
    rcases hpartner 0 a0 (Finset.mem_inter.mp ha0_m).2 with ⟨b0, hb0_eq⟩
    rcases hpartner 1 a1 (Finset.mem_inter.mp ha1_m).2 with ⟨b1, hb1_eq⟩
    rcases hpartner 2 a2 (Finset.mem_inter.mp ha2_m).2 with ⟨b2, hb2_eq⟩
    have hr1_hit : ∀ (i : Fin 3) (x y : V), E i = {x, y} → G.Adj r1 x ∨ G.Adj r1 y := by
      intro i x y hxy
      rcases Finset.card_eq_one.mp (hr_each1 r1 hr1_R i) with ⟨z, hz⟩
      have hzm : z ∈ G.neighborFinset r1 ∩ E i := by rw [hz]; simp
      have hzE := (Finset.mem_inter.mp hzm).2; rw [hxy] at hzE
      rcases Finset.mem_insert.mp hzE with rfl | h
      · exact Or.inl ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hzm).1)
      · rw [Finset.mem_singleton.mp h] at hzm; exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hzm).1)
    have h10_ne : ∀ (i : Fin 3) (x y : V), x ∈ E i → y ∈ E (i + 1) → x ≠ y := by
      intro i x y hx hy h; subst h
      exact Finset.disjoint_left.mp (hE_disj (by fin_cases i <;> decide)) hx hy
    have hne_a01 : a0 ≠ a1 := fun h => Finset.disjoint_left.mp (hE_disj (by decide)) (Finset.mem_inter.mp ha0_m).2 (h ▸ (Finset.mem_inter.mp ha1_m).2)
    have hne_a02 : a0 ≠ a2 := fun h => Finset.disjoint_left.mp (hE_disj (by decide)) (Finset.mem_inter.mp ha0_m).2 (h ▸ (Finset.mem_inter.mp ha2_m).2)
    have hne_a12 : a1 ≠ a2 := fun h => Finset.disjoint_left.mp (hE_disj (by decide)) (Finset.mem_inter.mp ha1_m).2 (h ▸ (Finset.mem_inter.mp ha2_m).2)
    rcases hr1_hit 0 a0 b0 hb0_eq with hr1a0 | hr1b0 <;>
    rcases hr1_hit 1 a1 b1 hb1_eq with hr1a1 | hr1b1 <;>
    rcases hr1_hit 2 a2 b2 hb2_eq with hr1a2 | hr1b2
    · exact hc4_no_common_pair G hc4 hr01 hne_a01 hr0a0 hr1a0 hr0a1 hr1a1
    · exact hc4_no_common_pair G hc4 hr01 hne_a01 hr0a0 hr1a0 hr0a1 hr1a1
    · exact hc4_no_common_pair G hc4 hr01 hne_a02 hr0a0 hr1a0 hr0a2 hr1a2
    · -- r1 adj a0, b1, b2 → Case 1a directly!
      let a : Fin 3 → V | ⟨0,_⟩ => a0 | ⟨1,_⟩ => a1 | ⟨2,_⟩ => a2
      let b : Fin 3 → V | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2
      rcases mkEquiv (Equiv.refl _) a b (fun k => by fin_cases k <;> assumption) with
        ⟨f, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hN0, hN1, hN2, hN3⟩
      have hN10 : G.neighborFinset (f 10) = {f 4, f 6, f 8} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf10, hf4]; exact hr0a0
          · rw [hf10, hf6]; exact hr0a1
          · rw [hf10, hf8]; exact hr0a2
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      have hN11 : G.neighborFinset (f 11) = {f 4, f 7, f 9} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf11, hf4]; exact hr1a0
          · rw [hf11, hf7]; exact hr1b1
          · rw [hf11, hf9]; exact hr1b2
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      exact hc8 (case1a_has_c8 G hdeg htf hc4 f hN0 hN1 hN2 hN3 hN10 hN11)
    · exact hc4_no_common_pair G hc4 hr01 hne_a12 hr0a1 hr1a1 hr0a2 hr1a2
    · -- r1 adj b0, a1, b2 → swap 0 ↔ 1 → Case 1a!
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let a : Fin 3 → V | ⟨0,_⟩ => a1 | ⟨1,_⟩ => a0 | ⟨2,_⟩ => a2
      let b : Fin 3 → V | ⟨0,_⟩ => b1 | ⟨1,_⟩ => b0 | ⟨2,_⟩ => b2
      rcases mkEquiv σ a b (fun k => by fin_cases k <;> simp [σ, Equiv.swap_apply_def, a, b, hb0_eq, hb1_eq, hb2_eq]) with
        ⟨f, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hN0, hN1, hN2, hN3⟩
      have hN10 : G.neighborFinset (f 10) = {f 4, f 6, f 8} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf10, hf4]; exact hr0a1
          · rw [hf10, hf6]; exact hr0a0
          · rw [hf10, hf8]; exact hr0a2
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      have hN11 : G.neighborFinset (f 11) = {f 4, f 7, f 9} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf11, hf4]; exact hr1a1
          · rw [hf11, hf7]; exact hr1b0
          · rw [hf11, hf9]; exact hr1b2
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      exact hc8 (case1a_has_c8 G hdeg htf hc4 f hN0 hN1 hN2 hN3 hN10 hN11)
    · -- r1 adj b0, b1, a2 → swap 0 ↔ 2 → Case 1a!
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      let a : Fin 3 → V | ⟨0,_⟩ => a2 | ⟨1,_⟩ => a1 | ⟨2,_⟩ => a0
      let b : Fin 3 → V | ⟨0,_⟩ => b2 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b0
      rcases mkEquiv σ a b (fun k => by fin_cases k <;> simp [σ, Equiv.swap_apply_def, a, b, hb0_eq, hb1_eq, hb2_eq]) with
        ⟨f, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hN0, hN1, hN2, hN3⟩
      have hN10 : G.neighborFinset (f 10) = {f 4, f 6, f 8} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf10, hf4]; exact hr0a2
          · rw [hf10, hf6]; exact hr0a1
          · rw [hf10, hf8]; exact hr0a0
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      have hN11 : G.neighborFinset (f 11) = {f 4, f 7, f 9} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf11, hf4]; exact hr1a2
          · rw [hf11, hf7]; exact hr1b1
          · rw [hf11, hf9]; exact hr1b0
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      exact hc8 (case1a_has_c8 G hdeg htf hc4 f hN0 hN1 hN2 hN3 hN10 hN11)
    · -- r1 adj b0, b1, b2 → Case 1b!
      let a : Fin 3 → V | ⟨0,_⟩ => a0 | ⟨1,_⟩ => a1 | ⟨2,_⟩ => a2
      let b : Fin 3 → V | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2
      rcases mkEquiv (Equiv.refl _) a b (fun k => by fin_cases k <;> assumption) with
        ⟨f, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hN0, hN1, hN2, hN3⟩
      have hN10 : G.neighborFinset (f 10) = {f 4, f 6, f 8} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf10, hf4]; exact hr0a0
          · rw [hf10, hf6]; exact hr0a1
          · rw [hf10, hf8]; exact hr0a2
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      have hN11 : G.neighborFinset (f 11) = {f 5, f 7, f 9} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl | rfl
          · rw [hf11, hf5]; exact hr1b0
          · rw [hf11, hf7]; exact hr1b1
          · rw [hf11, hf9]; exact hr1b2
        · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f.injective.eq_iff]
          · simp [f.injective.eq_iff]
      exact hc8 (case1b_has_c8 G hdeg htf hc4 f hN0 hN1 hN2 hN3 hN10 hN11)


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ hge12 hle12 _ _ hdeg _ htf hc4 hc8 _
  exact False.elim (card_ne_twelve_of_cubic_girth5 G (by omega) hdeg htf hc4 hc8)
