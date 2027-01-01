import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1

open SimpleGraph
open scoped Classical

private theorem four_cycle_from_quad
    {V : Type} (G : SimpleGraph V) {u x w y : V}
    (hux : G.Adj u x) (hxw : G.Adj x w) (hwy : G.Adj w y) (hyu : G.Adj y u)
    (huw : u ≠ w) (hxy : x ≠ y) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  have h1 : u ≠ x := G.ne_of_adj hux
  have h2 : u ≠ y := (G.ne_of_adj hyu).symm
  have h3 : x ≠ w := G.ne_of_adj hxw
  have h4 : w ≠ y := G.ne_of_adj hwy
  let p : G.Walk x u :=
    SimpleGraph.Walk.cons hxw
      (SimpleGraph.Walk.cons hwy
        (SimpleGraph.Walk.cons hyu SimpleGraph.Walk.nil))
  refine ⟨u, SimpleGraph.Walk.cons hux p, ?_, rfl⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p, h3, hxy, h1.symm, h4, huw.symm, h2.symm], ?_⟩
  simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, not_or, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> tauto

private theorem card_ge_thirteen_of_bip_T3_c4free
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (T : Finset V) (hgt10 : 10 < Fintype.card V) (hT : T.card = 3)
    (hdeg : ∀ x, G.degree x = if x ∈ T then 2 else 3)
    (hbip : ∃ f : V → Bool, (∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, f x = f y))
    (hc4 : ¬ ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = 4) :
    13 ≤ Fintype.card V := by
  rcases hbip with ⟨f, hf_adj, hf_T⟩
  have hT_nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  rcases hT_nonempty with ⟨t0, ht0⟩
  let A : Finset V := Finset.univ.filter (fun v => f v = f t0)
  let B : Finset V := Finset.univ.filter (fun v => f v ≠ f t0)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact (Finset.mem_filter.mp hvB).2 (Finset.mem_filter.mp hvA).2
  have hAB_union : A ∪ B = Finset.univ := by
    ext v; simp [A, B, em]
  have hAB_card : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ]
  have hT_sub_A : T ⊆ A := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hf_T v hv t0 ht0⟩
  -- Double-count edges between A and B: sum_{a in A} deg(a) = sum_{b in B} deg(b)
  have hA_nbr_B : ∀ a ∈ A, G.neighborFinset a ⊆ B := by
    intro a ha b hb
    have hab : G.Adj a b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
    have hfa : f a = f t0 := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun hfb => hf_adj a b hab (hfa.trans hfb.symm)⟩
  have hB_nbr_A : ∀ b ∈ B, G.neighborFinset b ⊆ A := by
    intro b hb a ha
    have hba : G.Adj b a := (SimpleGraph.mem_neighborFinset _ _ _).mp ha
    have hfb : f b ≠ f t0 := (Finset.mem_filter.mp hb).2
    have hneq : f b ≠ f a := hf_adj b a hba
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    cases h1 : f a <;> cases h2 : f b <;> cases h3 : f t0 <;> simp_all
  have hsum_eq : ∑ a ∈ A, G.degree a = ∑ b ∈ B, G.degree b := by
    have h1 : ∑ a ∈ A, G.degree a = ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1
      ext b
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun hab => ⟨hA_nbr_B a ha ((SimpleGraph.mem_neighborFinset _ _ _).mpr hab), hab⟩, fun h => h.2⟩
    have h2 : ∑ b ∈ B, G.degree b = ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1
      ext a
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun hba => ⟨hB_nbr_A b hb ((SimpleGraph.mem_neighborFinset _ _ _).mpr hba), hba.symm⟩, fun h => h.2.symm⟩
    rw [h1, h2]
  have hsumA : ∑ a ∈ A, G.degree a = 3 * A.card - 3 := by
    have hsplit : ∑ a ∈ A, G.degree a = ∑ a ∈ T, G.degree a + ∑ a ∈ A \ T, G.degree a := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT_sub_A]
    rw [hsplit]
    have h1 : ∑ a ∈ T, G.degree a = 2 * T.card := by
      calc ∑ a ∈ T, G.degree a = ∑ a ∈ T, 2 := Finset.sum_congr rfl (fun a ha => by rw [hdeg a, if_pos ha])
      _ = 2 * T.card := by simp [mul_comm]
    have h2 : ∑ a ∈ A \ T, G.degree a = 3 * (A \ T).card := by
      calc ∑ a ∈ A \ T, G.degree a = ∑ a ∈ A \ T, 3 := Finset.sum_congr rfl (fun a ha => by
            rw [hdeg a, if_neg (Finset.mem_sdiff.mp ha).2])
      _ = 3 * (A \ T).card := by simp [mul_comm]
    have hcard_sdiff : (A \ T).card = A.card - T.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub_A]
    have hT_le_A : T.card ≤ A.card := Finset.card_le_card hT_sub_A
    omega
  have hsumB : ∑ b ∈ B, G.degree b = 3 * B.card := by
    have hB_not_T : ∀ b ∈ B, b ∉ T := fun b hb hbt =>
      Finset.disjoint_left.mp hAB_disj (hT_sub_A hbt) hb
    calc ∑ b ∈ B, G.degree b = ∑ b ∈ B, 3 := Finset.sum_congr rfl (fun b hb => by
          rw [hdeg b, if_neg (hB_not_T b hb)])
    _ = 3 * B.card := by simp [mul_comm]
  have hA_eq_B1 : A.card = B.card + 1 := by
    have hT_le_A : T.card ≤ A.card := Finset.card_le_card hT_sub_A
    omega
  -- Since |V| > 10 and |V| = 2|B| + 1, |A| >= 6 > 3 = |T|, so there is a in A \ T
  have hAsdiff_pos : 0 < (A \ T).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub_A]; omega
  rcases Finset.card_pos.mp hAsdiff_pos with ⟨a0, ha0_sdiff⟩
  have ha0_A : a0 ∈ A := (Finset.mem_sdiff.mp ha0_sdiff).1
  have ha0_not_T : a0 ∉ T := (Finset.mem_sdiff.mp ha0_sdiff).2
  let N : Finset V := G.neighborFinset a0
  let M : V → Finset V := fun b => (G.neighborFinset b).erase a0
  have hN_card : N.card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hdeg a0, if_neg ha0_not_T]
  have hM_card : ∀ b ∈ N, (M b).card = 2 := by
    intro b hb
    have hab : G.Adj a0 b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
    have hb_B : b ∈ B := hA_nbr_B a0 ha0_A hb
    have hb_not_T : b ∉ T := fun hbt => Finset.disjoint_left.mp hAB_disj (hT_sub_A hbt) hb_B
    have ha0_mem : a0 ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset _ _ _).mpr hab.symm
    rw [Finset.card_erase_of_mem ha0_mem, G.card_neighborFinset_eq_degree, hdeg b, if_neg hb_not_T]
  have hM_disj : (N : Set V).PairwiseDisjoint M := by
    intro b1 hb1 b2 hb2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxa0 : x ≠ a0 := (Finset.mem_erase.mp hx1).1
    have hab1 : G.Adj a0 b1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hb1
    have hab2 : G.Adj a0 b2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hb2
    have hb1x : G.Adj b1 x := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hx1).2
    have hb2x : G.Adj b2 x := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hx2).2
    exact hc4 (four_cycle_from_quad G hab1 hb1x hb2x.symm hab2.symm hxa0.symm hne)
  have hsub_A : insert a0 (N.biUnion M) ⊆ A := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvU
    · exact ha0_A
    · rcases Finset.mem_biUnion.mp hvU with ⟨b, hbN, hvb⟩
      exact hB_nbr_A b (hA_nbr_B a0 ha0_A hbN) (Finset.mem_erase.mp hvb).2
  have ha0_not_U : a0 ∉ N.biUnion M := by
    intro h
    rcases Finset.mem_biUnion.mp h with ⟨b, _, hmem⟩
    exact (Finset.mem_erase.mp hmem).1 rfl
  have h7_le_A : 7 ≤ A.card := by
    have hle := Finset.card_le_card hsub_A
    rw [Finset.card_insert_of_notMem ha0_not_U, Finset.card_biUnion hM_disj] at hle
    have hsumM : ∑ b ∈ N, (M b).card = 6 := by
      calc ∑ b ∈ N, (M b).card = ∑ b ∈ N, 2 := Finset.sum_congr rfl hM_card
      _ = 2 * N.card := by simp [mul_comm]
      _ = 6 := by omega
    omega
  omega


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ _ T hgt10 hle12 hT hdeg _ hbip hc4 _
  have h13 := card_ge_thirteen_of_bip_T3_c4free G T hgt10 hT hdeg hbip hc4
  omega
