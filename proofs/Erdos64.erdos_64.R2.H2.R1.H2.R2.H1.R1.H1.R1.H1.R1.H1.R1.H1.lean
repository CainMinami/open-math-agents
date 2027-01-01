import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical

private lemma copy_c8 {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0) :
    cycleGraph 8 ⊑ G := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at hnd
  rcases hnd with ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
    ⟨h12, h13, h14, h15, h16, h17⟩, ⟨h23, h24, h25, h26, h27⟩,
    ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
  let f : Fin 8 → V := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [cycleGraph, f] at hij ⊢
  all_goals first
    | exact absurd hij (by decide)
    | exact e01 | exact e01.symm
    | exact e12 | exact e12.symm
    | exact e23 | exact e23.symm
    | exact e34 | exact e34.symm
    | exact e45 | exact e45.symm
    | exact e56 | exact e56.symm
    | exact e67 | exact e67.symm
    | exact e70 | exact e70.symm

private lemma sum_inter_comm_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) :
    ∑ x ∈ X, (G.neighborFinset x ∩ Y).card = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  have h1 : ∀ x, (G.neighborFinset x ∩ Y).card = ∑ y ∈ Y, if G.Adj x y then 1 else 0 := by
    intro x
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext y; simp [mem_neighborFinset, and_comm]
  have h2 : ∀ y, (G.neighborFinset y ∩ X).card = ∑ x ∈ X, if G.Adj x y then 1 else 0 := by
    intro y
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext x; simp [mem_neighborFinset, adj_comm, and_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

private lemma ext_neighbor_tri {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v w : Fin n} (hdu : G.degree u = 3) (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    ∃ a : Fin n, G.Adj u a ∧ a ≠ u ∧ a ≠ v ∧ a ≠ w ∧ G.neighborFinset u = {v, w, a} := by
  have hv : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
  have hw : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr huw
  have hsub : ({v, w} : Finset (Fin n)) ⊆ G.neighborFinset u := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hdiff : (G.neighborFinset u \ {v, w}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hdu,
      Finset.card_pair hvw]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff
  have ha_mem : a ∈ G.neighborFinset u \ {v, w} := by rw [ha]; simp
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at ha_mem
  refine ⟨a, ha_mem.1, (G.ne_of_adj ha_mem.1).symm, ha_mem.2.1, ha_mem.2.2, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxw : x ∈ ({v, w} : Finset (Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxw ⊢; tauto
    · have : x ∈ G.neighborFinset u \ {v, w} := Finset.mem_sdiff.mpr ⟨hx, hxw⟩
      rw [ha, Finset.mem_singleton] at this; simp [this]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv
    · exact hw
    · exact (mem_neighborFinset G u x).mpr ha_mem.1

private lemma high_deg_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hV4ind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {v : Fin n} (hdv : 4 ≤ G.degree v) :
    let N := G.neighborFinset v
    let ext := fun u => G.neighborFinset u \ insert v N
    (∀ u ∈ N, G.degree u = 3) ∧
    (∀ u ∈ N, (G.neighborFinset u ∩ N).card ≤ 1) ∧
    (∀ u ∈ N, 1 ≤ (ext u).card) ∧
    ((N : Set (Fin n)).PairwiseDisjoint ext) ∧
    Disjoint (insert v N) (N.biUnion ext) ∧
    2 * G.degree v + 1 ≤ n := by
  intro N ext
  have hN3 : ∀ u ∈ N, G.degree u = 3 := by
    intro u hu
    have huv : G.Adj v u := (mem_neighborFinset G v u).mp hu
    rcases hV4ind huv with h | h
    · omega
    · exact h
  have hN_in : ∀ u ∈ N, (G.neighborFinset u ∩ N).card ≤ 1 := by
    intro u hu
    have huv : u ≠ v := (G.ne_of_adj ((mem_neighborFinset G v u).mp hu)).symm
    exact hc4 u v huv
  have hExt_ge1 : ∀ u ∈ N, 1 ≤ (ext u).card := by
    intro u hu
    have huv : G.Adj v u := (mem_neighborFinset G v u).mp hu
    have hv_in : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv.symm
    have hsplit : G.neighborFinset u ∩ insert v N = insert v (G.neighborFinset u ∩ N) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, rfl | hxN⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxN⟩
      · rintro (rfl | ⟨hx, hxN⟩)
        · exact ⟨hv_in, Or.inl rfl⟩
        · exact ⟨hx, Or.inr hxN⟩
    have hv_not : v ∉ G.neighborFinset u ∩ N := by
      intro h; exact G.ne_of_adj ((mem_neighborFinset G v v).mp (Finset.mem_inter.mp h).2) rfl
    have hcard_inter : (G.neighborFinset u ∩ insert v N).card ≤ 2 := by
      rw [hsplit, Finset.card_insert_of_notMem hv_not]
      have := hN_in u hu; omega
    have hdiff : (ext u).card = (G.neighborFinset u).card - (insert v N ∩ G.neighborFinset u).card :=
      Finset.card_sdiff
    rw [Finset.inter_comm] at hdiff
    rw [hdiff, card_neighborFinset_eq_degree, hN3 u hu]
    omega
  have hExt_disj : (N : Set (Fin n)).PairwiseDisjoint ext := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, not_or] at hw1 hw2
    have h1 : G.Adj v u1 := (mem_neighborFinset G v u1).mp hu1
    have h2 : G.Adj v u2 := (mem_neighborFinset G v u2).mp hu2
    have hsub : ({v, w} : Finset (Fin n)) ⊆ G.neighborFinset u1 ∩ G.neighborFinset u2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_inter, mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨h1.symm, h2.symm⟩
      · exact ⟨hw1.1, hw2.1⟩
    have h2c : 2 ≤ (G.neighborFinset u1 ∩ G.neighborFinset u2).card := by
      simpa [Finset.card_pair (Ne.symm hw1.2.1)] using Finset.card_le_card hsub
    have := hc4 u1 u2 hne
    omega
  have hDisj_biU : Disjoint (insert v N) (N.biUnion ext) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_biUnion] at hx2
    rcases hx2 with ⟨u, _, hxu⟩
    exact (Finset.mem_sdiff.mp hxu).2 hx1
  have hcard_union : ((insert v N) ∪ N.biUnion ext).card ≤ n := by
    calc ((insert v N) ∪ N.biUnion ext).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_univ _
      _ = n := by simp
  have hv_notN : v ∉ N := fun h => G.ne_of_adj ((mem_neighborFinset G v v).mp h) rfl
  have hcard_ins : (insert v N).card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem hv_notN, card_neighborFinset_eq_degree]
  have hcard_biU : G.degree v ≤ (N.biUnion ext).card := by
    rw [Finset.card_biUnion hExt_disj]
    calc G.degree v = N.card := (card_neighborFinset_eq_degree G v).symm
      _ = ∑ _u ∈ N, 1 := by simp
      _ ≤ ∑ u ∈ N, (ext u).card := Finset.sum_le_sum hExt_ge1
  rw [Finset.card_union_of_disjoint hDisj_biU, hcard_ins] at hcard_union
  exact ⟨hN3, hN_in, hExt_ge1, hExt_disj, hDisj_biU, by omega⟩

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hle10 G _ _hconn hge9 hmindeg hV3_gt hV4ind _ _ hc4 hc8 _ _ _ _ htri
  exfalso
  rcases htri with ⟨t0, t1, t2, ht01, ht12, ht20, hdt0, hdt1, hdt2, x0, hx0_not, hdx0, hx0_adj, _⟩
  -- WLOG permute so t0 is adjacent to x0
  have htri_norm : ∃ a b c x : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3 ∧ G.degree x = 3 ∧
      x ∉ ({a, b, c} : Finset (Fin n)) ∧ G.Adj a x := by
    rcases hx0_adj with ⟨u, hu, hux⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu
    · rw [hu] at hux; exact ⟨t0, t1, t2, x0, ht01, ht12, ht20, hdt0, hdt1, hdt2, hdx0, hx0_not, hux⟩
    · rw [hu] at hux; refine ⟨t1, t2, t0, x0, ht12, ht20, ht01, hdt1, hdt2, hdt0, hdx0, ?_, hux⟩
      intro h; apply hx0_not; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto
    · rw [hu] at hux; refine ⟨t2, t0, t1, x0, ht20, ht01, ht12, hdt2, hdt0, hdt1, hdx0, ?_, hux⟩
      intro h; apply hx0_not; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto
  rcases htri_norm with ⟨a, b, c, x, hab, hbc, hca, hda, hdb, hdc, hdx, hx_not, hax⟩
  have h_ab : a ≠ b := G.ne_of_adj hab
  have h_bc : b ≠ c := G.ne_of_adj hbc
  have h_ca : c ≠ a := G.ne_of_adj hca
  have h_xa : x ≠ a := (G.ne_of_adj hax).symm
  have h_xb : x ≠ b := fun h => hx_not (by simp [h])
  have h_xc : x ≠ c := fun h => hx_not (by simp [h])
  have hNa : G.neighborFinset a = {b, c, x} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact hab
      · exact hca.symm
      · exact hax
    · rw [card_neighborFinset_eq_degree, hda,
        Finset.card_insert_of_notMem (by simp [h_bc, h_xb.symm]),
        Finset.card_insert_of_notMem (by simp [h_xc.symm]), Finset.card_singleton]
  -- Partition Fin n into V3 and V4; every v in V4 has degree 4 (since 2*deg(v)+1 <= n <= 10)
  let V3 : Finset (Fin n) := univ.filter (fun v => G.degree v = 3)
  let V4 : Finset (Fin n) := univ.filter (fun v => 4 ≤ G.degree v)
  have hV4_deg4 : ∀ v ∈ V4, G.degree v = 4 := by
    intro v hv
    have h4 : 4 ≤ G.degree v := (Finset.mem_filter.mp hv).2
    have hbd := (high_deg_bound G hV4ind hc4 h4).2.2.2.2.2
    omega
  have hdisj34 : Disjoint V3 V4 := by
    rw [Finset.disjoint_left]; intro v h3 h4
    have := (Finset.mem_filter.mp h3).2; have := (Finset.mem_filter.mp h4).2; omega
  have hunion34 : V3 ∪ V4 = Finset.univ := by
    ext v; simp only [V3, V4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hm : 3 ≤ G.degree v := le_trans hmindeg (G.minDegree_le_degree v)
    omega
  have hcard34 : V3.card + V4.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj34, hunion34, Finset.card_univ, Fintype.card_fin]
  -- Handshaking: 3 * |V3| + 4 * |V4| = 2 * |E|, so |V3| is even!
  have hV3_even : Even V3.card := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsplit : ∑ v : Fin n, G.degree v = ∑ v ∈ V3, G.degree v + ∑ v ∈ V4, G.degree v := by
      rw [← Finset.sum_union hdisj34, hunion34]
    have hs3 : ∑ v ∈ V3, G.degree v = 3 * V3.card := by
      calc ∑ v ∈ V3, G.degree v = ∑ _v ∈ V3, 3 :=
            Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
        _ = 3 * V3.card := by simp [mul_comm]
    have hs4 : ∑ v ∈ V4, G.degree v = 4 * V4.card := by
      calc ∑ v ∈ V4, G.degree v = ∑ _v ∈ V4, 4 :=
            Finset.sum_congr rfl (fun v hv => hV4_deg4 v hv)
        _ = 4 * V4.card := by simp [mul_comm]
    rw [hsplit, hs3, hs4] at hsum
    exact ⟨G.edgeFinset.card - V3.card - 2 * V4.card, by omega⟩
  -- Since 9 <= n <= 10, 2*n < 3*|V3|, and |V3| even:
  -- Only 3 possibilities: (n=9, |V3|=8, |V4|=1), (n=10, |V3|=8, |V4|=2), (n=10, |V3|=10, |V4|=0)
  rcases hV3_even with ⟨k3, hk3⟩
  have hV3_gt' : 2 * n < 3 * V3.card := hV3_gt
  have hcases : (n = 9 ∧ V3.card = 8 ∧ V4.card = 1) ∨
      (n = 10 ∧ V3.card = 8 ∧ V4.card = 2) ∨
      (n = 10 ∧ V3.card = 10 ∧ V4.card = 0) := by
    omega
  rcases hcases with ⟨hn9, hV3_8, hV4_1⟩ | ⟨hn10, hV3_8, hV4_2⟩ | ⟨hn10, hV3_10, hV4_0⟩
  · -- Case 1: n = 9, |V3| = 8, |V4| = 1
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hV4_1
    have hv4 : v ∈ V4 := by rw [hv_eq]; simp
    have hdv4 : G.degree v = 4 := hV4_deg4 v hv4
    have hbd := high_deg_bound G hV4ind hc4 (by omega : 4 ≤ G.degree v)
    rcases hbd with ⟨hN3, hN_in, hExt_ge1, hExt_disj, hDisj_biU, _⟩
    let N := G.neighborFinset v
    let ext : Fin n → Finset (Fin n) := fun u => G.neighborFinset u \ insert v N
    have hN_card : N.card = 4 := by rw [card_neighborFinset_eq_degree, hdv4]
    have hv_notN : v ∉ N := fun h => G.ne_of_adj ((mem_neighborFinset G v v).mp h) rfl
    have hins_card : (insert v N).card = 5 := by
      rw [Finset.card_insert_of_notMem hv_notN, hN_card]
    have hbiU_le4 : (N.biUnion ext).card ≤ 4 := by
      have hu : ((insert v N) ∪ N.biUnion ext).card ≤ 9 := by
        calc ((insert v N) ∪ N.biUnion ext).card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_univ _
          _ = 9 := by simp [hn9]
      have hdisj' : Disjoint (insert v N) (N.biUnion ext) := hDisj_biU
      rw [Finset.card_union_of_disjoint hdisj', hins_card] at hu
      omega
    have hExt_eq1 : ∀ u ∈ N, (ext u).card = 1 := by
      intro u hu
      have hsum : ∑ w ∈ N, (ext w).card ≤ 4 := by
        rw [← Finset.card_biUnion hExt_disj]; exact hbiU_le4
      have hrest : 3 ≤ ∑ w ∈ N.erase u, (ext w).card := by
        calc 3 = (N.erase u).card := by rw [Finset.card_erase_of_mem hu, hN_card]
          _ = ∑ _w ∈ N.erase u, 1 := by simp
          _ ≤ ∑ w ∈ N.erase u, (ext w).card :=
              Finset.sum_le_sum (fun w hw => hExt_ge1 w (Finset.mem_of_mem_erase hw))
      have hsplit : ∑ w ∈ N, (ext w).card = (ext u).card + ∑ w ∈ N.erase u, (ext w).card :=
        (Finset.add_sum_erase N (fun w => (ext w).card) hu).symm
      have hge : 1 ≤ (ext u).card := hExt_ge1 u hu
      omega
    have hN_in_eq1 : ∀ u ∈ N, (G.neighborFinset u ∩ N).card = 1 := by
      intro u hu
      have huv : G.Adj v u := (mem_neighborFinset G v u).mp hu
      have hv_in : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv.symm
      have hsplit : G.neighborFinset u ∩ insert v N = insert v (G.neighborFinset u ∩ N) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hz, rfl | hzN⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hz, hzN⟩
        · rintro (rfl | ⟨hz, hzN⟩)
          · exact ⟨hv_in, Or.inl rfl⟩
          · exact ⟨hz, Or.inr hzN⟩
      have hv_not : v ∉ G.neighborFinset u ∩ N := by
        intro h; exact G.ne_of_adj ((mem_neighborFinset G v v).mp (Finset.mem_inter.mp h).2) rfl
      have hdiff : (ext u).card = (G.neighborFinset u).card - (insert v N ∩ G.neighborFinset u).card :=
        Finset.card_sdiff
      rw [Finset.inter_comm, hsplit, Finset.card_insert_of_notMem hv_not,
        card_neighborFinset_eq_degree, hN3 u hu, hExt_eq1 u hu] at hdiff
      have hle := hN_in u hu
      omega
    have hbiU_eq : N.biUnion ext = Finset.univ \ insert v N := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ z, fun h => Finset.disjoint_left.mp hDisj_biU h hz⟩
      · have hcard_lhs : (Finset.univ \ insert v N).card = 4 := by
          have hcard_u : (Finset.univ : Finset (Fin n)).card = 9 := by simp [hn9]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), hcard_u, hins_card]
        have hdisj_e : (N : Set (Fin n)).PairwiseDisjoint ext := hExt_disj
        have hcard_rhs : (N.biUnion ext).card = 4 := by
          rw [Finset.card_biUnion hdisj_e]
          calc ∑ u ∈ N, (ext u).card = ∑ _u ∈ N, 1 := Finset.sum_congr rfl hExt_eq1
            _ = 4 := by simp [hN_card]
        omega
    -- a, b, c are not v (deg 3 != 4)
    have hva : a ≠ v := fun h => by rw [h] at hda; omega
    have hvb : b ≠ v := fun h => by rw [h] at hdb; omega
    have hvc : c ≠ v := fun h => by rw [h] at hdc; omega
    -- a is not in N (since N(a) = {b, c, x} and v not in {b, c, x})
    have ha_notN : a ∉ N := by
      intro haN
      have hav : v ∈ G.neighborFinset a := (mem_neighborFinset G a v).mpr ((mem_neighborFinset G v a).mp haN).symm
      rw [hNa] at hav; simp only [Finset.mem_insert, Finset.mem_singleton] at hav
      rcases hav with rfl | rfl | rfl <;> omega
    -- b and c are not in N!
    have hb_notN : b ∉ N := by
      intro hbN
      obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by rw [hN_in_eq1 b hbN]; omega : 0 < (G.neighborFinset b ∩ N).card)
      rw [Finset.mem_inter, mem_neighborFinset] at hu2
      have hvb_adj : G.Adj b v := ((mem_neighborFinset G v b).mp hbN).symm
      have hNb : G.neighborFinset b = {v, a, c} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact hvb_adj
          · exact hab.symm
          · exact hbc
        · rw [card_neighborFinset_eq_degree, hdb,
            Finset.card_insert_of_notMem (by simp [hva.symm, hvc.symm]),
            Finset.card_insert_of_notMem (by simp [h_ca.symm]), Finset.card_singleton]
      have hu2_in : u2 ∈ G.neighborFinset b := (mem_neighborFinset G b u2).mpr hu2.1
      rw [hNb] at hu2_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_in
      rcases hu2_in with hu2v | hu2a | hu2c
      · rw [hu2v] at hu2; exact hv_notN hu2.2
      · rw [hu2a] at hu2; exact ha_notN hu2.2
      · rw [hu2c] at hu2
        have hsub : ({v, a} : Finset (Fin n)) ⊆ G.neighborFinset b ∩ G.neighborFinset c := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_inter, mem_neighborFinset]
          rcases hz with hz | hz
          · rw [hz]; exact ⟨hvb_adj, ((mem_neighborFinset G v c).mp hu2.2).symm⟩
          · rw [hz]; exact ⟨hab.symm, hca⟩
        have h2c : 2 ≤ (G.neighborFinset b ∩ G.neighborFinset c).card := by
          simpa [Finset.card_pair hva.symm] using Finset.card_le_card hsub
        have := hc4 b c h_bc; omega
    have hc_notN : c ∉ N := by
      intro hcN
      obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by rw [hN_in_eq1 c hcN]; omega : 0 < (G.neighborFinset c ∩ N).card)
      rw [Finset.mem_inter, mem_neighborFinset] at hu2
      have hvc_adj : G.Adj c v := ((mem_neighborFinset G v c).mp hcN).symm
      have hNc : G.neighborFinset c = {v, a, b} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact hvc_adj
          · exact hca
          · exact hbc.symm
        · rw [card_neighborFinset_eq_degree, hdc,
            Finset.card_insert_of_notMem (by simp [hva.symm, hvb.symm]),
            Finset.card_insert_of_notMem (by simp [h_ab]), Finset.card_singleton]
      have hu2_in : u2 ∈ G.neighborFinset c := (mem_neighborFinset G c u2).mpr hu2.1
      rw [hNc] at hu2_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_in
      rcases hu2_in with rfl | rfl | rfl
      · exact hv_notN hu2.2
      · exact ha_notN hu2.2
      · exact hb_notN hu2.2
    -- Since a, b, c ∉ insert v N, each lies in ext(u) for some u ∈ N!
    have hmem_biU : ∀ z, z ≠ v → z ∉ N → ∃ u ∈ N, z ∈ ext u := by
      intro z hzv hzN
      have : z ∈ N.biUnion ext := by
        rw [hbiU_eq, Finset.mem_sdiff]; exact ⟨Finset.mem_univ z, by simp [hzv, hzN]⟩
      exact Finset.mem_biUnion.mp this
    obtain ⟨ux, huxN, ha_ext⟩ := hmem_biU a hva ha_notN
    have hux_eq_x : ux = x := by
      have h1 : ux ∈ G.neighborFinset a := (mem_neighborFinset G a ux).mpr ((mem_neighborFinset G ux a).mp (Finset.mem_sdiff.mp ha_ext).1).symm
      rw [hNa] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact absurd huxN hb_notN
      · exact absurd huxN hc_notN
      · rfl
    rw [hux_eq_x] at huxN ha_ext
    obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by rw [hN_in_eq1 x huxN]; omega : 0 < (G.neighborFinset x ∩ N).card)
    rw [Finset.mem_inter, mem_neighborFinset] at hu2
    have hx_u2 : x ≠ u2 := G.ne_of_adj hu2.1
    obtain ⟨ub, hubN, hb_ext⟩ := hmem_biU b hvb hb_notN
    obtain ⟨uc, hucN, hc_ext⟩ := hmem_biU c hvc hc_notN
    have hub_b : G.Adj ub b := (mem_neighborFinset G ub b).mp (Finset.mem_sdiff.mp hb_ext).1
    have huc_c : G.Adj uc c := (mem_neighborFinset G uc c).mp (Finset.mem_sdiff.mp hc_ext).1
    have hub_ne_uc : ub ≠ uc := by
      intro h; subst h
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hExt_eq1 ub hubN)
      have hb1 : b = w := Finset.mem_singleton.mp (hw ▸ hb_ext)
      have hc1 : c = w := Finset.mem_singleton.mp (hw ▸ hc_ext)
      exact h_bc (hb1.trans hc1.symm)
    have hub_ne_x : ub ≠ x := by
      intro h; subst h
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hExt_eq1 ub hubN)
      have hb1 : b = w := Finset.mem_singleton.mp (hw ▸ hb_ext)
      have ha1 : a = w := Finset.mem_singleton.mp (hw ▸ ha_ext)
      exact h_ab (ha1.trans hb1.symm)
    have huc_ne_x : uc ≠ x := by
      intro h; subst h
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hExt_eq1 uc hucN)
      have hc1 : c = w := Finset.mem_singleton.mp (hw ▸ hc_ext)
      have ha1 : a = w := Finset.mem_singleton.mp (hw ▸ ha_ext)
      exact h_ca (hc1.trans ha1.symm)
    have hub_ne_u2 : ub ≠ u2 := by
      intro h; subst h
      have hsub : ({a, ub} : Finset (Fin n)) ⊆ G.neighborFinset x ∩ G.neighborFinset b := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_inter, mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact ⟨hax.symm, hab.symm⟩
        · exact ⟨hu2.1, hub_b.symm⟩
      have h2c : 2 ≤ (G.neighborFinset x ∩ G.neighborFinset b).card := by
        have ha_ub : a ≠ ub := fun h => ha_notN (h ▸ hubN)
        simpa [Finset.card_pair ha_ub] using Finset.card_le_card hsub
      have := hc4 x b h_xb; omega
    have huc_ne_u2 : uc ≠ u2 := by
      intro h; subst h
      have hsub : ({a, uc} : Finset (Fin n)) ⊆ G.neighborFinset x ∩ G.neighborFinset c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_inter, mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact ⟨hax.symm, hca⟩
        · exact ⟨hu2.1, huc_c.symm⟩
      have h2c : 2 ≤ (G.neighborFinset x ∩ G.neighborFinset c).card := by
        have ha_uc : a ≠ uc := fun h => ha_notN (h ▸ hucN)
        simpa [Finset.card_pair ha_uc] using Finset.card_le_card hsub
      have := hc4 x c h_xc; omega
    have hNeq : N = {x, u2, ub, uc} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact huxN
        · exact hu2.2
        · exact hubN
        · exact hucN
      · rw [hN_card,
          Finset.card_insert_of_notMem (by simp [hx_u2, hub_ne_x.symm, huc_ne_x.symm]),
          Finset.card_insert_of_notMem (by simp [hub_ne_u2.symm, huc_ne_u2.symm]),
          Finset.card_insert_of_notMem (by simp [hub_ne_uc]),
          Finset.card_singleton]
    obtain ⟨wb, hwb⟩ := Finset.card_pos.mp (by rw [hN_in_eq1 ub hubN]; omega : 0 < (G.neighborFinset ub ∩ N).card)
    rw [Finset.mem_inter, mem_neighborFinset] at hwb
    have hwb_in : wb ∈ N := hwb.2
    rw [hNeq] at hwb_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hwb_in
    rcases hwb_in with hw_x | hw_u2 | hw_ub | hw_uc
    · rw [hw_x] at hwb
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hN_in_eq1 x huxN)
      have h1 : u2 = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G x u2).mpr hu2.1, hu2.2⟩)
      have h2 : ub = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G x ub).mpr hwb.1.symm, hubN⟩)
      exact hub_ne_u2 (h2.trans h1.symm)
    · rw [hw_u2] at hwb
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hN_in_eq1 u2 hu2.2)
      have h1 : x = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G u2 x).mpr hu2.1.symm, huxN⟩)
      have h2 : ub = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G u2 ub).mpr hwb.1.symm, hubN⟩)
      exact hub_ne_x (h2.trans h1.symm)
    · rw [hw_ub] at hwb; exact G.ne_of_adj hwb.1 rfl
    · rw [hw_uc] at hwb
      have hb_uc : b ≠ uc := fun h => hb_notN (h ▸ hucN)
      have hub_c : ub ≠ c := fun h => hc_notN (h ▸ hubN)
      have hsub : ({ub, c} : Finset (Fin n)) ⊆ G.neighborFinset b ∩ G.neighborFinset uc := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_inter, mem_neighborFinset]
        rcases hz with hz | hz
        · rw [hz]; exact ⟨hub_b.symm, hwb.1.symm⟩
        · rw [hz]; exact ⟨hbc, huc_c⟩
      have h2c : 2 ≤ (G.neighborFinset b ∩ G.neighborFinset uc).card := by
        simpa [Finset.card_pair hub_c] using Finset.card_le_card hsub
      have := hc4 b uc hb_uc; omega
  · -- Case 2: n = 10, |V3| = 8, |V4| = 2 (3-line pigeonhole!)
    obtain ⟨v1, v2, hv12, hV4_eq⟩ := Finset.card_eq_two.mp hV4_2
    have hv1 : v1 ∈ V4 := by rw [hV4_eq]; simp
    have hv2 : v2 ∈ V4 := by rw [hV4_eq]; simp
    have hd1 : G.degree v1 = 4 := hV4_deg4 v1 hv1
    have hd2 : G.degree v2 = 4 := hV4_deg4 v2 hv2
    let N1 := G.neighborFinset v1
    let N2 := G.neighborFinset v2
    have hN1_sub : N1 ⊆ V3 := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (high_deg_bound G hV4ind hc4 (by omega : 4 ≤ G.degree v1)).1 u hu⟩
    have hN2_sub : N2 ⊆ V3 := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (high_deg_bound G hV4ind hc4 (by omega : 4 ≤ G.degree v2)).1 u hu⟩
    have hU_ge7 : 7 ≤ (N1 ∪ N2).card := by
      have hi : (N1 ∩ N2).card ≤ 1 := hc4 v1 v2 hv12
      have hu := Finset.card_union_add_card_inter N1 N2
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hd1, hd2] at hu
      omega
    -- a ∉ N1 ∪ N2, and each of N1, N2 hits ≤ 1 of {b, c, x}, so |N1 ∪ N2| ≤ |V3| - 2 = 6!
    have ha_not1 : a ∉ N1 := by
      intro h; have : v1 ∈ G.neighborFinset a := (mem_neighborFinset G a v1).mpr ((mem_neighborFinset G v1 a).mp h).symm
      rw [hNa] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> omega
    have ha_not2 : a ∉ N2 := by
      intro h; have : v2 ∈ G.neighborFinset a := (mem_neighborFinset G a v2).mpr ((mem_neighborFinset G v2 a).mp h).symm
      rw [hNa] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> omega
    have h1_le1 : (N1 ∩ G.neighborFinset a).card ≤ 1 := hc4 v1 a (fun h => by rw [h] at hd1; omega)
    have h2_le1 : (N2 ∩ G.neighborFinset a).card ≤ 1 := hc4 v2 a (fun h => by rw [h] at hd2; omega)
    have hU_inter_le2 : ((N1 ∪ N2) ∩ G.neighborFinset a).card ≤ 2 := by
      rw [Finset.union_inter_distrib_right]
      calc (N1 ∩ G.neighborFinset a ∪ N2 ∩ G.neighborFinset a).card
          ≤ (N1 ∩ G.neighborFinset a).card + (N2 ∩ G.neighborFinset a).card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    have hnot_all : ¬ (G.neighborFinset a ⊆ N1 ∪ N2) := by
      intro hsub
      have : (G.neighborFinset a).card ≤ ((N1 ∪ N2) ∩ G.neighborFinset a).card := by
        rw [Finset.inter_eq_right.mpr hsub]
      rw [card_neighborFinset_eq_degree, hda] at this; omega
    rw [Finset.not_subset] at hnot_all
    rcases hnot_all with ⟨w, hw_Na, hw_notU⟩
    have hw_V3 : w ∈ V3 := by
      rw [hNa] at hw_Na; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_Na
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      rcases hw_Na with rfl | rfl | rfl <;> assumption
    have ha_V3 : a ∈ V3 := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hda⟩
    have hwa : w ≠ a := (G.ne_of_adj ((mem_neighborFinset G a w).mp hw_Na)).symm
    have hU_sub : N1 ∪ N2 ⊆ V3 \ {a, w} := by
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨Finset.union_subset hN1_sub hN2_sub hz, ?_, ?_⟩
      · rintro rfl; exact (Finset.mem_union.mp hz).elim ha_not1 ha_not2
      · rintro rfl; exact hw_notU hz
    have hsub_aw : ({a, w} : Finset (Fin n)) ⊆ V3 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hU_le6 : (N1 ∪ N2).card ≤ 6 := by
      calc (N1 ∪ N2).card ≤ (V3 \ {a, w}).card := Finset.card_le_card hU_sub
        _ = V3.card - ({a, w} : Finset (Fin n)).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_aw]
        _ = 6 := by rw [hV3_8, Finset.card_pair hwa.symm]
    omega
  · -- Case 3: n = 10, |V3| = 10, |V4| = 0 (3-regular on 10 vertices with triangle {a, b, c})
    have hreg : ∀ v : Fin n, G.degree v = 3 := by
      intro v
      have hV3_univ : V3 = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, Fintype.card_fin]; omega
      have : v ∈ V3 := hV3_univ ▸ Finset.mem_univ v
      exact (Finset.mem_filter.mp this).2
    obtain ⟨a0, hta0, ha0t0, ha0t1, ha0t2, hNt0⟩ := ext_neighbor_tri G (hreg a) hab hca.symm h_bc
    obtain ⟨a1, hta1, ha1t1, ha1t0, ha1t2, hNt1⟩ := ext_neighbor_tri G (hreg b) hab.symm hbc h_ca.symm
    obtain ⟨a2, hta2, ha2t2, ha2t0, ha2t1, hNt2⟩ := ext_neighbor_tri G (hreg c) hca hbc.symm h_ab
    have hc4_rel : ∀ u y w z, G.Adj u y → G.Adj y w → G.Adj w z → G.Adj z u → u = w ∨ y = z := by
      intro u y w z huy hyw hwz hzu
      by_contra h; rcases not_or.mp h with ⟨h1, h2⟩
      have hsub : ({y, z} : Finset (Fin n)) ⊆ G.neighborFinset u ∩ G.neighborFinset w := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        simp only [Finset.mem_inter, mem_neighborFinset]
        rcases hq with rfl | rfl
        · exact ⟨huy, hyw.symm⟩
        · exact ⟨hzu.symm, hwz⟩
      have h2c : 2 ≤ (G.neighborFinset u ∩ G.neighborFinset w).card := by
        simpa [Finset.card_pair h2] using Finset.card_le_card hsub
      have := hc4 u w h1; omega
    have ha01 : a0 ≠ a1 := by
      intro h; subst h
      rcases hc4_rel a a0 b c hta0 hta1.symm hbc hca with h | h
      · exact h_ab h
      · exact ha0t2 h
    have ha02 : a0 ≠ a2 := by
      intro h; subst h
      rcases hc4_rel a a0 c b hta0 hta2.symm hbc.symm hab.symm with h | h
      · exact h_ca.symm h
      · exact ha0t1 h
    have ha12 : a1 ≠ a2 := by
      intro h; subst h
      rcases hc4_rel b a1 c a hta1 hta2.symm hca hab with h | h
      · exact h_bc h
      · exact ha1t0 h
    have hna01 : ¬ G.Adj a0 a1 := by
      intro h; rcases hc4_rel a a0 a1 b hta0 h hta1.symm hab.symm with h1 | h2
      · exact ha1t0.symm h1
      · exact ha0t1 h2
    have hna02 : ¬ G.Adj a0 a2 := by
      intro h; rcases hc4_rel a a0 a2 c hta0 h hta2.symm hca with h1 | h2
      · exact ha2t0.symm h1
      · exact ha0t2 h2
    have hna12 : ¬ G.Adj a1 a2 := by
      intro h; rcases hc4_rel b a1 a2 c hta1 h hta2.symm hbc.symm with h1 | h2
      · exact ha2t1.symm h1
      · exact ha1t2 h2
    let A : Finset (Fin n) := {a0, a1, a2}
    let K : Finset (Fin n) := {a, b, c, a0, a1, a2}
    let R : Finset (Fin n) := Finset.univ \ K
    have hKcard : K.card = 6 := by
      dsimp [K]
      rw [Finset.card_insert_of_notMem (by simp [h_ab, h_ca.symm, ha0t0.symm, ha1t0.symm, ha2t0.symm]),
        Finset.card_insert_of_notMem (by simp [h_bc, ha0t1.symm, ha1t1.symm, ha2t1.symm]),
        Finset.card_insert_of_notMem (by simp [ha0t2.symm, ha1t2.symm, ha2t2.symm]),
        Finset.card_insert_of_notMem (by simp [ha01, ha02]),
        Finset.card_insert_of_notMem (by simp [ha12]),
        Finset.card_singleton]
    have hRcard : R.card = 4 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ K), Finset.card_univ,
        Fintype.card_fin, hKcard]; omega
    have hR_not_K : ∀ z ∈ R, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ a0 ∧ z ≠ a1 ∧ z ≠ a2 := by
      intro z hz
      simp only [R, K, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      exact hz
    have hR_not_T : ∀ z ∈ R, ¬ G.Adj a z ∧ ¬ G.Adj b z ∧ ¬ G.Adj c z := by
      intro z hz
      have hnk := hR_not_K z hz
      refine ⟨?_, ?_, ?_⟩
      · intro h; have hm : z ∈ G.neighborFinset a := (mem_neighborFinset G a z).mpr h
        rw [hNt0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hnk.2.1 rfl
        · exact hnk.2.2.1 rfl
        · exact hnk.2.2.2.1 rfl
      · intro h; have hm : z ∈ G.neighborFinset b := (mem_neighborFinset G b z).mpr h
        rw [hNt1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hnk.1 rfl
        · exact hnk.2.2.1 rfl
        · exact hnk.2.2.2.2.1 rfl
      · intro h; have hm : z ∈ G.neighborFinset c := (mem_neighborFinset G c z).mpr h
        rw [hNt2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hnk.1 rfl
        · exact hnk.2.1 rfl
        · exact hnk.2.2.2.2.2 rfl
    let S : Finset (Fin n) := R.filter (fun z => G.Adj a0 z ∨ G.Adj a1 z ∨ G.Adj a2 z)
    have hSR : S ⊆ R := Finset.filter_subset _ _
    have hNa0S : G.neighborFinset a0 ∩ S = (G.neighborFinset a0).erase a := by
      ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, S,
        Finset.mem_filter, R, K, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, ⟨⟨hza, _⟩, _⟩⟩; exact ⟨hza, h1⟩
      · rintro ⟨hza, h1⟩
        refine ⟨h1, ⟨⟨hza, ?_, ?_, (G.ne_of_adj h1).symm, ?_, ?_⟩, Or.inl h1⟩⟩
        · intro hz; rw [hz] at h1
          have hm : a0 ∈ G.neighborFinset b := (mem_neighborFinset G b a0).mpr h1.symm
          rw [hNt1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · exact ha0t0 hm
          · exact ha0t2 hm
          · exact ha01 hm
        · intro hz; rw [hz] at h1
          have hm : a0 ∈ G.neighborFinset c := (mem_neighborFinset G c a0).mpr h1.symm
          rw [hNt2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · exact ha0t0 hm
          · exact ha0t1 hm
          · exact ha02 hm
        · rintro rfl; exact hna01 h1
        · rintro rfl; exact hna02 h1
    have hNa1S : G.neighborFinset a1 ∩ S = (G.neighborFinset a1).erase b := by
      ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, S,
        Finset.mem_filter, R, K, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, ⟨⟨_, hzb, _⟩, _⟩⟩; exact ⟨hzb, h1⟩
      · rintro ⟨hzb, h1⟩
        refine ⟨h1, ⟨⟨?_, hzb, ?_, ?_, (G.ne_of_adj h1).symm, ?_⟩, Or.inr (Or.inl h1)⟩⟩
        · intro hz; rw [hz] at h1
          have hm : a1 ∈ G.neighborFinset a := (mem_neighborFinset G a a1).mpr h1.symm
          rw [hNt0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · exact ha1t1 hm
          · exact ha1t2 hm
          · exact ha01.symm hm
        · intro hz; rw [hz] at h1
          have hm : a1 ∈ G.neighborFinset c := (mem_neighborFinset G c a1).mpr h1.symm
          rw [hNt2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · exact ha1t0 hm
          · exact ha1t1 hm
          · exact ha12 hm
        · rintro rfl; exact hna01 h1.symm
        · rintro rfl; exact hna12 h1
    have hNa2S : G.neighborFinset a2 ∩ S = (G.neighborFinset a2).erase c := by
      ext z; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, S,
        Finset.mem_filter, R, K, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, ⟨⟨_, _, hzc, _⟩, _⟩⟩; exact ⟨hzc, h1⟩
      · rintro ⟨hzc, h1⟩
        refine ⟨h1, ⟨⟨?_, ?_, hzc, ?_, ?_, (G.ne_of_adj h1).symm⟩, Or.inr (Or.inr h1)⟩⟩
        · intro hz; rw [hz] at h1
          have hm : a2 ∈ G.neighborFinset a := (mem_neighborFinset G a a2).mpr h1.symm
          rw [hNt0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · exact ha2t1 hm
          · exact ha2t2 hm
          · exact ha02.symm hm
        · intro hz; rw [hz] at h1
          have hm : a2 ∈ G.neighborFinset b := (mem_neighborFinset G b a2).mpr h1.symm
          rw [hNt1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · exact ha2t0 hm
          · exact ha2t2 hm
          · exact ha12.symm hm
        · rintro rfl; exact hna02 h1.symm
        · rintro rfl; exact hna12 h1.symm
    have hcard_a0S : (G.neighborFinset a0 ∩ S).card = 2 := by
      rw [hNa0S, Finset.card_erase_of_mem ((mem_neighborFinset G a0 a).mpr hta0.symm),
        card_neighborFinset_eq_degree, hreg a0]
    have hcard_a1S : (G.neighborFinset a1 ∩ S).card = 2 := by
      rw [hNa1S, Finset.card_erase_of_mem ((mem_neighborFinset G a1 b).mpr hta1.symm),
        card_neighborFinset_eq_degree, hreg a1]
    have hcard_a2S : (G.neighborFinset a2 ∩ S).card = 2 := by
      rw [hNa2S, Finset.card_erase_of_mem ((mem_neighborFinset G a2 c).mpr hta2.symm),
        card_neighborFinset_eq_degree, hreg a2]
    by_cases hL2 : ∃ w ∈ R, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ G.Adj w u ∧ G.Adj w v
    · rcases hL2 with ⟨w, hwR, u, huS, v, hvS, huv, hwu, hwv⟩
      have hwu_ne : w ≠ u := G.ne_of_adj hwu
      have hwv_ne : w ≠ v := G.ne_of_adj hwv
      have huR : u ∈ R := hSR huS
      have hvR : v ∈ R := hSR hvS
      have hwk := hR_not_K w hwR
      have huA : G.Adj a0 u ∨ G.Adj a1 u ∨ G.Adj a2 u := (Finset.mem_filter.mp huS).2
      have hvA : G.Adj a0 v ∨ G.Adj a1 v ∨ G.Adj a2 v := (Finset.mem_filter.mp hvS).2
      have mk_b1 : ∀ {ai aj ti tj tk : Fin n},
          G.Adj ai u → G.Adj aj v → G.Adj aj tj → G.Adj tj tk → G.Adj tk ti → G.Adj ti ai →
          [ai, aj, tj, tk, ti].Nodup →
          ai ∈ K → aj ∈ K → tj ∈ K → tk ∈ K → ti ∈ K → False := by
        intro ai aj ti tj tk haiu hajv hajtj htjk htki htiai hndK haiK hajK htjK htkK htiK
        have hneR : ∀ z ∈ K, z ≠ u ∧ z ≠ w ∧ z ≠ v := by
          intro z hz
          exact ⟨fun h => (Finset.mem_sdiff.mp huR).2 (h ▸ hz),
            fun h => (Finset.mem_sdiff.mp hwR).2 (h ▸ hz),
            fun h => (Finset.mem_sdiff.mp hvR).2 (h ▸ hz)⟩
        have h1 := hneR ai haiK; have h2 := hneR aj hajK
        have h3 := hneR tj htjK; have h4 := hneR tk htkK; have h5 := hneR ti htiK
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
          and_true, List.nodup_nil] at hndK
        apply hc8
        apply copy_c8 ai u w v aj tj tk ti
        · simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
            and_true, List.nodup_nil]
          refine ⟨⟨h1.1, h1.2.1, h1.2.2, hndK.1.1, hndK.1.2.1, hndK.1.2.2.1, hndK.1.2.2.2⟩,
            ⟨hwu_ne.symm, huv, h2.1.symm, h3.1.symm, h4.1.symm, h5.1.symm⟩,
            ⟨hwv_ne, h2.2.1.symm, h3.2.1.symm, h4.2.1.symm, h5.2.1.symm⟩,
            ⟨h2.2.2.symm, h3.2.2.symm, h4.2.2.symm, h5.2.2.symm⟩,
            ⟨hndK.2.1.1, hndK.2.1.2.1, hndK.2.1.2.2⟩,
            ⟨hndK.2.2.1.1, hndK.2.2.1.2⟩, hndK.2.2.2⟩
        · exact haiu
        · exact hwu.symm
        · exact hwv
        · exact hajv.symm
        · exact hajtj
        · exact htjk
        · exact htki
        · exact htiai
      have hK_a0 : a0 ∈ K := by simp [K]
      have hK_a1 : a1 ∈ K := by simp [K]
      have hK_a2 : a2 ∈ K := by simp [K]
      have hK_a : a ∈ K := by simp [K]
      have hK_b : b ∈ K := by simp [K]
      have hK_c : c ∈ K := by simp [K]
      rcases huA with ha0u | ha1u | ha2u <;> rcases hvA with ha0v | ha1v | ha2v
      · rcases hc4_rel a0 u w v ha0u hwu.symm hwv ha0v.symm with h | h
        · exact hwk.2.2.2.1 h.symm
        · exact huv h
      · exact mk_b1 ha0u ha1v hta1.symm hbc hca hta0
          (by simp [List.nodup_cons, ha01, ha0t1, ha0t2, ha0t0, ha1t1, ha1t2, ha1t0, h_bc, h_ca, h_ab.symm])
          hK_a0 hK_a1 hK_b hK_c hK_a
      · exact mk_b1 ha0u ha2v hta2.symm hbc.symm hab.symm hta0
          (by simp [List.nodup_cons, ha02, ha0t2, ha0t1, ha0t0, ha2t2, ha2t1, ha2t0, h_bc.symm, h_ab.symm, h_ca])
          hK_a0 hK_a2 hK_c hK_b hK_a
      · exact mk_b1 ha1u ha0v hta0.symm hca.symm hbc.symm hta1
          (by simp [List.nodup_cons, ha01.symm, ha1t0, ha1t2, ha1t1, ha0t0, ha0t2, ha0t1, h_ca.symm, h_bc.symm, h_ab])
          hK_a1 hK_a0 hK_a hK_c hK_b
      · rcases hc4_rel a1 u w v ha1u hwu.symm hwv ha1v.symm with h | h
        · exact hwk.2.2.2.2.1 h.symm
        · exact huv h
      · exact mk_b1 ha1u ha2v hta2.symm hca hab hta1
          (by simp [List.nodup_cons, ha12, ha1t2, ha1t0, ha1t1, ha2t2, ha2t0, ha2t1, h_ca, h_ab, h_bc.symm])
          hK_a1 hK_a2 hK_c hK_a hK_b
      · exact mk_b1 ha2u ha0v hta0.symm hab hbc hta2
          (by simp [List.nodup_cons, ha02.symm, ha2t0, ha2t1, ha2t2, ha0t0, ha0t1, ha0t2, h_ab, h_bc, h_ca.symm])
          hK_a2 hK_a0 hK_a hK_b hK_c
      · exact mk_b1 ha2u ha1v hta1.symm hab.symm hca.symm hta2
          (by simp [List.nodup_cons, ha12.symm, ha2t1, ha2t0, ha2t2, ha1t1, ha1t0, ha1t2, h_ab.symm, h_ca.symm, h_bc])
          hK_a2 hK_a1 hK_b hK_a hK_c
      · rcases hc4_rel a2 u w v ha2u hwu.symm hwv ha2v.symm with h | h
        · exact hwk.2.2.2.2.2 h.symm
        · exact huv h
    · -- No w in R has 2 distinct neighbors in S => 3|S| - 6 <= |R| = 4 => |S| <= 3,
      -- and |S| >= 3 => |S| = 3, |R  S| = 1 => unique u in R  S has deg(u) <= 1 < 3!
      have hwS_le : ∀ w ∈ R, (G.neighborFinset w ∩ S).card ≤ 1 := by
        intro w hwR
        by_contra h
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w ∩ S).card)
        rw [Finset.mem_inter, mem_neighborFinset] at hu hv
        exact hL2 ⟨w, hwR, u, hu.2, v, hv.2, huv, hu.1, hv.1⟩
      have hsum_RS : ∑ s ∈ S, (G.neighborFinset s ∩ R).card ≤ 4 := by
        rw [sum_inter_comm_fin]
        calc ∑ w ∈ R, (G.neighborFinset w ∩ S).card
            ≤ ∑ _w ∈ R, 1 := Finset.sum_le_sum hwS_le
          _ = 4 := by simp [hRcard]
      have hsum_SA : ∑ s ∈ S, (G.neighborFinset s ∩ A).card = 6 := by
        rw [sum_inter_comm_fin]
        simp only [A, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          Finset.sum_singleton, ha01, ha02, ha12, not_false_eq_true, and_self]
        omega
      have hsum_split : ∑ s ∈ S, ((G.neighborFinset s ∩ R).card + (G.neighborFinset s ∩ A).card) = 3 * S.card := by
        have hpt : ∀ s ∈ S, (G.neighborFinset s ∩ R).card + (G.neighborFinset s ∩ A).card = 3 := by
          intro s hs
          have hsR : s ∈ R := hSR hs
          have hdisj : Disjoint (G.neighborFinset s ∩ R) (G.neighborFinset s ∩ A) := by
            rw [Finset.disjoint_left]; intro z hzR hzA
            have hzk := hR_not_K z (Finset.mem_inter.mp hzR).2
            have hz2 := (Finset.mem_inter.mp hzA).2
            simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases hz2 with rfl | rfl | rfl
            · exact hzk.2.2.2.1 rfl
            · exact hzk.2.2.2.2.1 rfl
            · exact hzk.2.2.2.2.2 rfl
          rw [← Finset.card_union_of_disjoint hdisj]
          have heq : (G.neighborFinset s ∩ R) ∪ (G.neighborFinset s ∩ A) = G.neighborFinset s := by
            ext z; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h
              by_cases hzR : z ∈ R
              · exact Or.inl ⟨h, hzR⟩
              · right; refine ⟨h, ?_⟩
                simp only [R, K, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
                  Finset.mem_insert, Finset.mem_singleton] at hzR
                have hnt := hR_not_T s hsR
                simp only [A, Finset.mem_insert, Finset.mem_singleton]
                rcases hzR with rfl | rfl | rfl | rfl | rfl | rfl
                · exact absurd h.symm hnt.1
                · exact absurd h.symm hnt.2.1
                · exact absurd h.symm hnt.2.2
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
          rw [heq, card_neighborFinset_eq_degree, hreg s]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.sum_add_distrib, hsum_SA] at hsum_split
      have hS_le3 : S.card ≤ 3 := by omega
      have hS_ge3 : 3 ≤ S.card := by
        have hne : G.neighborFinset a0 ∩ S ≠ G.neighborFinset a1 ∩ S := by
          intro heq
          obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset a0 ∩ S).card)
          have hp1 := heq ▸ hp; have hq1 := heq ▸ hq
          rw [Finset.mem_inter, mem_neighborFinset] at hp hq hp1 hq1
          rcases hc4_rel a0 p a1 q hp.1 hp1.1.symm hq1.1 hq.1.symm with h | h
          · exact ha01 h
          · exact hpq h
        have hns : ¬ (G.neighborFinset a1 ∩ S ⊆ G.neighborFinset a0 ∩ S) := fun hsub =>
          hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        rw [Finset.not_subset] at hns
        rcases hns with ⟨y, hy1, hy0⟩
        have hsub3 : insert y (G.neighborFinset a0 ∩ S) ⊆ S := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz0
          · exact (Finset.mem_inter.mp hy1).2
          · exact (Finset.mem_inter.mp hz0).2
        calc 3 = (insert y (G.neighborFinset a0 ∩ S)).card := by
              rw [Finset.card_insert_of_notMem hy0, hcard_a0S]
          _ ≤ S.card := Finset.card_le_card hsub3
      let U : Finset (Fin n) := R \ S
      have hU_card : U.card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSR, hRcard]; omega
      obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hU_card
      have hu0_mem : u0 ∈ U := by rw [hu0]; simp
      have hu0R : u0 ∈ R := (Finset.mem_sdiff.mp hu0_mem).1
      have hu0_notS : u0 ∉ S := (Finset.mem_sdiff.mp hu0_mem).2
      have hnt := hR_not_T u0 hu0R
      have hna : ¬ G.Adj a0 u0 ∧ ¬ G.Adj a1 u0 ∧ ¬ G.Adj a2 u0 := by
        simp only [S, Finset.mem_filter, hu0R, true_and, not_or] at hu0_notS; exact hu0_notS
      have hsubS : G.neighborFinset u0 ⊆ G.neighborFinset u0 ∩ S := by
        intro z hz
        have hadj : G.Adj u0 z := (mem_neighborFinset G u0 z).mp hz
        refine Finset.mem_inter.mpr ⟨hz, ?_⟩
        have hzR : z ∈ R := by
          by_contra hzK
          simp only [R, K, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
            Finset.mem_insert, Finset.mem_singleton] at hzK
          rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hnt.1 hadj.symm
          · exact hnt.2.1 hadj.symm
          · exact hnt.2.2 hadj.symm
          · exact hna.1 hadj.symm
          · exact hna.2.1 hadj.symm
          · exact hna.2.2 hadj.symm
        by_contra hz_notS
        have : z ∈ U := Finset.mem_sdiff.mpr ⟨hzR, hz_notS⟩
        rw [hu0, Finset.mem_singleton] at this
        exact G.ne_of_adj (this ▸ hadj) rfl
      have h3le : 3 ≤ (G.neighborFinset u0 ∩ S).card := by
        calc 3 = (G.neighborFinset u0).card := by rw [card_neighborFinset_eq_degree, hreg u0]
          _ ≤ (G.neighborFinset u0 ∩ S).card := Finset.card_le_card hsubS
      have hle1 := hwS_le u0 hu0R
      omega
