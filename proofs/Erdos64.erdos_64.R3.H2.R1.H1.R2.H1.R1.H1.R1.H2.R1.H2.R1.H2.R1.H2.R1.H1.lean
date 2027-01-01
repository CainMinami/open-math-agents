import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

private lemma cycleGraph_four_isContained
    {V : Type} {G : SimpleGraph V} {u x w y : V}
    (hux : G.Adj u x) (hxw : G.Adj x w) (hwy : G.Adj w y) (hyu : G.Adj y u)
    (h1 : u ≠ x) (h2 : u ≠ w) (h3 : u ≠ y) (h4 : x ≠ w) (h5 : x ≠ y) (h6 : w ≠ y) :
    SimpleGraph.cycleGraph 4 ⊑ G := by
  refine ⟨⟨⟨![u, x, w, y], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (dsimp; first | exact hux | exact hux.symm | exact hxw | exact hxw.symm | exact hwy | exact hwy.symm | exact hyu | exact hyu.symm)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact False.elim (h1 hij) | exact False.elim (h1 hij.symm)
      | exact False.elim (h2 hij) | exact False.elim (h2 hij.symm)
      | exact False.elim (h3 hij) | exact False.elim (h3 hij.symm)
      | exact False.elim (h4 hij) | exact False.elim (h4 hij.symm)
      | exact False.elim (h5 hij) | exact False.elim (h5 hij.symm)
      | exact False.elim (h6 hij) | exact False.elim (h6 hij.symm)

private lemma cycleGraph_eight_isContained
    {V : Type} {G : SimpleGraph V} {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (c : V → Bool) (b : Bool)
    (hc0 : c v0 = b) (hc2 : c v2 = b) (hc4 : c v4 = b) (hc6 : c v6 = b)
    (hc1 : c v1 ≠ b) (hc3 : c v3 ≠ b) (hc5 : c v5 ≠ b) (hc7 : c v7 ≠ b)
    (h02 : v0 ≠ v2) (h04 : v0 ≠ v4) (h06 : v0 ≠ v6)
    (h24 : v2 ≠ v4) (h26 : v2 ≠ v6) (h46 : v4 ≠ v6)
    (h13 : v1 ≠ v3) (h15 : v1 ≠ v5) (h17 : v1 ≠ v7)
    (h35 : v3 ≠ v5) (h37 : v3 ≠ v7) (h57 : v5 ≠ v7) :
    SimpleGraph.cycleGraph 8 ⊑ G := by
  refine ⟨⟨⟨![v0, v1, v2, v3, v4, v5, v6, v7], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (dsimp; first
            | exact h01 | exact h01.symm | exact h12 | exact h12.symm
            | exact h23 | exact h23.symm | exact h34 | exact h34.symm
            | exact h45 | exact h45.symm | exact h56 | exact h56.symm
            | exact h67 | exact h67.symm | exact h70 | exact h70.symm)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact False.elim (h02 hij) | exact False.elim (h02 hij.symm)
      | exact False.elim (h04 hij) | exact False.elim (h04 hij.symm)
      | exact False.elim (h06 hij) | exact False.elim (h06 hij.symm)
      | exact False.elim (h24 hij) | exact False.elim (h24 hij.symm)
      | exact False.elim (h26 hij) | exact False.elim (h26 hij.symm)
      | exact False.elim (h46 hij) | exact False.elim (h46 hij.symm)
      | exact False.elim (h13 hij) | exact False.elim (h13 hij.symm)
      | exact False.elim (h15 hij) | exact False.elim (h15 hij.symm)
      | exact False.elim (h17 hij) | exact False.elim (h17 hij.symm)
      | exact False.elim (h35 hij) | exact False.elim (h35 hij.symm)
      | exact False.elim (h37 hij) | exact False.elim (h37 hij.symm)
      | exact False.elim (h57 hij) | exact False.elim (h57 hij.symm)
      | (have := congrArg c hij; simp_all)

private lemma card_ge_twenty_of_cubic_bipartite_c4_c8_free
    {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc : ∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y)
    (hC4 : ¬ SimpleGraph.cycleGraph 4 ⊑ G)
    (hC8 : ¬ SimpleGraph.cycleGraph 8 ⊑ G) :
    20 ≤ Fintype.card V := by
  classical
  rcases hc with ⟨c, hc⟩
  obtain ⟨u⟩ := ‹Nonempty V›
  let A : Finset V := Finset.univ.filter (fun w => c w = c u)
  let B : Finset V := Finset.univ.filter (fun w => c w ≠ c u)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact (Finset.mem_filter.mp hwB).2 (Finset.mem_filter.mp hwA).2
  have hAB_union : A ∪ B = Finset.univ := by
    ext w; simp [A, B, em]
  have hAB_sum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ]
  have hA_eq_B : A.card = B.card := by
    have h1 : ∑ x ∈ A, (B.filter (G.Adj x)).card = 3 * A.card := by
      have hsub : ∀ x ∈ A, B.filter (G.Adj x) = G.neighborFinset x := by
        intro x hx
        ext y
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, B, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hxy
          refine ⟨?_, hxy⟩
          have hxA : c x = c u := (Finset.mem_filter.mp hx).2
          intro hy
          exact hc x y hxy (hxA.trans hy.symm)
      rw [Finset.sum_congr rfl (fun x hx => by rw [hsub x hx, SimpleGraph.card_neighborFinset_eq_degree, hdeg x])]
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ y ∈ B, (A.filter (G.Adj y)).card = 3 * B.card := by
      have hsub : ∀ y ∈ B, A.filter (G.Adj y) = G.neighborFinset y := by
        intro y hy
        ext x
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, A, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hyx
          refine ⟨?_, hyx⟩
          have hyB : c y ≠ c u := (Finset.mem_filter.mp hy).2
          have hne : c y ≠ c x := hc y x hyx
          cases hcu : c u <;> cases hcy : c y <;> cases hcx : c x <;> simp_all
      rw [Finset.sum_congr rfl (fun y hy => by rw [hsub y hy, SimpleGraph.card_neighborFinset_eq_degree, hdeg y])]
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have hdc : ∑ x ∈ A, (B.filter (G.Adj x)).card = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      simp [G.adj_comm]
    omega
  by_contra hlt
  have hA_le9 : A.card ≤ 9 := by omega
  have hB_le9 : B.card ≤ 9 := by omega
  let N : Finset V := G.neighborFinset u
  let M : V → Finset V := fun x => (G.neighborFinset x).erase u
  have hNcard : N.card = 3 := by simp [N, SimpleGraph.card_neighborFinset_eq_degree, hdeg u]
  have hN_sub_B : N ⊆ B := by
    intro x hx
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ x, (hc u x ((SimpleGraph.mem_neighborFinset G u x).mp hx)).symm⟩
  have hMcard : ∀ x ∈ N, (M x).card = 2 := by
    intro x hx
    have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx
    have huM : u ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x u).mpr hux.symm
    rw [Finset.card_erase_of_mem huM, SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
  have hM_sub_A : ∀ x ∈ N, M x ⊆ A := by
    intro x hx w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx
    have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_erase.mp hw).2
    have h1 := hc u x hux
    have h2 := hc x w hxw
    cases hcu : c u <;> cases hcx : c x <;> cases hcw : c w <;> simp_all
  have hM_disj : (N : Set V).PairwiseDisjoint M := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwx hwy
    have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx
    have huy : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp hy
    have hwu : w ≠ u := (Finset.mem_erase.mp hwx).1
    have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_erase.mp hwx).2
    have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp (Finset.mem_erase.mp hwy).2
    exact hC4 (cycleGraph_four_isContained hux hxw hyw.symm huy.symm
      hux.ne hwu.symm huy.ne hxw.ne hxy hyw.symm.ne)
  let A2 : Finset V := N.biUnion M
  have hu_not_A2 : u ∉ A2 := by
    intro hu
    rcases Finset.mem_biUnion.mp hu with ⟨x, _, hux⟩
    exact (Finset.mem_erase.mp hux).1 rfl
  have hA2_card : A2.card = 6 := by
    rw [Finset.card_biUnion hM_disj]
    have hsum : ∑ x ∈ N, (M x).card = ∑ _x ∈ N, 2 := Finset.sum_congr rfl hMcard
    rw [hsum, Finset.sum_const, smul_eq_mul, hNcard]
  have hA2_sub_A : insert u A2 ⊆ A := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp [A]
    · rcases Finset.mem_biUnion.mp hw' with ⟨x, hx, hwx⟩
      exact hM_sub_A x hx hwx
  let A4 : Finset V := A \ insert u A2
  let B3 : Finset V := B \ N
  have hA4_card : A4.card = A.card - 7 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA2_sub_A, Finset.card_insert_of_notMem hu_not_A2, hA2_card]
  have hB3_card : B3.card = B.card - 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hN_sub_B, hNcard]
  have hA4_le2 : A4.card ≤ 2 := by omega
  have hB3_le6 : B3.card ≤ 6 := by omega
  -- For each y ∈ B3, every neighbor of y is in A2 or A4 (not u)
  let d2 : V → ℕ := fun y => (A2.filter (G.Adj y)).card
  let d4 : V → ℕ := fun y => (A4.filter (G.Adj y)).card
  have hd2_add_d4 : ∀ y ∈ B3, d2 y + d4 y = 3 := by
    intro y hy
    have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
    have hyN : y ∉ N := (Finset.mem_sdiff.mp hy).2
    have hyu : ¬ G.Adj y u := fun h => hyN ((SimpleGraph.mem_neighborFinset G u y).mpr h.symm)
    have hdisj : Disjoint (A2.filter (G.Adj y)) (A4.filter (G.Adj y)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 : w ∈ A2 := (Finset.mem_filter.mp hw1).1
      have h2 : w ∉ insert u A2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2
      exact h2 (Finset.mem_insert_of_mem h1)
    have hunion : A2.filter (G.Adj y) ∪ A4.filter (G.Adj y) = G.neighborFinset y := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset, A4, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hyw
        have hwA : w ∈ A := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ w, ?_⟩
          have hyB' : c y ≠ c u := (Finset.mem_filter.mp hyB).2
          have hne : c y ≠ c w := hc y w hyw
          cases hcu : c u <;> cases hcy : c y <;> cases hcw : c w <;> simp_all
        by_cases hw2 : w ∈ A2
        · exact Or.inl ⟨hw2, hyw⟩
        · refine Or.inr ⟨⟨hwA, ?_⟩, hyw⟩
          rintro (rfl | h)
          · exact hyu hyw
          · exact hw2 h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree, hdeg y]
  -- Each y ∈ B3 has at most 1 neighbor in each M x (no C4)
  have hy_le1_M : ∀ y ∈ B3, ∀ x ∈ N, ((M x).filter (G.Adj y)).card ≤ 1 := by
    intro y hy x hx
    by_contra hgt
    have hge2 : 2 ≤ ((M x).filter (G.Adj y)).card := by omega
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((M x).filter (G.Adj y)).card)
    have hxw1 : G.Adj x w1 := (SimpleGraph.mem_neighborFinset G x w1).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hw1).1).2
    have hxw2 : G.Adj x w2 := (SimpleGraph.mem_neighborFinset G x w2).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hw2).1).2
    have hyw1 : G.Adj y w1 := (Finset.mem_filter.mp hw1).2
    have hyw2 : G.Adj y w2 := (Finset.mem_filter.mp hw2).2
    have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hx)
    exact hC4 (cycleGraph_four_isContained hxw1 hyw1.symm hyw2 hxw2.symm
      hxw1.ne hxy hxw2.ne hyw1.symm.ne hw12 hyw2.ne)
  -- d2 y = ∑ x ∈ N, ((M x).filter (G.Adj y)).card
  have hd2_eq_sum : ∀ y ∈ B3, d2 y = ∑ x ∈ N, ((M x).filter (G.Adj y)).card := by
    intro y _
    have hbi : A2.filter (G.Adj y) = N.biUnion (fun x => (M x).filter (G.Adj y)) := by
      ext w; simp only [A2, Finset.mem_biUnion, Finset.mem_filter]; constructor
      · rintro ⟨⟨x, hx, hwx⟩, hyw⟩; exact ⟨x, hx, hwx, hyw⟩
      · rintro ⟨x, hx, hwx, hyw⟩; exact ⟨⟨x, hx, hwx⟩, hyw⟩
    have hpd : (N : Set V).PairwiseDisjoint (fun x => (M x).filter (G.Adj y)) := by
      intro x hx z hz hxz
      dsimp only [Function.onFun]
      exact (hM_disj hx hz hxz).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [show d2 y = (A2.filter (G.Adj y)).card from rfl, hbi, Finset.card_biUnion hpd]
  -- Each w ∈ A2 has exactly 2 neighbors in B3
  have hw_B3_card : ∀ w ∈ A2, (B3.filter (G.Adj w)).card = 2 := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨x, hx, hwx⟩
    have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx
    have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_erase.mp hwx).2
    have hwu : w ≠ u := (Finset.mem_erase.mp hwx).1
    have hx_mem : x ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w x).mpr hxw.symm
    have heq : B3.filter (G.Adj w) = (G.neighborFinset w).erase x := by
      ext y
      simp only [Finset.mem_filter, B3, Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨_, hyN⟩, hwy⟩
        exact ⟨fun h => hyN (h ▸ hx), hwy⟩
      · rintro ⟨hyx, hwy⟩
        have hyB : y ∈ B := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ y, ?_⟩
          have hwA : c w = c u := (Finset.mem_filter.mp (hM_sub_A x hx hwx)).2
          intro hyu
          exact hc w y hwy (hwA.trans hyu.symm)
        refine ⟨⟨hyB, ?_⟩, hwy⟩
        intro hyN
        have huy : G.Adj u y := (SimpleGraph.mem_neighborFinset G u y).mp hyN
        exact hC4 (cycleGraph_four_isContained hux hxw hwy huy.symm
          hux.ne hwu.symm huy.ne hxw.ne hyx.symm hwy.ne)
    rw [heq, Finset.card_erase_of_mem hx_mem, SimpleGraph.card_neighborFinset_eq_degree, hdeg w]
  -- Double count ∑ y ∈ B3, d2 y = 12
  have hsum_d2 : ∑ y ∈ B3, d2 y = 12 := by
    have hdc : ∑ y ∈ B3, d2 y = ∑ w ∈ A2, (B3.filter (G.Adj w)).card := by
      simp_rw [d2, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
      simp [G.adj_comm]
    rw [hdc, Finset.sum_congr rfl hw_B3_card, Finset.sum_const, smul_eq_mul, hA2_card]
  -- Key C8 bridge lemma
  have no_c8_bridge : ∀ {xi xj xk : V}, xi ∈ N → xj ∈ N → xk ∈ N →
      xi ≠ xj → xi ≠ xk → xj ≠ xk →
      ∀ {w w' w'' y1 y2 : V}, w ∈ M xi → w' ∈ M xj → w'' ∈ M xk →
      y1 ∈ B3 → y2 ∈ B3 → y1 ≠ y2 →
      G.Adj w y1 → G.Adj w y2 → G.Adj y1 w' → G.Adj y2 w'' → False := by
    intro xi xj xk hxi hxj hxk hij hik hjk w w' w'' y1 y2 hw hw' hw'' hy1 hy2 hy12 hwy1 hwy2 hy1w' hy2w''
    have huxj : G.Adj u xj := (SimpleGraph.mem_neighborFinset G u xj).mp hxj
    have huxk : G.Adj u xk := (SimpleGraph.mem_neighborFinset G u xk).mp hxk
    have hxjw' : G.Adj xj w' := (SimpleGraph.mem_neighborFinset G xj w').mp (Finset.mem_erase.mp hw').2
    have hxkw'' : G.Adj xk w'' := (SimpleGraph.mem_neighborFinset G xk w'').mp (Finset.mem_erase.mp hw'').2
    have hcw : c w = c u := (Finset.mem_filter.mp (hM_sub_A xi hxi hw)).2
    have hcw' : c w' = c u := (Finset.mem_filter.mp (hM_sub_A xj hxj hw')).2
    have hcw'' : c w'' = c u := (Finset.mem_filter.mp (hM_sub_A xk hxk hw'')).2
    have hcxj : c xj ≠ c u := (Finset.mem_filter.mp (hN_sub_B hxj)).2
    have hcxk : c xk ≠ c u := (Finset.mem_filter.mp (hN_sub_B hxk)).2
    have hcy1 : c y1 ≠ c u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).2
    have hcy2 : c y2 ≠ c u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy2).1).2
    have hw_ne_u : u ≠ w := (Finset.mem_erase.mp hw).1.symm
    have hw'_ne_u : u ≠ w' := (Finset.mem_erase.mp hw').1.symm
    have hw''_ne_u : u ≠ w'' := (Finset.mem_erase.mp hw'').1.symm
    have hw'w : w' ≠ w := fun h => Finset.disjoint_left.mp (hM_disj hxj hxi hij.symm) hw' (h ▸ hw)
    have hw'w'' : w' ≠ w'' := fun h => Finset.disjoint_left.mp (hM_disj hxj hxk hjk) hw' (h ▸ hw'')
    have hww'' : w ≠ w'' := fun h => Finset.disjoint_left.mp (hM_disj hxi hxk hik) hw (h ▸ hw'')
    have hxjy1 : xj ≠ y1 := fun h => (Finset.mem_sdiff.mp hy1).2 (h ▸ hxj)
    have hxjy2 : xj ≠ y2 := fun h => (Finset.mem_sdiff.mp hy2).2 (h ▸ hxj)
    have hy1xk : y1 ≠ xk := fun h => (Finset.mem_sdiff.mp hy1).2 (h.symm ▸ hxk)
    have hy2xk : y2 ≠ xk := fun h => (Finset.mem_sdiff.mp hy2).2 (h.symm ▸ hxk)
    exact hC8 (cycleGraph_eight_isContained
      huxj hxjw' hy1w'.symm hwy1.symm hwy2 hy2w'' hxkw''.symm huxk.symm
      c (c u) rfl hcw' hcw hcw'' hcxj hcy1 hcy2 hcxk
      hw'_ne_u hw_ne_u hw''_ne_u hw'w hw'w'' hww''
      hxjy1 hxjy2 hjk hy12 hy1xk hy2xk)
  -- Case split: is there a FULL vertex y1 ∈ B3 with d2 y1 = 3?
  by_cases hfull : ∃ y1 ∈ B3, d2 y1 = 3
  · rcases hfull with ⟨y1, hy1, hd2_y1⟩
    -- Every x ∈ N has a neighbor of y1 in M x
    have hy1_hits_all : ∀ x ∈ N, ∃ w ∈ M x, G.Adj y1 w := by
      intro x hx
      by_contra hnone
      have h0 : ((M x).filter (G.Adj y1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw h; exact hnone ⟨w, hw, h⟩
      have hsum_le : ∑ z ∈ N, ((M z).filter (G.Adj y1)).card ≤ 2 := by
        rw [← Finset.add_sum_erase _ _ hx, h0, zero_add]
        calc ∑ z ∈ N.erase x, ((M z).filter (G.Adj y1)).card
            ≤ ∑ _z ∈ N.erase x, 1 := Finset.sum_le_sum fun z hz => hy_le1_M y1 hy1 z (Finset.mem_of_mem_erase hz)
          _ = (N.erase x).card := by simp
          _ = 2 := by rw [Finset.card_erase_of_mem hx, hNcard]
      rw [hd2_eq_sum y1 hy1] at hd2_y1
      omega
    -- Any w ∈ A2.filter (G.Adj y1) has its other B3-neighbor z with d2 z = 1
    have hother_d2_eq_one : ∀ w ∈ A2.filter (G.Adj y1), ∃ z ∈ B3, z ≠ y1 ∧ G.Adj w z ∧ d2 z = 1 := by
      intro w hw
      have hwA2 : w ∈ A2 := (Finset.mem_filter.mp hw).1
      have hy1w : G.Adj y1 w := (Finset.mem_filter.mp hw).2
      have h2 : (B3.filter (G.Adj w)).card = 2 := hw_B3_card w hwA2
      have hy1_in : y1 ∈ B3.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hy1, hy1w.symm⟩
      have hpos : 0 < ((B3.filter (G.Adj w)).erase y1).card := by
        rw [Finset.card_erase_of_mem hy1_in, h2]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      have hzy1 : z ≠ y1 := (Finset.mem_erase.mp hz).1
      have hzB3 : z ∈ B3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).1
      have hwz : G.Adj w z := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
      refine ⟨z, hzB3, hzy1, hwz, ?_⟩
      rcases Finset.mem_biUnion.mp hwA2 with ⟨xi, hxi, hwxi⟩
      have hge1 : 1 ≤ d2 z := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwA2, hwz.symm⟩⟩
      by_contra hne1
      have hge2 : 2 ≤ d2 z := by omega
      -- Since ((M xi).filter (G.Adj z)).card ≤ 1 and d2 z ≥ 2, z hits some M xk with xk ≠ xi
      have hxk_ex : ∃ xk ∈ N, xk ≠ xi ∧ ∃ w'' ∈ M xk, G.Adj z w'' := by
        by_contra hno
        have hsum_le : ∑ x ∈ N, ((M x).filter (G.Adj z)).card ≤ 1 := by
          rw [← Finset.add_sum_erase _ _ hxi]
          have h0 : ∑ x ∈ N.erase xi, ((M x).filter (G.Adj z)).card = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w'' hw'' h; exact hno ⟨x, Finset.mem_of_mem_erase hx, (Finset.mem_erase.mp hx).1, w'', hw'', h⟩
          rw [h0, add_zero]
          exact hy_le1_M z hzB3 xi hxi
        rw [hd2_eq_sum z hzB3] at hge2
        omega
      rcases hxk_ex with ⟨xk, hxk, hxki, w'', hw'', hzw''⟩
      -- Pick the third element xj ∈ N  {xi, xk}
      have hxj_pos : 0 < ((N.erase xi).erase xk).card := by
        have hxk_in : xk ∈ N.erase xi := Finset.mem_erase.mpr ⟨hxki, hxk⟩
        rw [Finset.card_erase_of_mem hxk_in, Finset.card_erase_of_mem hxi, hNcard]; omega
      obtain ⟨xj, hxj'⟩ := Finset.card_pos.mp hxj_pos
      have hxjk : xj ≠ xk := (Finset.mem_erase.mp hxj').1
      have hxji : xj ≠ xi := (Finset.mem_erase.mp (Finset.mem_erase.mp hxj').2).1
      have hxj : xj ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hxj').2).2
      obtain ⟨w', hw', hy1w'⟩ := hy1_hits_all xj hxj
      exact no_c8_bridge hxi hxj hxk hxji.symm hxki.symm hxjk hwxi hw' hw'' hy1 hzB3 hzy1.symm hy1w.symm hwz hy1w' hzw''
    -- Pick two distinct neighbors w1, w2 of y1 in A2
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by rw [show (A2.filter (G.Adj y1)).card = d2 y1 from rfl, hd2_y1]; omega)
    obtain ⟨z1, hz1B3, _, hw1z1, hd2_z1⟩ := hother_d2_eq_one w1 hw1
    obtain ⟨z2, hz2B3, _, hw2z2, hd2_z2⟩ := hother_d2_eq_one w2 hw2
    have hz12 : z1 ≠ z2 := by
      intro heq
      subst heq
      have h1 : w1 ∈ A2.filter (G.Adj z1) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw1).1, hw1z1.symm⟩
      have h2 : w2 ∈ A2.filter (G.Adj z1) := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw2).1, hw2z2.symm⟩
      have hlt2 : 1 < (A2.filter (G.Adj z1)).card := Finset.one_lt_card.mpr ⟨w1, h1, w2, h2, hw12⟩
      rw [show d2 z1 = (A2.filter (G.Adj z1)).card from rfl] at hd2_z1; omega
    have hd4_z1 : d4 z1 = 2 := by have := hd2_add_d4 z1 hz1B3; omega
    have hd4_z2 : d4 z2 = 2 := by have := hd2_add_d4 z2 hz2B3; omega
    have hA4_eq2 : A4.card = 2 := by
      have hle : d4 z1 ≤ A4.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hsub1 : A4.filter (G.Adj z1) = A4 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hA4_eq2]; exact hd4_z1.ge)
    have hsub2 : A4.filter (G.Adj z2) = A4 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hA4_eq2]; exact hd4_z2.ge)
    obtain ⟨a1, ha1, a2, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < A4.card)
    have hz1a1 : G.Adj z1 a1 := (Finset.mem_filter.mp (hsub1.symm ▸ ha1)).2
    have hz1a2 : G.Adj z1 a2 := (Finset.mem_filter.mp (hsub1.symm ▸ ha2)).2
    have hz2a1 : G.Adj z2 a1 := (Finset.mem_filter.mp (hsub2.symm ▸ ha1)).2
    have hz2a2 : G.Adj z2 a2 := (Finset.mem_filter.mp (hsub2.symm ▸ ha2)).2
    exact hC4 (cycleGraph_four_isContained hz1a1 hz2a1.symm hz2a2 hz1a2.symm
      hz1a1.ne hz12 hz1a2.ne hz2a1.symm.ne ha12 hz2a2.ne)
  · -- Case 2: every y ∈ B3 has d2 y ≤ 2
    have hle2 : ∀ y ∈ B3, d2 y ≤ 2 := by
      intro y hy
      have hle3 : d2 y ≤ 3 := by have := hd2_add_d4 y hy; omega
      have hne3 : d2 y ≠ 3 := fun h => hfull ⟨y, hy, h⟩
      omega
    have hd2_eq2 : ∀ y ∈ B3, d2 y = 2 := by
      intro y hy
      by_contra hne2
      have hlt2 : d2 y ≤ 1 := by have := hle2 y hy; omega
      have hsum_le : ∑ z ∈ B3, d2 z ≤ 11 := by
        rw [← Finset.add_sum_erase _ _ hy]
        have hrest : ∑ z ∈ B3.erase y, d2 z ≤ ∑ _z ∈ B3.erase y, 2 :=
          Finset.sum_le_sum fun z hz => hle2 z (Finset.mem_of_mem_erase hz)
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hy] at hrest
        omega
      omega
    -- Decompose N = {x1, x2, x3}
    obtain ⟨x1, x2, x3, hx12, hx13, hx23, hN_eq⟩ := Finset.card_eq_three.mp hNcard
    have hx1N : x1 ∈ N := by rw [hN_eq]; simp
    have hx2N : x2 ∈ N := by rw [hN_eq]; simp
    have hx3N : x3 ∈ N := by rw [hN_eq]; simp
    let hits : V → V → Prop := fun x y => ∃ w ∈ M x, G.Adj y w
    have hhits_iff : ∀ y ∈ B3, ∀ x ∈ N, ((M x).filter (G.Adj y)).card = if hits x y then 1 else 0 := by
      intro y hy x hx
      split_ifs with h
      · have hpos : 1 ≤ ((M x).filter (G.Adj y)).card := Finset.card_pos.mpr (by rcases h with ⟨w, hw, h⟩; exact ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩⟩)
        have hle := hy_le1_M y hy x hx
        omega
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw h'; exact h ⟨w, hw, h'⟩
    let E12 : Finset V := B3.filter (fun y => hits x1 y ∧ hits x2 y)
    let E13 : Finset V := B3.filter (fun y => hits x1 y ∧ hits x3 y)
    let E23 : Finset V := B3.filter (fun y => hits x2 y ∧ hits x3 y)
    -- For every y ∈ B3, hits x1 y + hits x2 y + hits x3 y = 2
    have hsum3 : ∀ y ∈ B3, (if hits x1 y then 1 else 0) + (if hits x2 y then 1 else 0) + (if hits x3 y then 1 else 0) = 2 := by
      intro y hy
      have h := hd2_eq_sum y hy
      rw [hd2_eq2 y hy, hN_eq, Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_insert (by simp [hx23]), Finset.sum_singleton] at h
      rw [hhits_iff y hy x1 hx1N, hhits_iff y hy x2 hx2N, hhits_iff y hy x3 hx3N] at h
      omega
    -- Count edges from M xi to B3 = 4
    have hcount_M : ∀ x ∈ N, (B3.filter (hits x)).card = 4 := by
      intro x hx
      have hdc : ∑ y ∈ B3, ((M x).filter (G.Adj y)).card = ∑ w ∈ M x, (B3.filter (G.Adj w)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
        simp [G.adj_comm]
      have hrhs : ∑ w ∈ M x, (B3.filter (G.Adj w)).card = 4 := by
        have hsub : ∀ w ∈ M x, (B3.filter (G.Adj w)).card = 2 := fun w hw =>
          hw_B3_card w (Finset.mem_biUnion.mpr ⟨x, hx, hw⟩)
        rw [Finset.sum_congr rfl hsub, Finset.sum_const, smul_eq_mul, hMcard x hx]
      have hlhs : ∑ y ∈ B3, ((M x).filter (G.Adj y)).card = (B3.filter (hits x)).card := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun y hy => hhits_iff y hy x hx
      omega
    have hdisj_12_13 : Disjoint E12 E13 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyB3 : y ∈ B3 := (Finset.mem_filter.mp hy1).1
      have h1 : hits x1 y := (Finset.mem_filter.mp hy1).2.1
      have h2 : hits x2 y := (Finset.mem_filter.mp hy1).2.2
      have h3 : hits x3 y := (Finset.mem_filter.mp hy2).2.2
      have := hsum3 y hyB3; simp_all
    have hdisj_12_23 : Disjoint E12 E23 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyB3 : y ∈ B3 := (Finset.mem_filter.mp hy1).1
      have h1 : hits x1 y := (Finset.mem_filter.mp hy1).2.1
      have h2 : hits x2 y := (Finset.mem_filter.mp hy1).2.2
      have h3 : hits x3 y := (Finset.mem_filter.mp hy2).2.2
      have := hsum3 y hyB3; simp_all
    have hdisj_13_23 : Disjoint E13 E23 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyB3 : y ∈ B3 := (Finset.mem_filter.mp hy1).1
      have h1 : hits x1 y := (Finset.mem_filter.mp hy1).2.1
      have h3 : hits x3 y := (Finset.mem_filter.mp hy1).2.2
      have h2 : hits x2 y := (Finset.mem_filter.mp hy2).2.1
      have := hsum3 y hyB3; simp_all
    have hEq1 : E12 ∪ E13 = B3.filter (hits x1) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, E12, E13]
      constructor
      · rintro (⟨hy, h1, _⟩ | ⟨hy, h1, _⟩) <;> exact ⟨hy, h1⟩
      · rintro ⟨hy, h1⟩
        have hs := hsum3 y hy
        by_cases h2 : hits x2 y
        · exact Or.inl ⟨hy, h1, h2⟩
        · by_cases h3 : hits x3 y
          · exact Or.inr ⟨hy, h1, h3⟩
          · simp_all
    have hEq2 : E12 ∪ E23 = B3.filter (hits x2) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, E12, E23]
      constructor
      · rintro (⟨hy, _, h2⟩ | ⟨hy, h2, _⟩) <;> exact ⟨hy, h2⟩
      · rintro ⟨hy, h2⟩
        have hs := hsum3 y hy
        by_cases h1 : hits x1 y
        · exact Or.inl ⟨hy, h1, h2⟩
        · by_cases h3 : hits x3 y
          · exact Or.inr ⟨hy, h2, h3⟩
          · simp_all
    have hEq3 : E13 ∪ E23 = B3.filter (hits x3) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, E13, E23]
      constructor
      · rintro (⟨hy, _, h3⟩ | ⟨hy, _, h3⟩) <;> exact ⟨hy, h3⟩
      · rintro ⟨hy, h3⟩
        have hs := hsum3 y hy
        by_cases h1 : hits x1 y
        · exact Or.inl ⟨hy, h1, h3⟩
        · by_cases h2 : hits x2 y
          · exact Or.inr ⟨hy, h2, h3⟩
          · simp_all
    have hE12_13 : E12.card + E13.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj_12_13, hEq1, hcount_M x1 hx1N]
    have hE12_23 : E12.card + E23.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj_12_23, hEq2, hcount_M x2 hx2N]
    have hE13_23 : E13.card + E23.card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj_13_23, hEq3, hcount_M x3 hx3N]
    have hE12_card : E12.card = 2 := by omega
    obtain ⟨y1, y2, hy12, hE12_eq⟩ := Finset.card_eq_two.mp hE12_card
    have hy1_E12 : y1 ∈ E12 := by rw [hE12_eq]; simp
    have hy2_E12 : y2 ∈ E12 := by rw [hE12_eq]; simp
    have hy1_B3 : y1 ∈ B3 := (Finset.mem_filter.mp hy1_E12).1
    have hy2_B3 : y2 ∈ B3 := (Finset.mem_filter.mp hy2_E12).1
    obtain ⟨w1, hw1, hy1w1⟩ := (Finset.mem_filter.mp hy1_E12).2.1
    obtain ⟨w2, hw2, hy1w2⟩ := (Finset.mem_filter.mp hy1_E12).2.2
    -- w1's other neighbor in B3 must be y2
    have hw1_y2 : G.Adj w1 y2 := by
      have hw1A2 : w1 ∈ A2 := Finset.mem_biUnion.mpr ⟨x1, hx1N, hw1⟩
      have h2 := hw_B3_card w1 hw1A2
      have hy1_in : y1 ∈ B3.filter (G.Adj w1) := Finset.mem_filter.mpr ⟨hy1_B3, hy1w1.symm⟩
      have hpos : 0 < ((B3.filter (G.Adj w1)).erase y1).card := by
        rw [Finset.card_erase_of_mem hy1_in, h2]; omega
      obtain ⟨y', hy'⟩ := Finset.card_pos.mp hpos
      have hy'1 : y' ≠ y1 := (Finset.mem_erase.mp hy').1
      have hy'B3 : y' ∈ B3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hy').2).1
      have hw1y' : G.Adj w1 y' := (Finset.mem_filter.mp (Finset.mem_erase.mp hy').2).2
      have hh1 : hits x1 y' := ⟨w1, hw1, hw1y'.symm⟩
      have hy'_in_u : y' ∈ E12 ∪ E13 := by rw [hEq1]; exact Finset.mem_filter.mpr ⟨hy'B3, hh1⟩
      rcases Finset.mem_union.mp hy'_in_u with hy'12 | hy'13
      · rw [hE12_eq, Finset.mem_insert, Finset.mem_singleton] at hy'12
        rcases hy'12 with rfl | rfl
        · exact absurd rfl hy'1
        · exact hw1y'
      · obtain ⟨w3, hw3, hy'w3⟩ := (Finset.mem_filter.mp hy'13).2.2
        exact False.elim (no_c8_bridge hx1N hx2N hx3N hx12 hx13 hx23 hw1 hw2 hw3 hy1_B3 hy'B3 hy'1.symm hy1w1.symm hw1y' hy1w2 hy'w3)
    -- w2's other neighbor in B3 must be y2
    have hw2_y2 : G.Adj w2 y2 := by
      have hw2A2 : w2 ∈ A2 := Finset.mem_biUnion.mpr ⟨x2, hx2N, hw2⟩
      have h2 := hw_B3_card w2 hw2A2
      have hy1_in : y1 ∈ B3.filter (G.Adj w2) := Finset.mem_filter.mpr ⟨hy1_B3, hy1w2.symm⟩
      have hpos : 0 < ((B3.filter (G.Adj w2)).erase y1).card := by
        rw [Finset.card_erase_of_mem hy1_in, h2]; omega
      obtain ⟨y', hy'⟩ := Finset.card_pos.mp hpos
      have hy'1 : y' ≠ y1 := (Finset.mem_erase.mp hy').1
      have hy'B3 : y' ∈ B3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hy').2).1
      have hw2y' : G.Adj w2 y' := (Finset.mem_filter.mp (Finset.mem_erase.mp hy').2).2
      have hh2 : hits x2 y' := ⟨w2, hw2, hw2y'.symm⟩
      have hy'_in_u : y' ∈ E12 ∪ E23 := by rw [hEq2]; exact Finset.mem_filter.mpr ⟨hy'B3, hh2⟩
      rcases Finset.mem_union.mp hy'_in_u with hy'12 | hy'23
      · rw [hE12_eq, Finset.mem_insert, Finset.mem_singleton] at hy'12
        rcases hy'12 with rfl | rfl
        · exact absurd rfl hy'1
        · exact hw2y'
      · obtain ⟨w3, hw3, hy'w3⟩ := (Finset.mem_filter.mp hy'23).2.2
        exact False.elim (no_c8_bridge hx2N hx1N hx3N hx12.symm hx23 hx13 hw2 hw1 hw3 hy1_B3 hy'B3 hy'1.symm hy1w2.symm hw2y' hy1w1 hy'w3)
    have hw12 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp (hM_disj hx1N hx2N hx12) hw1 (h ▸ hw2)
    exact hC4 (cycleGraph_four_isContained hy1w1.symm hy1w2 hw2_y2 hw1_y2.symm
      hy1w1.symm.ne hw12 hw1_y2.ne hy1w2.ne hy12 hw2_y2.ne)


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ _ hle hdeg hc hC4 hC8
  exact False.elim (by
    have h20 := card_ge_twenty_of_cubic_bipartite_c4_c8_free G hdeg hc hC4 hC8
    omega)
