import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-
Direct proof of `Erdos64.erdos_64.R2.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1`:
Rooting the 3-hop BFS tree at a vertex `r` with `7 ≤ G.degree r`, all neighbors of `r` have
degree 3 (since high-degree vertices are independent), and `3 ≤ G.minDegree`, giving disjoint shells
`{r}` (1), `N1` (`d ≥ 7`), `N2` (`2d`), and `N3` (`≥ 4d`). By `¬C3, ¬C4, ¬C5, ¬C6, ¬C8`:
- every `x ∈ N3` has at most 1 neighbor inside `N3`, hence at least 1 neighbor in `N4 = univ \ Base`;
- no two distinct vertices of `N3` share a neighbor in `N4`, so `N3.card ≤ N4.card`.
Therefore `n = Base.card + N4.card ≥ 1 + 3d + 2|N3| ≥ 1 + 11d ≥ 78`, contradicting `n ≤ 75`.
-/

open SimpleGraph Finset

private lemma no_c5 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hno5 : ¬ cycleGraph 5 ⊑ G)
    {v0 v1 v2 v3 v4 : Fin n}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4) (h40 : G.Adj v4 v0)
    (hnodup : ([v0, v1, v2, v3, v4] : List (Fin n)).Nodup) : False := by
  let f : Fin 5 → Fin n := ![v0, v1, v2, v3, v4]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hL : ([v0, v1, v2, v3, v4] : List (Fin n))[i.val]'(by simp [i.isLt]) = f i := by fin_cases i <;> rfl
    have hR : ([v0, v1, v2, v3, v4] : List (Fin n))[j.val]'(by simp [j.isLt]) = f j := by fin_cases j <;> rfl
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by rw [hL, hR, hij]))
  exact hno5 ⟨⟨⟨f, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycleGraph] at hij
    all_goals first
      | exact absurd hij (by decide)
      | exact h01 | exact h01.symm | exact h12 | exact h12.symm
      | exact h23 | exact h23.symm | exact h34 | exact h34.symm | exact h40 | exact h40.symm⟩, hf_inj⟩⟩

private lemma no_c6 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hno6 : ¬ cycleGraph 6 ⊑ G)
    {v0 v1 v2 v3 v4 v5 : Fin n}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0)
    (hnodup : ([v0, v1, v2, v3, v4, v5] : List (Fin n)).Nodup) : False := by
  let f : Fin 6 → Fin n := ![v0, v1, v2, v3, v4, v5]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hL : ([v0, v1, v2, v3, v4, v5] : List (Fin n))[i.val]'(by simp [i.isLt]) = f i := by fin_cases i <;> rfl
    have hR : ([v0, v1, v2, v3, v4, v5] : List (Fin n))[j.val]'(by simp [j.isLt]) = f j := by fin_cases j <;> rfl
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by rw [hL, hR, hij]))
  exact hno6 ⟨⟨⟨f, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycleGraph] at hij
    all_goals first
      | exact absurd hij (by decide)
      | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
      | exact h34 | exact h34.symm | exact h45 | exact h45.symm | exact h50 | exact h50.symm⟩, hf_inj⟩⟩

private lemma no_c8 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hno8 : ¬ cycleGraph 8 ⊑ G)
    {v0 v1 v2 v3 v4 v5 v6 v7 : Fin n}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnodup : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n)).Nodup) : False := by
  let f : Fin 8 → Fin n := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hL : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n))[i.val]'(by simp [i.isLt]) = f i := by fin_cases i <;> rfl
    have hR : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n))[j.val]'(by simp [j.isLt]) = f j := by fin_cases j <;> rfl
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by rw [hL, hR, hij]))
  exact hno8 ⟨⟨⟨f, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycleGraph] at hij
    all_goals first
      | exact absurd hij (by decide)
      | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
      | exact h34 | exact h34.symm | exact h45 | exact h45.symm | exact h56 | exact h56.symm
      | exact h67 | exact h67.symm | exact h70 | exact h70.symm⟩, hf_inj⟩⟩

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn75 G _ _ hmin3 _ hind _ htri hno4 hno5 hno6 hno8 _ _ _ _ _ _ _ _ hdeg7
  exfalso
  rcases hdeg7 with ⟨r, hr7⟩
  have hdeg_ge3 : ∀ x : Fin n, 3 ≤ G.degree x := fun x => le_trans hmin3 (G.minDegree_le_degree x)
  have hcommon : ∀ a b, a ≠ b → ∀ c1 c2,
      G.Adj a c1 → G.Adj b c1 → G.Adj a c2 → G.Adj b c2 → c1 = c2 := by
    intro a b hab c1 c2 ha1 hb1 ha2 hb2
    have h1 : c1 ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
      mem_inter.mpr ⟨(mem_neighborFinset G a c1).mpr ha1, (mem_neighborFinset G b c1).mpr hb1⟩
    have h2 : c2 ∈ (G.neighborFinset a) ∩ G.neighborFinset b :=
      mem_inter.mpr ⟨(mem_neighborFinset G a c2).mpr ha2, (mem_neighborFinset G b c2).mpr hb2⟩
    exact Finset.card_le_one.mp (hno4 a b hab) c1 h1 c2 h2
  -- Layer 1: N1 = G.neighborFinset r
  let N1 := G.neighborFinset r
  have hN1_ge7 : 7 ≤ N1.card := by simpa [N1, G.card_neighborFinset_eq_degree] using hr7
  have hr_not_N1 : r ∉ N1 := fun h => ((mem_neighborFinset G r r).mp h).ne rfl
  have hN1_deg3 : ∀ u ∈ N1, G.degree u = 3 := fun u hu => by
    rcases hind ((mem_neighborFinset G r u).mp hu) with h | h
    · omega
    · exact h
  have hN1_indep : ∀ a ∈ N1, ∀ b ∈ N1, ¬ G.Adj a b := fun a ha b hb hab =>
    htri r a b ((mem_neighborFinset G r a).mp ha) hab ((mem_neighborFinset G r b).mp hb).symm
  -- Layer 2: T2 u = (G.neighborFinset u).erase r, N2 = N1.biUnion T2
  let T2 (u : Fin n) := (G.neighborFinset u).erase r
  have hT2_card : ∀ u ∈ N1, (T2 u).card = 2 := fun u hu => by
    have hr_in : r ∈ G.neighborFinset u := (mem_neighborFinset G u r).mpr ((mem_neighborFinset G r u).mp hu).symm
    have h := card_erase_of_mem hr_in
    rw [G.card_neighborFinset_eq_degree, hN1_deg3 u hu] at h; exact h
  have hT2_not_r : ∀ u ∈ N1, ∀ w ∈ T2 u, w ≠ r := fun _ _ _ hw => (mem_erase.mp hw).1
  have hT2_not_N1 : ∀ u ∈ N1, ∀ w ∈ T2 u, w ∉ N1 := fun u hu w hw hw1 =>
    hN1_indep u hu w hw1 ((mem_neighborFinset G u w).mp (mem_of_mem_erase hw))
  have hT2_uniq : ∀ u1 ∈ N1, ∀ u2 ∈ N1, ∀ w ∈ T2 u1, w ∈ T2 u2 → u1 = u2 := fun u1 hu1 u2 hu2 w hw1 hw2 => by
    by_contra hne
    have hwr := hcommon r w (hT2_not_r u1 hu1 w hw1).symm u1 u2
      ((mem_neighborFinset G r u1).mp hu1) ((mem_neighborFinset G u1 w).mp (mem_of_mem_erase hw1)).symm
      ((mem_neighborFinset G r u2).mp hu2) ((mem_neighborFinset G u2 w).mp (mem_of_mem_erase hw2)).symm
    exact hne hwr
  let N2 := N1.biUnion T2
  have hN2_card : N2.card = 2 * N1.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hT2_card, Finset.sum_const, smul_eq_mul]; ring
    · intro u1 hu1 u2 hu2 hne; rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2; exact hne (hT2_uniq u1 hu1 u2 hu2 w hw1 hw2)
  -- Layer 3: T3 u w = (G.neighborFinset w).erase u, B3 u = (T2 u).biUnion (T3 u), N3 = N1.biUnion B3
  let T3 (u w : Fin n) := (G.neighborFinset w).erase u
  let B3 (u : Fin n) := (T2 u).biUnion (T3 u)
  let N3 := N1.biUnion B3
  have hT3_ge2 : ∀ u ∈ N1, ∀ w ∈ T2 u, 2 ≤ (T3 u w).card := fun u _ w hw => by
    have hu_in : u ∈ G.neighborFinset w := (mem_neighborFinset G w u).mpr ((mem_neighborFinset G u w).mp (mem_of_mem_erase hw)).symm
    have h : (T3 u w).card = G.degree w - 1 := by simpa [T3, G.card_neighborFinset_eq_degree] using card_erase_of_mem hu_in
    have h3 := hdeg_ge3 w; omega
  have hT3_not_r : ∀ u ∈ N1, ∀ w ∈ T2 u, ∀ x ∈ T3 u w, x ≠ r := fun u hu w hw x hx hxr =>
    hT2_not_N1 u hu w hw ((mem_neighborFinset G r w).mpr (hxr ▸ ((mem_neighborFinset G w x).mp (mem_of_mem_erase hx))).symm)
  have hT3_not_N1 : ∀ u ∈ N1, ∀ w ∈ T2 u, ∀ x ∈ T3 u w, x ∉ N1 := fun u hu w hw x hx hx1 => by
    have hux : x ≠ u := (mem_erase.mp hx).1
    have hrw := hcommon r w (hT2_not_r u hu w hw).symm u x
      ((mem_neighborFinset G r u).mp hu) ((mem_neighborFinset G u w).mp (mem_of_mem_erase hw)).symm
      ((mem_neighborFinset G r x).mp hx1) ((mem_neighborFinset G w x).mp (mem_of_mem_erase hx))
    exact hux hrw.symm
  have hT3_not_N2 : ∀ u ∈ N1, ∀ w ∈ T2 u, ∀ x ∈ T3 u w, x ∉ N2 := fun u hu w hw x hx hx2 => by
    rcases mem_biUnion.mp hx2 with ⟨u', hu', hxu'⟩
    by_cases huu' : u = u'
    · subst huu'
      exact htri u w x ((mem_neighborFinset G u w).mp (mem_of_mem_erase hw))
        ((mem_neighborFinset G w x).mp (mem_of_mem_erase hx))
        ((mem_neighborFinset G u x).mp (mem_of_mem_erase hxu')).symm
    · have hnodup : ([r, u, w, x, u'] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨((mem_neighborFinset G r u).mp hu).ne, (hT2_not_r u hu w hw).symm, (hT3_not_r u hu w hw x hx).symm, ((mem_neighborFinset G r u').mp hu').ne⟩,
          ⟨((mem_neighborFinset G u w).mp (mem_of_mem_erase hw)).ne, fun h => hT3_not_N1 u hu w hw x hx (h ▸ hu), huu'⟩,
          ⟨((mem_neighborFinset G w x).mp (mem_of_mem_erase hx)).ne, fun h => hT2_not_N1 u hu w hw (h ▸ hu')⟩,
          fun h => hT3_not_N1 u hu w hw x hx (h ▸ hu')⟩
      exact no_c5 hno5 ((mem_neighborFinset G r u).mp hu) ((mem_neighborFinset G u w).mp (mem_of_mem_erase hw))
        ((mem_neighborFinset G w x).mp (mem_of_mem_erase hx)) ((mem_neighborFinset G u' x).mp (mem_of_mem_erase hxu')).symm
        ((mem_neighborFinset G r u').mp hu').symm hnodup
  have hT3_uniq_same_u : ∀ u ∈ N1, ∀ w1 ∈ T2 u, ∀ w2 ∈ T2 u, ∀ x ∈ T3 u w1, x ∈ T3 u w2 → w1 = w2 := by
    intro u hu w1 hw1 w2 hw2 x hx1 hx2
    by_contra hne
    have hux : u ≠ x := fun h => hT3_not_N1 u hu w1 hw1 x hx1 (h ▸ hu)
    exact hne (hcommon u x hux w1 w2
      ((mem_neighborFinset G u w1).mp (mem_of_mem_erase hw1)) ((mem_neighborFinset G w1 x).mp (mem_of_mem_erase hx1)).symm
      ((mem_neighborFinset G u w2).mp (mem_of_mem_erase hw2)) ((mem_neighborFinset G w2 x).mp (mem_of_mem_erase hx2)).symm)
  have hB3_uniq : ∀ u1 ∈ N1, ∀ u2 ∈ N1, ∀ x ∈ B3 u1, x ∈ B3 u2 → u1 = u2 := by
    intro u1 hu1 u2 hu2 x hx1 hx2
    by_contra hne
    rcases mem_biUnion.mp hx1 with ⟨w1, hw1, hxw1⟩
    rcases mem_biUnion.mp hx2 with ⟨w2, hw2, hxw2⟩
    have hw12 : w1 ≠ w2 := fun h => hne (hT2_uniq u1 hu1 u2 hu2 w1 hw1 (h ▸ hw2))
    have hnodup : ([r, u1, w1, x, w2, u2] : List (Fin n)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨((mem_neighborFinset G r u1).mp hu1).ne, (hT2_not_r u1 hu1 w1 hw1).symm, (hT3_not_r u1 hu1 w1 hw1 x hxw1).symm,
          (hT2_not_r u2 hu2 w2 hw2).symm, ((mem_neighborFinset G r u2).mp hu2).ne⟩,
        ⟨((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1)).ne, fun h => hT3_not_N1 u1 hu1 w1 hw1 x hxw1 (h ▸ hu1),
          fun h => hT2_not_N1 u2 hu2 w2 hw2 (h ▸ hu1), hne⟩,
        ⟨((mem_neighborFinset G w1 x).mp (mem_of_mem_erase hxw1)).ne, hw12, fun h => hT2_not_N1 u1 hu1 w1 hw1 (h ▸ hu2)⟩,
        ⟨((mem_neighborFinset G w2 x).mp (mem_of_mem_erase hxw2)).ne.symm, fun h => hT3_not_N1 u1 hu1 w1 hw1 x hxw1 (h ▸ hu2)⟩,
        ((mem_neighborFinset G u2 w2).mp (mem_of_mem_erase hw2)).ne.symm⟩
    exact no_c6 hno6 ((mem_neighborFinset G r u1).mp hu1) ((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1))
      ((mem_neighborFinset G w1 x).mp (mem_of_mem_erase hxw1)) ((mem_neighborFinset G w2 x).mp (mem_of_mem_erase hxw2)).symm
      ((mem_neighborFinset G u2 w2).mp (mem_of_mem_erase hw2)).symm ((mem_neighborFinset G r u2).mp hu2).symm hnodup
  have hB3_ge4 : ∀ u ∈ N1, 4 ≤ (B3 u).card := fun u hu => by
    rw [Finset.card_biUnion]
    · calc 4 = ∑ _w ∈ T2 u, 2 := by rw [Finset.sum_const, smul_eq_mul, hT2_card u hu]
        _ ≤ ∑ w ∈ T2 u, (T3 u w).card := Finset.sum_le_sum fun w hw => hT3_ge2 u hu w hw
    · intro w1 hw1 w2 hw2 hne; rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2; exact hne (hT3_uniq_same_u u hu w1 hw1 w2 hw2 x hx1 hx2)
  have hN3_ge : 4 * N1.card ≤ N3.card := by
    rw [Finset.card_biUnion]
    · calc 4 * N1.card = ∑ _u ∈ N1, 4 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ u ∈ N1, (B3 u).card := Finset.sum_le_sum hB3_ge4
    · intro u1 hu1 u2 hu2 hne; rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2; exact hne (hB3_uniq u1 hu1 u2 hu2 x hx1 hx2)
  -- No edges inside B3 u (C3 or C5)
  have hB3_indep : ∀ u ∈ N1, ∀ x ∈ B3 u, ∀ y ∈ B3 u, ¬ G.Adj x y := by
    intro u hu x hx y hy hxy
    rcases mem_biUnion.mp hx with ⟨wx, hwx, hxwx⟩
    rcases mem_biUnion.mp hy with ⟨wy, hwy, hywy⟩
    by_cases hw : wx = wy
    · subst hw
      exact htri wx x y ((mem_neighborFinset G wx x).mp (mem_of_mem_erase hxwx)) hxy
        ((mem_neighborFinset G wx y).mp (mem_of_mem_erase hywy)).symm
    · have hnodup : ([u, wx, x, y, wy] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨((mem_neighborFinset G u wx).mp (mem_of_mem_erase hwx)).ne, fun h => hT3_not_N1 u hu wx hwx x hxwx (h ▸ hu),
            fun h => hT3_not_N1 u hu wy hwy y hywy (h ▸ hu), ((mem_neighborFinset G u wy).mp (mem_of_mem_erase hwy)).ne⟩,
          ⟨((mem_neighborFinset G wx x).mp (mem_of_mem_erase hxwx)).ne, fun h => hT3_not_N2 u hu wy hwy y hywy (h ▸ mem_biUnion.mpr ⟨u, hu, hwx⟩), hw⟩,
          ⟨hxy.ne, fun h => hT3_not_N2 u hu wx hwx x hxwx (h ▸ mem_biUnion.mpr ⟨u, hu, hwy⟩)⟩,
          ((mem_neighborFinset G wy y).mp (mem_of_mem_erase hywy)).ne.symm⟩
      exact no_c5 hno5 ((mem_neighborFinset G u wx).mp (mem_of_mem_erase hwx)) ((mem_neighborFinset G wx x).mp (mem_of_mem_erase hxwx))
        hxy ((mem_neighborFinset G wy y).mp (mem_of_mem_erase hywy)).symm ((mem_neighborFinset G u wy).mp (mem_of_mem_erase hwy)).symm hnodup
  -- Key lemma: every x ∈ N3 has at most 1 neighbor in N3 (else C4, C6, or C8!)
  have hN3_nbr_le1 : ∀ x ∈ N3, (G.neighborFinset x ∩ N3).card ≤ 1 := by
    intro x hx
    rw [Finset.card_le_one]
    intro y1 hy1 y2 hy2
    by_contra hne
    have hxy1 : G.Adj x y1 := (mem_neighborFinset G x y1).mp (mem_inter.mp hy1).1
    have hxy2 : G.Adj x y2 := (mem_neighborFinset G x y2).mp (mem_inter.mp hy2).1
    rcases mem_biUnion.mp hx with ⟨ux, hux, hxB⟩
    rcases mem_biUnion.mp hxB with ⟨wx, hwx, hxwx⟩
    rcases mem_biUnion.mp (mem_inter.mp hy1).2 with ⟨u1, hu1, hy1B⟩
    rcases mem_biUnion.mp hy1B with ⟨w1, hw1, hy1w1⟩
    rcases mem_biUnion.mp (mem_inter.mp hy2).2 with ⟨u2, hu2, hy2B⟩
    rcases mem_biUnion.mp hy2B with ⟨w2, hw2, hy2w2⟩
    have hxu1 : ux ≠ u1 := fun h => hB3_indep ux hux x hxB y1 (h ▸ hy1B) hxy1
    have hxu2 : ux ≠ u2 := fun h => hB3_indep ux hux x hxB y2 (h ▸ hy2B) hxy2
    by_cases hu12 : u1 = u2
    · subst hu12
      by_cases hw12 : w1 = w2
      · subst hw12
        have hxw1 : x ≠ w1 := fun h => hT3_not_N2 ux hux wx hwx x hxwx (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩)
        exact hne (hcommon x w1 hxw1 y1 y2 hxy1 ((mem_neighborFinset G w1 y1).mp (mem_of_mem_erase hy1w1))
          hxy2 ((mem_neighborFinset G w1 y2).mp (mem_of_mem_erase hy2w2)))
      · have hnodup : ([u1, w1, y1, x, y2, w2] : List (Fin n)).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1)).ne, fun h => hT3_not_N1 u1 hu1 w1 hw1 y1 hy1w1 (h ▸ hu1),
              fun h => hT3_not_N1 ux hux wx hwx x hxwx (h ▸ hu1), fun h => hT3_not_N1 u1 hu1 w2 hw2 y2 hy2w2 (h ▸ hu1),
              ((mem_neighborFinset G u1 w2).mp (mem_of_mem_erase hw2)).ne⟩,
            ⟨((mem_neighborFinset G w1 y1).mp (mem_of_mem_erase hy1w1)).ne, fun h => hT3_not_N2 ux hux wx hwx x hxwx (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩),
              fun h => hT3_not_N2 u1 hu1 w2 hw2 y2 hy2w2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩), hw12⟩,
            ⟨hxy1.symm.ne, hne, fun h => hT3_not_N2 u1 hu1 w1 hw1 y1 hy1w1 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw2⟩)⟩,
            ⟨hxy2.ne, fun h => hT3_not_N2 ux hux wx hwx x hxwx (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw2⟩)⟩,
            ((mem_neighborFinset G w2 y2).mp (mem_of_mem_erase hy2w2)).ne.symm⟩
        exact no_c6 hno6 ((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1)) ((mem_neighborFinset G w1 y1).mp (mem_of_mem_erase hy1w1))
          hxy1.symm hxy2 ((mem_neighborFinset G w2 y2).mp (mem_of_mem_erase hy2w2)).symm ((mem_neighborFinset G u1 w2).mp (mem_of_mem_erase hw2)).symm hnodup
    · have hw12 : w1 ≠ w2 := fun h => hu12 (hT2_uniq u1 hu1 u2 hu2 w1 hw1 (h ▸ hw2))
      have hnodup : ([r, u1, w1, y1, x, y2, w2, u2] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨((mem_neighborFinset G r u1).mp hu1).ne, (hT2_not_r u1 hu1 w1 hw1).symm, (hT3_not_r u1 hu1 w1 hw1 y1 hy1w1).symm,
            (hT3_not_r ux hux wx hwx x hxwx).symm, (hT3_not_r u2 hu2 w2 hw2 y2 hy2w2).symm, (hT2_not_r u2 hu2 w2 hw2).symm, ((mem_neighborFinset G r u2).mp hu2).ne⟩,
          ⟨((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1)).ne, fun h => hT3_not_N1 u1 hu1 w1 hw1 y1 hy1w1 (h ▸ hu1),
            fun h => hT3_not_N1 ux hux wx hwx x hxwx (h ▸ hu1), fun h => hT3_not_N1 u2 hu2 w2 hw2 y2 hy2w2 (h ▸ hu1),
            fun h => hT2_not_N1 u2 hu2 w2 hw2 (h ▸ hu1), hu12⟩,
          ⟨((mem_neighborFinset G w1 y1).mp (mem_of_mem_erase hy1w1)).ne, fun h => hT3_not_N2 ux hux wx hwx x hxwx (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩),
            fun h => hT3_not_N2 u2 hu2 w2 hw2 y2 hy2w2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩), hw12, fun h => hT2_not_N1 u1 hu1 w1 hw1 (h ▸ hu2)⟩,
          ⟨hxy1.symm.ne, hne, fun h => hT3_not_N2 u1 hu1 w1 hw1 y1 hy1w1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩),
            fun h => hT3_not_N1 u1 hu1 w1 hw1 y1 hy1w1 (h ▸ hu2)⟩,
          ⟨hxy2.ne, fun h => hT3_not_N2 ux hux wx hwx x hxwx (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩),
            fun h => hT3_not_N1 ux hux wx hwx x hxwx (h ▸ hu2)⟩,
          ⟨((mem_neighborFinset G w2 y2).mp (mem_of_mem_erase hy2w2)).ne.symm, fun h => hT3_not_N1 u2 hu2 w2 hw2 y2 hy2w2 (h ▸ hu2)⟩,
          ((mem_neighborFinset G u2 w2).mp (mem_of_mem_erase hw2)).ne.symm⟩
      exact no_c8 hno8 ((mem_neighborFinset G r u1).mp hu1) ((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1))
        ((mem_neighborFinset G w1 y1).mp (mem_of_mem_erase hy1w1)) hxy1.symm hxy2
        ((mem_neighborFinset G w2 y2).mp (mem_of_mem_erase hy2w2)).symm ((mem_neighborFinset G u2 w2).mp (mem_of_mem_erase hw2)).symm
        ((mem_neighborFinset G r u2).mp hu2).symm hnodup
  -- Layer 4: Base = {r} ∪ N1 ∪ N2 ∪ N3, N4 = univ  Base
  let Base := ({r} : Finset (Fin n)) ∪ N1 ∪ N2 ∪ N3
  let N4 := (Finset.univ : Finset (Fin n)) \ Base
  have hBase_card : Base.card = 1 + N1.card + N2.card + N3.card := by
    have hd1 : Disjoint ({r} : Finset (Fin n)) N1 := by simp [hr_not_N1]
    have hd2 : Disjoint ({r} ∪ N1) N2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases mem_biUnion.mp h2 with ⟨u, hu, hwu⟩
      simp only [mem_union, mem_singleton] at h1
      rcases h1 with rfl | h1
      · exact hT2_not_r u hu x hwu rfl
      · exact hT2_not_N1 u hu x hwu h1
    have hd3 : Disjoint ({r} ∪ N1 ∪ N2) N3 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases mem_biUnion.mp h2 with ⟨u, hu, hxu⟩; rcases mem_biUnion.mp hxu with ⟨w, hw, hxw⟩
      simp only [mem_union, mem_singleton] at h1
      rcases h1 with (rfl | h1) | h1
      · exact hT3_not_r u hu w hw x hxw rfl
      · exact hT3_not_N1 u hu w hw x hxw h1
      · exact hT3_not_N2 u hu w hw x hxw h1
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]
  -- Every x ∈ N3 has at least 1 neighbor in N4
  have hN3_has_N4 : ∀ x ∈ N3, ∃ y ∈ N4, G.Adj x y := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨u, hu, hxB⟩
    rcases mem_biUnion.mp hxB with ⟨w, hw, hxw⟩
    have hw_in : w ∈ G.neighborFinset x := (mem_neighborFinset G x w).mpr ((mem_neighborFinset G w x).mp (mem_of_mem_erase hxw)).symm
    have hsub : (G.neighborFinset x).erase w ⊆ (G.neighborFinset x ∩ N3) ∪ (G.neighborFinset x ∩ N4) := by
      intro y hy
      have hyw : y ≠ w := (mem_erase.mp hy).1
      have hxy : G.Adj x y := (mem_neighborFinset G x y).mp (mem_of_mem_erase hy)
      by_cases hy4 : y ∈ N4
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_of_mem_erase hy, hy4⟩)
      · have hyB : y ∈ Base := by
          by_contra hnb; exact hy4 (mem_sdiff.mpr ⟨mem_univ y, hnb⟩)
        simp only [Base, mem_union, mem_singleton] at hyB
        rcases hyB with (((hyr | hy1) | hy2) | hy3)
        · exact absurd ((mem_neighborFinset G r x).mpr (hyr ▸ hxy).symm) (hT3_not_N1 u hu w hw x hxw)
        · by_cases hyu : y = u
          · exact absurd (hyu ▸ hxy) (htri u w x ((mem_neighborFinset G u w).mp (mem_of_mem_erase hw)) ((mem_neighborFinset G w x).mp (mem_of_mem_erase hxw)))
          · have hnodup : ([r, u, w, x, y] : List (Fin n)).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨((mem_neighborFinset G r u).mp hu).ne, (hT2_not_r u hu w hw).symm, (hT3_not_r u hu w hw x hxw).symm, ((mem_neighborFinset G r y).mp hy1).ne⟩,
                ⟨((mem_neighborFinset G u w).mp (mem_of_mem_erase hw)).ne, fun h => hT3_not_N1 u hu w hw x hxw (h ▸ hu), Ne.symm hyu⟩,
                ⟨((mem_neighborFinset G w x).mp (mem_of_mem_erase hxw)).ne, fun h => hT2_not_N1 u hu w hw (h ▸ hy1)⟩,
                hxy.ne⟩
            exact absurd (no_c5 hno5 ((mem_neighborFinset G r u).mp hu) ((mem_neighborFinset G u w).mp (mem_of_mem_erase hw))
              ((mem_neighborFinset G w x).mp (mem_of_mem_erase hxw)) hxy ((mem_neighborFinset G r y).mp hy1).symm hnodup) id
        · rcases mem_biUnion.mp hy2 with ⟨u', hu', hyu'⟩
          by_cases huu' : u = u'
          · subst huu'
            have hux : u ≠ x := fun h => hT3_not_N1 u hu w hw x hxw (h ▸ hu)
            exact absurd (hcommon u x hux w y ((mem_neighborFinset G u w).mp (mem_of_mem_erase hw)) ((mem_neighborFinset G w x).mp (mem_of_mem_erase hxw)).symm
              ((mem_neighborFinset G u y).mp (mem_of_mem_erase hyu')) hxy) hyw.symm
          · have hnodup : ([r, u, w, x, y, u'] : List (Fin n)).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨((mem_neighborFinset G r u).mp hu).ne, (hT2_not_r u hu w hw).symm, (hT3_not_r u hu w hw x hxw).symm,
                  (hT2_not_r u' hu' y hyu').symm, ((mem_neighborFinset G r u').mp hu').ne⟩,
                ⟨((mem_neighborFinset G u w).mp (mem_of_mem_erase hw)).ne, fun h => hT3_not_N1 u hu w hw x hxw (h ▸ hu),
                  fun h => hT2_not_N1 u' hu' y hyu' (h ▸ hu), huu'⟩,
                ⟨((mem_neighborFinset G w x).mp (mem_of_mem_erase hxw)).ne, hyw.symm, fun h => hT2_not_N1 u hu w hw (h ▸ hu')⟩,
                ⟨hxy.ne, fun h => hT3_not_N1 u hu w hw x hxw (h ▸ hu')⟩,
                ((mem_neighborFinset G u' y).mp (mem_of_mem_erase hyu')).ne.symm⟩
            exact absurd (no_c6 hno6 ((mem_neighborFinset G r u).mp hu) ((mem_neighborFinset G u w).mp (mem_of_mem_erase hw))
              ((mem_neighborFinset G w x).mp (mem_of_mem_erase hxw)) hxy ((mem_neighborFinset G u' y).mp (mem_of_mem_erase hyu')).symm
              ((mem_neighborFinset G r u').mp hu').symm hnodup) id
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_of_mem_erase hy, hy3⟩)
    have hcard_le := le_trans (card_le_card hsub) (card_union_le _ _)
    have her := card_erase_of_mem hw_in
    rw [G.card_neighborFinset_eq_degree] at her
    have h3 := hdeg_ge3 x
    have h1 := hN3_nbr_le1 x hx
    have hpos : 0 < (G.neighborFinset x ∩ N4).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨y, hy⟩
    exact ⟨y, (mem_inter.mp hy).2, (mem_neighborFinset G x y).mp (mem_inter.mp hy).1⟩
  -- Choose one N4 neighbor per x ∈ N3 and show injectivity (else C4, C6, or C8)
  classical
  choose f hfN4 hfAdj using hN3_has_N4
  have hN3_le_N4 : N3.card ≤ N4.card := by
    apply Finset.card_le_card_of_injOn (fun x => if h : x ∈ N3 then f x h else r)
    · intro x hx
      simp only [Finset.mem_coe] at hx ⊢
      rw [dif_pos hx]; exact hfN4 x hx
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_coe] at hx1 hx2
      dsimp only at heq
      rw [dif_pos hx1, dif_pos hx2] at heq
      by_contra hne
      let y := f x1 hx1
      have hyN4 : y ∈ N4 := hfN4 x1 hx1
      have hx1y : G.Adj x1 y := hfAdj x1 hx1
      have hx2y : G.Adj x2 y := by simpa [y, heq] using hfAdj x2 hx2
      have hy_not_r : y ≠ r := fun h => (mem_sdiff.mp hyN4).2 (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton.mpr h))))
      have hy_not_N1 : y ∉ N1 := fun h => (mem_sdiff.mp hyN4).2 (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      have hy_not_N2 : y ∉ N2 := fun h => (mem_sdiff.mp hyN4).2 (mem_union_left _ (mem_union_right _ h))
      rcases mem_biUnion.mp hx1 with ⟨u1, hu1, h1B⟩; rcases mem_biUnion.mp h1B with ⟨w1, hw1, hx1w1⟩
      rcases mem_biUnion.mp hx2 with ⟨u2, hu2, h2B⟩; rcases mem_biUnion.mp h2B with ⟨w2, hw2, hx2w2⟩
      by_cases hw : w1 = w2
      · subst hw
        exact hne (hcommon w1 y (fun h => hy_not_N2 (h.symm ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩)) x1 x2
          ((mem_neighborFinset G w1 x1).mp (mem_of_mem_erase hx1w1)) hx1y.symm
          ((mem_neighborFinset G w1 x2).mp (mem_of_mem_erase hx2w2)) hx2y.symm)
      · by_cases hu : u1 = u2
        · subst hu
          have hnodup : ([u1, w1, x1, y, x2, w2] : List (Fin n)).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1)).ne, fun h => hT3_not_N1 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ hu1),
                fun h => hy_not_N1 (h ▸ hu1), fun h => hT3_not_N1 u1 hu1 w2 hw2 x2 hx2w2 (h ▸ hu1),
                ((mem_neighborFinset G u1 w2).mp (mem_of_mem_erase hw2)).ne⟩,
              ⟨((mem_neighborFinset G w1 x1).mp (mem_of_mem_erase hx1w1)).ne, fun h => hy_not_N2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩),
                fun h => hT3_not_N2 u1 hu1 w2 hw2 x2 hx2w2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩), hw⟩,
              ⟨hx1y.ne, hne, fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw2⟩)⟩,
              ⟨hx2y.ne.symm, fun h => hy_not_N2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw2⟩)⟩,
              ((mem_neighborFinset G w2 x2).mp (mem_of_mem_erase hx2w2)).ne.symm⟩
          exact no_c6 hno6 ((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1)) ((mem_neighborFinset G w1 x1).mp (mem_of_mem_erase hx1w1))
            hx1y hx2y.symm ((mem_neighborFinset G w2 x2).mp (mem_of_mem_erase hx2w2)).symm ((mem_neighborFinset G u1 w2).mp (mem_of_mem_erase hw2)).symm hnodup
        · have hnodup : ([r, u1, w1, x1, y, x2, w2, u2] : List (Fin n)).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨((mem_neighborFinset G r u1).mp hu1).ne, (hT2_not_r u1 hu1 w1 hw1).symm, (hT3_not_r u1 hu1 w1 hw1 x1 hx1w1).symm,
                hy_not_r.symm, (hT3_not_r u2 hu2 w2 hw2 x2 hx2w2).symm, (hT2_not_r u2 hu2 w2 hw2).symm, ((mem_neighborFinset G r u2).mp hu2).ne⟩,
              ⟨((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1)).ne, fun h => hT3_not_N1 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ hu1),
                fun h => hy_not_N1 (h ▸ hu1), fun h => hT3_not_N1 u2 hu2 w2 hw2 x2 hx2w2 (h ▸ hu1),
                fun h => hT2_not_N1 u2 hu2 w2 hw2 (h ▸ hu1), hu⟩,
              ⟨((mem_neighborFinset G w1 x1).mp (mem_of_mem_erase hx1w1)).ne, fun h => hy_not_N2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩),
                fun h => hT3_not_N2 u2 hu2 w2 hw2 x2 hx2w2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩), hw,
                fun h => hT2_not_N1 u1 hu1 w1 hw1 (h ▸ hu2)⟩,
              ⟨hx1y.ne, hne, fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩),
                fun h => hT3_not_N1 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ hu2)⟩,
              ⟨hx2y.ne.symm, fun h => hy_not_N2 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩), fun h => hy_not_N1 (h ▸ hu2)⟩,
              ⟨((mem_neighborFinset G w2 x2).mp (mem_of_mem_erase hx2w2)).ne.symm, fun h => hT3_not_N1 u2 hu2 w2 hw2 x2 hx2w2 (h ▸ hu2)⟩,
              ((mem_neighborFinset G u2 w2).mp (mem_of_mem_erase hw2)).ne.symm⟩
          exact no_c8 hno8 ((mem_neighborFinset G r u1).mp hu1) ((mem_neighborFinset G u1 w1).mp (mem_of_mem_erase hw1))
            ((mem_neighborFinset G w1 x1).mp (mem_of_mem_erase hx1w1)) hx1y hx2y.symm
            ((mem_neighborFinset G w2 x2).mp (mem_of_mem_erase hx2w2)).symm ((mem_neighborFinset G u2 w2).mp (mem_of_mem_erase hw2)).symm
            ((mem_neighborFinset G r u2).mp hu2).symm hnodup
  have huniv_split := card_union_of_disjoint (disjoint_sdiff : Disjoint Base (Finset.univ \ Base))
  rw [union_sdiff_of_subset (subset_univ Base), Finset.card_univ, Fintype.card_fin] at huniv_split
  have hN4_eq : (Finset.univ \ Base).card = N4.card := rfl
  omega
