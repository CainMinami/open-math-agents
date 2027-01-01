import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1_H1_R1

/-
Direct proof of `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1`:
Any nonempty induced 3-regular subgraph `G[S]` avoiding C3, C4, C5, C6, and C8 satisfies `36 ≤ S.card`:
1. The 3-hop shell bound from any `v ∈ S` gives `34 ≤ S.card`.
2. Handshaking on `G[S]` (`3 * S.card = 2 * |E_lt|`) forces `S.card % 2 = 0`, ruling out `S.card = 35`.
3. If `S.card = 34`, then every `v ∈ S` has `E3(v).card = 12` ordered `N3`–`N3` pairs, which are in
   bijection with rooted oriented 7-cycles in `S` starting at `v`. Summing over `v ∈ S` gives
   `34 * 12 = 408` rooted oriented 7-cycles, contradicting divisibility by 7.
-/

open SimpleGraph Finset

private lemma no_c5_in_S {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hno : ∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S)
    {v0 v1 v2 v3 v4 : Fin n}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4) (h40 : G.Adj v4 v0)
    (hS : v0 ∈ S ∧ v1 ∈ S ∧ v2 ∈ S ∧ v3 ∈ S ∧ v4 ∈ S)
    (hnodup : ([v0, v1, v2, v3, v4] : List (Fin n)).Nodup) : False := by
  let f : Fin 5 → Fin n := ![v0, v1, v2, v3, v4]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hL : ([v0, v1, v2, v3, v4] : List (Fin n))[i.val]'(by simp [i.isLt]) = f i := by fin_cases i <;> rfl
    have hR : ([v0, v1, v2, v3, v4] : List (Fin n))[j.val]'(by simp [j.isLt]) = f j := by fin_cases j <;> rfl
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by rw [hL, hR, hij]))
  let c : (cycleGraph 5).Copy G := ⟨⟨f, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycleGraph] at hij
    all_goals first
      | exact absurd hij (by decide)
      | exact h01 | exact h01.symm | exact h12 | exact h12.symm
      | exact h23 | exact h23.symm | exact h34 | exact h34.symm | exact h40 | exact h40.symm⟩, hf_inj⟩
  rcases hno 5 (by decide) c with ⟨i, hi⟩
  fin_cases i <;> simp [c, f, hS] at hi

private lemma no_c6_in_S {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hno : ∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S)
    {v0 v1 v2 v3 v4 v5 : Fin n}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0)
    (hS : v0 ∈ S ∧ v1 ∈ S ∧ v2 ∈ S ∧ v3 ∈ S ∧ v4 ∈ S ∧ v5 ∈ S)
    (hnodup : ([v0, v1, v2, v3, v4, v5] : List (Fin n)).Nodup) : False := by
  let f : Fin 6 → Fin n := ![v0, v1, v2, v3, v4, v5]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hL : ([v0, v1, v2, v3, v4, v5] : List (Fin n))[i.val]'(by simp [i.isLt]) = f i := by fin_cases i <;> rfl
    have hR : ([v0, v1, v2, v3, v4, v5] : List (Fin n))[j.val]'(by simp [j.isLt]) = f j := by fin_cases j <;> rfl
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by rw [hL, hR, hij]))
  let c : (cycleGraph 6).Copy G := ⟨⟨f, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycleGraph] at hij
    all_goals first
      | exact absurd hij (by decide)
      | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
      | exact h34 | exact h34.symm | exact h45 | exact h45.symm | exact h50 | exact h50.symm⟩, hf_inj⟩
  rcases hno 6 (by decide) c with ⟨i, hi⟩
  fin_cases i <;> simp [c, f, hS] at hi

private lemma no_c8_in_S {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hno : ∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S)
    {v0 v1 v2 v3 v4 v5 v6 v7 : Fin n}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hS : v0 ∈ S ∧ v1 ∈ S ∧ v2 ∈ S ∧ v3 ∈ S ∧ v4 ∈ S ∧ v5 ∈ S ∧ v6 ∈ S ∧ v7 ∈ S)
    (hnodup : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n)).Nodup) : False := by
  let f : Fin 8 → Fin n := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hL : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n))[i.val]'(by simp [i.isLt]) = f i := by fin_cases i <;> rfl
    have hR : ([v0, v1, v2, v3, v4, v5, v6, v7] : List (Fin n))[j.val]'(by simp [j.isLt]) = f j := by fin_cases j <;> rfl
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by rw [hL, hR, hij]))
  let c : (cycleGraph 8).Copy G := ⟨⟨f, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycleGraph] at hij
    all_goals first
      | exact absurd hij (by decide)
      | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
      | exact h34 | exact h34.symm | exact h45 | exact h45.symm | exact h56 | exact h56.symm
      | exact h67 | exact h67.symm | exact h70 | exact h70.symm⟩, hf_inj⟩
  rcases hno 8 (by decide) c with ⟨i, hi⟩
  fin_cases i <;> simp [c, f, hS] at hi


private lemma even_card_of_cubic_induced {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} (hdeg : ∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3) :
    S.card % 2 = 0 := by
  let E := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have hE_card : E.card = 3 * S.card := by
    have hbi : E = S.biUnion (fun v => ((G.neighborFinset v) ∩ S).image (fun w => (v, w))) := by
      ext ⟨a, b⟩
      simp only [E, mem_filter, mem_product, mem_biUnion, mem_image, mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩; exact ⟨a, ha, b, ⟨hab, hb⟩, rfl⟩
      · rintro ⟨a', ha', b', ⟨hab', hb'⟩, h⟩; cases h; exact ⟨⟨ha', hb'⟩, hab'⟩
    rw [hbi, Finset.card_biUnion]
    · calc ∑ v ∈ S, (((G.neighborFinset v) ∩ S).image (fun w => (v, w))).card
          = ∑ v ∈ S, ((G.neighborFinset v) ∩ S).card :=
            Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
        _ = ∑ _v ∈ S, 3 := Finset.sum_congr rfl hdeg
        _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul]; ring
    · intro a1 _ a2 _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro p h1 h2
      simp only [mem_image] at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h; exact hne rfl
  let E_lt := E.filter (fun p => p.1 < p.2)
  let E_gt := E.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint E_lt E_gt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hunion : E = E_lt ∪ E_gt := by
    ext p; simp only [E_lt, E_gt, mem_union, mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact absurd h (mem_filter.mp hp).2.ne
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hswap : E_gt = E_lt.image Prod.swap := by
    ext ⟨a, b⟩; simp only [E_gt, E_lt, E, mem_image, mem_filter, mem_product, Prod.swap]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hba⟩
      exact ⟨(b, a), ⟨⟨⟨hb, ha⟩, hab.symm⟩, hba⟩, rfl⟩
    · rintro ⟨⟨b', a'⟩, ⟨⟨⟨hb', ha'⟩, hab'⟩, hba'⟩, h⟩
      cases h; exact ⟨⟨⟨ha', hb'⟩, hab'.symm⟩, hba'⟩
  have hgt_card : E_gt.card = E_lt.card := by
    rw [hswap]; exact Finset.card_image_of_injective _ Prod.swap_injective
  have heven : E.card = 2 * E_lt.card := by
    rw [hunion, card_union_of_disjoint hdisj, hgt_card]; ring
  omega

private lemma shell_and_c7_fiber {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)}
    (hdeg : ∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3)
    (htri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hno4 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1)
    (hno568 : ∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S)
    {v : Fin n} (hvS : v ∈ S) :
    34 ≤ S.card ∧
    (S.card = 34 →
      let Z : Finset (Fin 7 → Fin n) :=
        Finset.univ.filter (fun f : Fin 7 → Fin n =>
          (∀ i, f i ∈ S) ∧ Function.Injective f ∧ ∀ i : Fin 7, G.Adj (f i) (f (i + 1)))
      (Z.filter (fun f => f 0 = v)).card = 12) := by
  classical
  let NS (a : Fin n) : Finset (Fin n) := (G.neighborFinset a) ∩ S
  have hNS_mem : ∀ a b, b ∈ NS a ↔ G.Adj a b ∧ b ∈ S := fun a b => by
    simp only [NS, mem_inter, mem_neighborFinset]
  have hcommon : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ c1 ∈ S, ∀ c2 ∈ S,
      G.Adj a c1 → G.Adj b c1 → G.Adj a c2 → G.Adj b c2 → c1 = c2 := by
    intro a ha b hb hab c1 hc1 c2 hc2 ha1 hb1 ha2 hb2
    have h1 : c1 ∈ ((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset G a c1).mpr ha1, (mem_neighborFinset G b c1).mpr hb1⟩, hc1⟩
    have h2 : c2 ∈ ((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset G a c2).mpr ha2, (mem_neighborFinset G b c2).mpr hb2⟩, hc2⟩
    exact Finset.card_le_one.mp (hno4 a ha b hb hab) c1 h1 c2 h2
  -- Layer 1: N1 = NS v
  let N1 := NS v
  have hN1_sub : N1 ⊆ S := fun _ hu => ((hNS_mem v _).mp hu).2
  have hN1_card : N1.card = 3 := hdeg v hvS
  have hv_not_N1 : v ∉ N1 := fun h => ((hNS_mem v v).mp h).1.ne rfl
  have hN1_indep : ∀ a ∈ N1, ∀ b ∈ N1, ¬ G.Adj a b := fun a ha b hb hab =>
    htri v hvS a (hN1_sub ha) b (hN1_sub hb) ((hNS_mem v a).mp ha).1 hab ((hNS_mem v b).mp hb).1.symm
  -- Layer 2: T2 u = (NS u).erase v, N2 = N1.biUnion T2
  let T2 (u : Fin n) := (NS u).erase v
  have hT2_sub : ∀ u ∈ N1, T2 u ⊆ S := fun u _ w hw => ((hNS_mem u w).mp (mem_of_mem_erase hw)).2
  have hT2_card : ∀ u ∈ N1, (T2 u).card = 2 := fun u hu => by
    have hv_in : v ∈ NS u := (hNS_mem u v).mpr ⟨((hNS_mem v u).mp hu).1.symm, hvS⟩
    rw [card_erase_of_mem hv_in, hdeg u (hN1_sub hu)]
  have hT2_not_v : ∀ u ∈ N1, ∀ w ∈ T2 u, w ≠ v := fun _ _ _ hw => (mem_erase.mp hw).1
  have hT2_not_N1 : ∀ u ∈ N1, ∀ w ∈ T2 u, w ∉ N1 := fun u hu w hw hw1 =>
    hN1_indep u hu w hw1 ((hNS_mem u w).mp (mem_of_mem_erase hw)).1
  have hT2_uniq : ∀ u1 ∈ N1, ∀ u2 ∈ N1, ∀ w, w ∈ T2 u1 → w ∈ T2 u2 → u1 = u2 := by
    intro u1 hu1 u2 hu2 w hw1 hw2
    by_contra hne'
    exact hT2_not_v u1 hu1 w hw1 (hcommon u1 (hN1_sub hu1) u2 (hN1_sub hu2) hne' w (hT2_sub u1 hu1 hw1) v hvS
      ((hNS_mem u1 w).mp (mem_of_mem_erase hw1)).1 ((hNS_mem u2 w).mp (mem_of_mem_erase hw2)).1
      ((hNS_mem v u1).mp hu1).1.symm ((hNS_mem v u2).mp hu2).1.symm)
  let N2 := N1.biUnion T2
  have hN2_sub : N2 ⊆ S := fun w hw => by rcases mem_biUnion.mp hw with ⟨u, hu, hwu⟩; exact hT2_sub u hu hwu
  have hN2_card : N2.card = 6 := by
    rw [Finset.card_biUnion]
    · calc ∑ u ∈ N1, (T2 u).card = ∑ _u ∈ N1, 2 := Finset.sum_congr rfl hT2_card
        _ = 6 := by simp [hN1_card]
    · intro u1 hu1 u2 hu2 hne'; simp only [Function.onFun, Finset.disjoint_left]
      intro w h1 h2; exact hne' (hT2_uniq u1 hu1 u2 hu2 w h1 h2)
  -- Layer 3: T3 u w = (NS w).erase u, B3 u = (T2 u).biUnion (T3 u), N3 = N1.biUnion B3
  let T3 (u w : Fin n) := (NS w).erase u
  let B3 (u : Fin n) := (T2 u).biUnion (T3 u)
  let N3 := N1.biUnion B3
  have hT3_sub : ∀ u ∈ N1, ∀ w ∈ T2 u, T3 u w ⊆ S := fun _ _ w _ x hx => ((hNS_mem w x).mp (mem_of_mem_erase hx)).2
  have hT3_card : ∀ u ∈ N1, ∀ w ∈ T2 u, (T3 u w).card = 2 := fun u hu w hw => by
    have hu_in : u ∈ NS w := (hNS_mem w u).mpr ⟨((hNS_mem u w).mp (mem_of_mem_erase hw)).1.symm, hN1_sub hu⟩
    rw [card_erase_of_mem hu_in, hdeg w (hT2_sub u hu hw)]
  have hT3_not_v : ∀ u ∈ N1, ∀ w ∈ T2 u, ∀ x ∈ T3 u w, x ≠ v := fun u hu w hw x hx hxv =>
    hT2_not_N1 u hu w hw ((hNS_mem v w).mpr ⟨(hxv ▸ ((hNS_mem w x).mp (mem_of_mem_erase hx)).1).symm, hT2_sub u hu hw⟩)
  have hT3_not_N1 : ∀ u ∈ N1, ∀ w ∈ T2 u, ∀ x ∈ T3 u w, x ∉ N1 := by
    intro u hu w hw x hx hx1
    have hxu : x ≠ u := (mem_erase.mp hx).1
    have hwx : G.Adj w x := ((hNS_mem w x).mp (mem_of_mem_erase hx)).1
    have huw : G.Adj u w := ((hNS_mem u w).mp (mem_of_mem_erase hw)).1
    exact hT2_not_v u hu w hw (hcommon u (hN1_sub hu) x (hN1_sub hx1) hxu.symm w (hT2_sub u hu hw) v hvS
      huw hwx.symm ((hNS_mem v u).mp hu).1.symm ((hNS_mem v x).mp hx1).1.symm)
  have hT3_not_N2 : ∀ u ∈ N1, ∀ w ∈ T2 u, ∀ x ∈ T3 u w, x ∉ N2 := by
    intro u hu w hw x hx hx2
    rcases mem_biUnion.mp hx2 with ⟨u', hu', hxw'⟩
    have hwx : G.Adj w x := ((hNS_mem w x).mp (mem_of_mem_erase hx)).1
    have huw : G.Adj u w := ((hNS_mem u w).mp (mem_of_mem_erase hw)).1
    have hu'x : G.Adj u' x := ((hNS_mem u' x).mp (mem_of_mem_erase hxw')).1
    by_cases huu' : u = u'
    · subst huu'
      exact htri u (hN1_sub hu) w (hT2_sub u hu hw) x (hT2_sub u hu hxw') huw hwx hu'x.symm
    · have hnodup : ([v, u, w, x, u'] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨((hNS_mem v u).mp hu).1.ne, (hT2_not_v u hu w hw).symm, (hT2_not_v u' hu' x hxw').symm, ((hNS_mem v u').mp hu').1.ne⟩,
          ⟨huw.ne, fun h => hT2_not_N1 u' hu' x hxw' (h ▸ hu), huu'⟩,
          ⟨hwx.ne, fun h => hT2_not_N1 u hu w hw (h ▸ hu')⟩,
          hu'x.ne.symm⟩
      exact no_c5_in_S hno568 ((hNS_mem v u).mp hu).1 huw hwx hu'x.symm ((hNS_mem v u').mp hu').1.symm
        ⟨hvS, hN1_sub hu, hT2_sub u hu hw, hT2_sub u' hu' hxw', hN1_sub hu'⟩ hnodup
  have hT3_uniq_same_u : ∀ u ∈ N1, ∀ w1 ∈ T2 u, ∀ w2 ∈ T2 u, ∀ x, x ∈ T3 u w1 → x ∈ T3 u w2 → w1 = w2 := by
    intro u hu w1 hw1 w2 hw2 x hx1 hx2
    by_contra hne'
    have h1 := hcommon w1 (hT2_sub u hu hw1) w2 (hT2_sub u hu hw2) hne' x (hT3_sub u hu w1 hw1 hx1) u (hN1_sub hu)
      ((hNS_mem w1 x).mp (mem_of_mem_erase hx1)).1 ((hNS_mem w2 x).mp (mem_of_mem_erase hx2)).1
      ((hNS_mem u w1).mp (mem_of_mem_erase hw1)).1.symm ((hNS_mem u w2).mp (mem_of_mem_erase hw2)).1.symm
    exact (mem_erase.mp hx1).1 h1
  have hB3_uniq : ∀ u1 ∈ N1, ∀ u2 ∈ N1, ∀ x, x ∈ B3 u1 → x ∈ B3 u2 → u1 = u2 := by
    intro u1 hu1 u2 hu2 x hx1 hx2
    by_contra hne'
    rcases mem_biUnion.mp hx1 with ⟨w1, hw1, hxw1⟩
    rcases mem_biUnion.mp hx2 with ⟨w2, hw2, hxw2⟩
    have hw12 : w1 ≠ w2 := fun h => hne' (hT2_uniq u1 hu1 u2 hu2 w1 hw1 (h ▸ hw2))
    have hnodup : ([v, u1, w1, x, w2, u2] : List (Fin n)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨((hNS_mem v u1).mp hu1).1.ne, (hT2_not_v u1 hu1 w1 hw1).symm, (hT3_not_v u1 hu1 w1 hw1 x hxw1).symm,
          (hT2_not_v u2 hu2 w2 hw2).symm, ((hNS_mem v u2).mp hu2).1.ne⟩,
        ⟨((hNS_mem u1 w1).mp (mem_of_mem_erase hw1)).1.ne, fun h => hT3_not_N1 u1 hu1 w1 hw1 x hxw1 (h ▸ hu1),
          fun h => hT2_not_N1 u2 hu2 w2 hw2 (h ▸ hu1), hne'⟩,
        ⟨((hNS_mem w1 x).mp (mem_of_mem_erase hxw1)).1.ne, hw12, fun h => hT2_not_N1 u1 hu1 w1 hw1 (h ▸ hu2)⟩,
        ⟨((hNS_mem w2 x).mp (mem_of_mem_erase hxw2)).1.ne.symm, fun h => hT3_not_N1 u1 hu1 w1 hw1 x hxw1 (h ▸ hu2)⟩,
        ((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.ne.symm⟩
    exact no_c6_in_S hno568 ((hNS_mem v u1).mp hu1).1 ((hNS_mem u1 w1).mp (mem_of_mem_erase hw1)).1
      ((hNS_mem w1 x).mp (mem_of_mem_erase hxw1)).1 ((hNS_mem w2 x).mp (mem_of_mem_erase hxw2)).1.symm
      ((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.symm ((hNS_mem v u2).mp hu2).1.symm
      ⟨hvS, hN1_sub hu1, hT2_sub u1 hu1 hw1, hT3_sub u1 hu1 w1 hw1 hxw1, hT2_sub u2 hu2 hw2, hN1_sub hu2⟩ hnodup
  have hB3_card : ∀ u ∈ N1, (B3 u).card = 4 := fun u hu => by
    rw [Finset.card_biUnion]
    · calc ∑ w ∈ T2 u, (T3 u w).card = ∑ _w ∈ T2 u, 2 := Finset.sum_congr rfl (hT3_card u hu)
        _ = 4 := by simp [hT2_card u hu]
    · intro w1 hw1 w2 hw2 hne'; simp only [Function.onFun, Finset.disjoint_left]
      intro x h1 h2; exact hne' (hT3_uniq_same_u u hu w1 hw1 w2 hw2 x h1 h2)
  have hN3_sub : N3 ⊆ S := fun x hx => by
    rcases mem_biUnion.mp hx with ⟨u, hu, hxu⟩; rcases mem_biUnion.mp hxu with ⟨w, hw, hxw⟩
    exact hT3_sub u hu w hw hxw
  have hN3_card : N3.card = 12 := by
    rw [Finset.card_biUnion]
    · calc ∑ u ∈ N1, (B3 u).card = ∑ _u ∈ N1, 4 := Finset.sum_congr rfl hB3_card
        _ = 12 := by simp [hN1_card]
    · intro u1 hu1 u2 hu2 hne'; simp only [Function.onFun, Finset.disjoint_left]
      intro x h1 h2; exact hne' (hB3_uniq u1 hu1 u2 hu2 x h1 h2)
  -- Bound ordered edges inside N3: E3.card ≤ 12!
  let E3 := (N3 ×ˢ N3).filter (fun p => G.Adj p.1 p.2)
  have hE3_diff_branch : ∀ u ∈ N1, ∀ x ∈ B3 u, ∀ y ∈ B3 u, ¬ G.Adj x y := by
    intro u hu x hx y hy hxy
    rcases mem_biUnion.mp hx with ⟨w1, hw1, hxw1⟩
    rcases mem_biUnion.mp hy with ⟨w2, hw2, hyw2⟩
    by_cases hw : w1 = w2
    · subst hw
      exact htri w1 (hT2_sub u hu hw1) x (hT3_sub u hu w1 hw1 hxw1) y (hT3_sub u hu w1 hw1 hyw2)
        ((hNS_mem w1 x).mp (mem_of_mem_erase hxw1)).1 hxy ((hNS_mem w1 y).mp (mem_of_mem_erase hyw2)).1.symm
    · have hnodup : ([u, w1, x, y, w2] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨((hNS_mem u w1).mp (mem_of_mem_erase hw1)).1.ne, fun h => hT3_not_N1 u hu w1 hw1 x hxw1 (h ▸ hu),
            fun h => hT3_not_N1 u hu w2 hw2 y hyw2 (h ▸ hu), ((hNS_mem u w2).mp (mem_of_mem_erase hw2)).1.ne⟩,
          ⟨((hNS_mem w1 x).mp (mem_of_mem_erase hxw1)).1.ne, fun h => hT3_not_N2 u hu w2 hw2 y hyw2 (h ▸ mem_biUnion.mpr ⟨u, hu, hw1⟩), hw⟩,
          ⟨hxy.ne, fun h => hT3_not_N2 u hu w1 hw1 x hxw1 (h ▸ mem_biUnion.mpr ⟨u, hu, hw2⟩)⟩,
          ((hNS_mem w2 y).mp (mem_of_mem_erase hyw2)).1.ne.symm⟩
      exact no_c5_in_S hno568 ((hNS_mem u w1).mp (mem_of_mem_erase hw1)).1 ((hNS_mem w1 x).mp (mem_of_mem_erase hxw1)).1
        hxy ((hNS_mem w2 y).mp (mem_of_mem_erase hyw2)).1.symm ((hNS_mem u w2).mp (mem_of_mem_erase hw2)).1.symm
        ⟨hN1_sub hu, hT2_sub u hu hw1, hT3_sub u hu w1 hw1 hxw1, hT3_sub u hu w2 hw2 hyw2, hT2_sub u hu hw2⟩ hnodup
  have hE3_uniq_pair : ∀ u1 ∈ N1, ∀ w1 ∈ T2 u1, ∀ u2 ∈ N1, u1 ≠ u2 →
      ∀ x1 ∈ T3 u1 w1, ∀ x2 ∈ T3 u1 w1, ∀ y1 ∈ B3 u2, ∀ y2 ∈ B3 u2,
      G.Adj x1 y1 → G.Adj x2 y2 → x1 = x2 ∧ y1 = y2 := by
    intro u1 hu1 w1 hw1 u2 hu2 hu12 x1 hx1 x2 hx2 y1 hy1 y2 hy2 h1 h2
    rcases mem_biUnion.mp hy1 with ⟨w2, hw2, hy1w2⟩
    rcases mem_biUnion.mp hy2 with ⟨w2', hw2', hy2w2'⟩
    have hw1_ne_w2 : w1 ≠ w2 := fun h => hu12 (hT2_uniq u1 hu1 u2 hu2 w1 hw1 (h ▸ hw2))
    have hw1_ne_w2' : w1 ≠ w2' := fun h => hu12 (hT2_uniq u1 hu1 u2 hu2 w1 hw1 (h ▸ hw2'))
    by_cases hx : x1 = x2
    · refine ⟨hx, ?_⟩; subst hx; by_contra hy
      by_cases hw : w2 = w2'
      · subst hw
        exact hy (hcommon x1 (hT3_sub u1 hu1 w1 hw1 hx1) w2 (hT2_sub u2 hu2 hw2)
          (fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩))
          y1 (hT3_sub u2 hu2 w2 hw2 hy1w2) y2 (hT3_sub u2 hu2 w2 hw2 hy2w2')
          h1 ((hNS_mem w2 y1).mp (mem_of_mem_erase hy1w2)).1 h2 ((hNS_mem w2 y2).mp (mem_of_mem_erase hy2w2')).1)
      · have hnodup : ([x1, y1, w2, u2, w2', y2] : List (Fin n)).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨h1.ne, fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩),
              fun h => hT3_not_N1 u1 hu1 w1 hw1 x1 hx1 (h ▸ hu2),
              fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2'⟩), h2.ne⟩,
            ⟨((hNS_mem w2 y1).mp (mem_of_mem_erase hy1w2)).1.ne.symm,
              fun h => hT3_not_N1 u2 hu2 w2 hw2 y1 hy1w2 (h ▸ hu2),
              fun h => hT3_not_N2 u2 hu2 w2 hw2 y1 hy1w2 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2'⟩), hy⟩,
            ⟨((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.ne.symm, hw,
              fun h => hT3_not_N2 u2 hu2 w2' hw2' y2 hy2w2' (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩)⟩,
            ⟨((hNS_mem u2 w2').mp (mem_of_mem_erase hw2')).1.ne, fun h => hT3_not_N1 u2 hu2 w2' hw2' y2 hy2w2' (h ▸ hu2)⟩,
            ((hNS_mem w2' y2).mp (mem_of_mem_erase hy2w2')).1.ne⟩
        exact no_c6_in_S hno568 h1 ((hNS_mem w2 y1).mp (mem_of_mem_erase hy1w2)).1.symm
          ((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.symm ((hNS_mem u2 w2').mp (mem_of_mem_erase hw2')).1
          ((hNS_mem w2' y2).mp (mem_of_mem_erase hy2w2')).1 h2.symm
          ⟨hT3_sub u1 hu1 w1 hw1 hx1, hT3_sub u2 hu2 w2 hw2 hy1w2, hT2_sub u2 hu2 hw2,
            hN1_sub hu2, hT2_sub u2 hu2 hw2', hT3_sub u2 hu2 w2' hw2' hy2w2'⟩ hnodup
    · exfalso
      by_cases hy : y1 = y2
      · subst hy
        exact hx (hcommon w1 (hT2_sub u1 hu1 hw1) y1 (hT3_sub u2 hu2 w2 hw2 hy1w2)
          (fun h => hT3_not_N2 u2 hu2 w2 hw2 y1 hy1w2 (h.symm ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩))
          x1 (hT3_sub u1 hu1 w1 hw1 hx1) x2 (hT3_sub u1 hu1 w1 hw1 hx2)
          ((hNS_mem w1 x1).mp (mem_of_mem_erase hx1)).1 h1.symm
          ((hNS_mem w1 x2).mp (mem_of_mem_erase hx2)).1 h2.symm)
      · by_cases hw : w2 = w2'
        · subst hw
          have hnodup : ([w1, x1, y1, w2, y2, x2] : List (Fin n)).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨((hNS_mem w1 x1).mp (mem_of_mem_erase hx1)).1.ne,
                fun h => hT3_not_N2 u2 hu2 w2 hw2 y1 hy1w2 (h.symm ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩), hw1_ne_w2,
                fun h => hT3_not_N2 u2 hu2 w2 hw2 y2 hy2w2' (h.symm ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩),
                ((hNS_mem w1 x2).mp (mem_of_mem_erase hx2)).1.ne⟩,
              ⟨h1.ne, fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩),
                fun h => hu12 (hB3_uniq u1 hu1 u2 hu2 x1 (mem_biUnion.mpr ⟨w1, hw1, hx1⟩) (h ▸ mem_biUnion.mpr ⟨w2, hw2, hy2w2'⟩)), hx⟩,
              ⟨((hNS_mem w2 y1).mp (mem_of_mem_erase hy1w2)).1.ne.symm, hy,
                fun h => hu12 (hB3_uniq u1 hu1 u2 hu2 x2 (mem_biUnion.mpr ⟨w1, hw1, hx2⟩) (h.symm ▸ mem_biUnion.mpr ⟨w2, hw2, hy1w2⟩))⟩,
              ⟨((hNS_mem w2 y2).mp (mem_of_mem_erase hy2w2')).1.ne,
                fun h => hT3_not_N2 u1 hu1 w1 hw1 x2 hx2 (h.symm ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩)⟩,
              h2.ne.symm⟩
          exact no_c6_in_S hno568 ((hNS_mem w1 x1).mp (mem_of_mem_erase hx1)).1 h1
            ((hNS_mem w2 y1).mp (mem_of_mem_erase hy1w2)).1.symm ((hNS_mem w2 y2).mp (mem_of_mem_erase hy2w2')).1
            h2.symm ((hNS_mem w1 x2).mp (mem_of_mem_erase hx2)).1.symm
            ⟨hT2_sub u1 hu1 hw1, hT3_sub u1 hu1 w1 hw1 hx1, hT3_sub u2 hu2 w2 hw2 hy1w2,
              hT2_sub u2 hu2 hw2, hT3_sub u2 hu2 w2 hw2 hy2w2', hT3_sub u1 hu1 w1 hw1 hx2⟩ hnodup
        · have hnodup : ([w1, x1, y1, w2, u2, w2', y2, x2] : List (Fin n)).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨((hNS_mem w1 x1).mp (mem_of_mem_erase hx1)).1.ne,
                fun h => hT3_not_N2 u2 hu2 w2 hw2 y1 hy1w2 (h.symm ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩), hw1_ne_w2,
                fun h => hT2_not_N1 u1 hu1 w1 hw1 (h ▸ hu2), hw1_ne_w2',
                fun h => hT3_not_N2 u2 hu2 w2' hw2' y2 hy2w2' (h.symm ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩),
                ((hNS_mem w1 x2).mp (mem_of_mem_erase hx2)).1.ne⟩,
              ⟨h1.ne, fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩),
                fun h => hT3_not_N1 u1 hu1 w1 hw1 x1 hx1 (h ▸ hu2),
                fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2'⟩),
                fun h => hu12 (hB3_uniq u1 hu1 u2 hu2 x1 (mem_biUnion.mpr ⟨w1, hw1, hx1⟩) (h ▸ mem_biUnion.mpr ⟨w2', hw2', hy2w2'⟩)), hx⟩,
              ⟨((hNS_mem w2 y1).mp (mem_of_mem_erase hy1w2)).1.ne.symm,
                fun h => hT3_not_N1 u2 hu2 w2 hw2 y1 hy1w2 (h ▸ hu2),
                fun h => hT3_not_N2 u2 hu2 w2 hw2 y1 hy1w2 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2'⟩), hy,
                fun h => hu12 (hB3_uniq u1 hu1 u2 hu2 x2 (mem_biUnion.mpr ⟨w1, hw1, hx2⟩) (h.symm ▸ mem_biUnion.mpr ⟨w2, hw2, hy1w2⟩))⟩,
              ⟨((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.ne.symm, hw,
                fun h => hT3_not_N2 u2 hu2 w2' hw2' y2 hy2w2' (h.symm ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩),
                fun h => hT3_not_N2 u1 hu1 w1 hw1 x2 hx2 (h.symm ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩)⟩,
              ⟨((hNS_mem u2 w2').mp (mem_of_mem_erase hw2')).1.ne,
                fun h => hT3_not_N1 u2 hu2 w2' hw2' y2 hy2w2' (h ▸ hu2),
                fun h => hT3_not_N1 u1 hu1 w1 hw1 x2 hx2 (h ▸ hu2)⟩,
              ⟨((hNS_mem w2' y2).mp (mem_of_mem_erase hy2w2')).1.ne,
                fun h => hT3_not_N2 u1 hu1 w1 hw1 x2 hx2 (h.symm ▸ mem_biUnion.mpr ⟨u2, hu2, hw2'⟩)⟩,
              h2.ne.symm⟩
          exact no_c8_in_S hno568 ((hNS_mem w1 x1).mp (mem_of_mem_erase hx1)).1 h1
            ((hNS_mem w2 y1).mp (mem_of_mem_erase hy1w2)).1.symm ((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.symm
            ((hNS_mem u2 w2').mp (mem_of_mem_erase hw2')).1 ((hNS_mem w2' y2).mp (mem_of_mem_erase hy2w2')).1
            h2.symm ((hNS_mem w1 x2).mp (mem_of_mem_erase hx2)).1.symm
            ⟨hT2_sub u1 hu1 hw1, hT3_sub u1 hu1 w1 hw1 hx1, hT3_sub u2 hu2 w2 hw2 hy1w2, hT2_sub u2 hu2 hw2,
              hN1_sub hu2, hT2_sub u2 hu2 hw2', hT3_sub u2 hu2 w2' hw2' hy2w2', hT3_sub u1 hu1 w1 hw1 hx2⟩ hnodup
  have hE3_le12 : E3.card ≤ 12 := by
    let Targets : Finset (Fin n × Fin n × Fin n) :=
      N1.biUnion (fun u1 => (T2 u1).biUnion (fun w1 => (N1.erase u1).image (fun u2 => (u1, w1, u2))))
    have hTarg_card : Targets.card ≤ 12 := by
      calc Targets.card
          ≤ ∑ u1 ∈ N1, ((T2 u1).biUnion (fun w1 => (N1.erase u1).image (fun u2 => (u1, w1, u2)))).card := Finset.card_biUnion_le
        _ ≤ ∑ u1 ∈ N1, ∑ w1 ∈ T2 u1, ((N1.erase u1).image (fun u2 => (u1, w1, u2))).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ u1 ∈ N1, ∑ _w1 ∈ T2 u1, (N1.erase u1).card :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = 12 := by
            have h1 : ∀ u1 ∈ N1, ∑ _w1 ∈ T2 u1, (N1.erase u1).card = 4 := fun u1 hu1 => by
              rw [Finset.sum_const, smul_eq_mul, hT2_card u1 hu1, card_erase_of_mem hu1, hN1_card]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hN1_card]
    -- Map each (x, y) ∈ E3 to its unique (u1, w1, u2) ∈ Targets
    have hex : ∀ p ∈ E3, ∃ t ∈ Targets, t.1 ∈ N1 ∧ t.2.1 ∈ T2 t.1 ∧ t.2.2 ∈ N1 ∧ t.1 ≠ t.2.2 ∧
        p.1 ∈ T3 t.1 t.2.1 ∧ p.2 ∈ B3 t.2.2 := by
      intro p hp
      have hpm := mem_filter.mp hp
      rcases mem_biUnion.mp (mem_product.mp hpm.1).1 with ⟨u1, hu1, h1⟩
      rcases mem_biUnion.mp h1 with ⟨w1, hw1, hxw1⟩
      rcases mem_biUnion.mp (mem_product.mp hpm.1).2 with ⟨u2, hu2, hyu2⟩
      have hu12 : u1 ≠ u2 := fun h => hE3_diff_branch u1 hu1 p.1 (mem_biUnion.mpr ⟨w1, hw1, hxw1⟩) p.2 (h ▸ hyu2) hpm.2
      refine ⟨(u1, w1, u2), ?_, hu1, hw1, hu2, hu12, hxw1, hyu2⟩
      exact mem_biUnion.mpr ⟨u1, hu1, mem_biUnion.mpr ⟨w1, hw1, mem_image.mpr ⟨u2, mem_erase.mpr ⟨hu12.symm, hu2⟩, rfl⟩⟩⟩
    classical
    choose f hf using hex
    have hinj : ∀ p1 (h1 : p1 ∈ E3) p2 (h2 : p2 ∈ E3), f p1 h1 = f p2 h2 → p1 = p2 := by
      intro p1 h1 p2 h2 heq
      rcases hf p1 h1 with ⟨_, hu1, hw1, hu2, hu12, hx1, hy1⟩
      have h2f := hf p2 h2
      rw [← heq] at h2f
      rcases h2f with ⟨_, _, _, _, _, hx2, hy2⟩
      have hpair := hE3_uniq_pair (f p1 h1).1 hu1 (f p1 h1).2.1 hw1 (f p1 h1).2.2 hu2 hu12
        p1.1 hx1 p2.1 hx2 p1.2 hy1 p2.2 hy2 (mem_filter.mp h1).2 (mem_filter.mp h2).2
      exact Prod.ext hpair.1 hpair.2
    exact le_trans (Finset.card_le_card_of_injOn (fun p => if h : p ∈ E3 then f p h else (v, v, v))
      (fun p hp => by
        simp only [Finset.mem_coe] at hp ⊢
        rw [dif_pos hp]; exact (hf p hp).1)
      (fun p1 h1 p2 h2 heq => by
        simp only [Finset.mem_coe] at h1 h2
        dsimp only at heq
        rw [dif_pos h1, dif_pos h2] at heq
        exact hinj p1 h1 p2 h2 heq)) hTarg_card
  -- Layer 4: N4 = S \ ({v} ∪ N1 ∪ N2 ∪ N3)
  let Base := ({v} : Finset (Fin n)) ∪ N1 ∪ N2 ∪ N3
  let N4 := S \ Base
  have hBase_sub : Base ⊆ S := by
    intro x hx; simp only [Base, mem_union, mem_singleton] at hx
    rcases hx with (((rfl | h) | h) | h)
    · exact hvS
    · exact hN1_sub h
    · exact hN2_sub h
    · exact hN3_sub h
  have hBase_card : Base.card = 22 := by
    have hd1 : Disjoint ({v} : Finset (Fin n)) N1 := by simp [hv_not_N1]
    have hd2 : Disjoint ({v} ∪ N1) N2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases mem_biUnion.mp h2 with ⟨u, hu, hwu⟩
      simp only [mem_union, mem_singleton] at h1
      rcases h1 with rfl | h1
      · exact hT2_not_v u hu x hwu rfl
      · exact hT2_not_N1 u hu x hwu h1
    have hd3 : Disjoint ({v} ∪ N1 ∪ N2) N3 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases mem_biUnion.mp h2 with ⟨u, hu, hxu⟩; rcases mem_biUnion.mp hxu with ⟨w, hw, hxw⟩
      simp only [mem_union, mem_singleton] at h1
      rcases h1 with (rfl | h1) | h1
      · exact hT3_not_v u hu w hw x hxw rfl
      · exact hT3_not_N1 u hu w hw x hxw h1
      · exact hT3_not_N2 u hu w hw x hxw h1
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
      card_singleton, hN1_card, hN2_card, hN3_card]
  -- Count edges from N3 into N4: Out3.card ≥ 12!
  let Out3 := (N3 ×ˢ N4).filter (fun p => G.Adj p.1 p.2)
  have hE3_Out3 : E3.card + Out3.card = 24 := by
    have hper_x : ∀ x ∈ N3, (NS x ∩ N3).card + (NS x ∩ N4).card = 2 := by
      intro x hx
      rcases mem_biUnion.mp hx with ⟨u, hu, hxu⟩; rcases mem_biUnion.mp hxu with ⟨w, hw, hxw⟩
      have hw_in : w ∈ NS x := (hNS_mem x w).mpr ⟨((hNS_mem w x).mp (mem_of_mem_erase hxw)).1.symm, hT2_sub u hu hw⟩
      have hpart : (NS x).erase w = (NS x ∩ N3) ∪ (NS x ∩ N4) := by
        ext y; simp only [mem_erase, mem_union, mem_inter, hNS_mem]
        constructor
        · rintro ⟨hyw, hxy, hyS⟩
          by_cases hy3 : y ∈ N3
          · exact Or.inl ⟨⟨hxy, hyS⟩, hy3⟩
          · refine Or.inr ⟨⟨hxy, hyS⟩, mem_sdiff.mpr ⟨hyS, ?_⟩⟩
            intro hyB; simp only [Base, mem_union, mem_singleton] at hyB
            rcases hyB with (((hyv | hy1) | hy2) | hy3')
            · exact hT3_not_N1 u hu w hw x hxw ((hNS_mem v x).mpr ⟨(hyv ▸ hxy).symm, hT3_sub u hu w hw hxw⟩)
            · -- y ∈ N1: C5 v-u-w-x-y-v (or C3 if y=u!)
              by_cases hyu : y = u
              · exact htri u (hN1_sub hu) w (hT2_sub u hu hw) x (hT3_sub u hu w hw hxw)
                  ((hNS_mem u w).mp (mem_of_mem_erase hw)).1 ((hNS_mem w x).mp (mem_of_mem_erase hxw)).1 (hyu ▸ hxy)
              · have hnodup : ([v, u, w, x, y] : List (Fin n)).Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, not_false_eq_true, and_true]
                  exact ⟨⟨((hNS_mem v u).mp hu).1.ne, (hT2_not_v u hu w hw).symm, (hT3_not_v u hu w hw x hxw).symm, ((hNS_mem v y).mp hy1).1.ne⟩,
                    ⟨((hNS_mem u w).mp (mem_of_mem_erase hw)).1.ne, fun h => hT3_not_N1 u hu w hw x hxw (h ▸ hu), Ne.symm hyu⟩,
                    ⟨((hNS_mem w x).mp (mem_of_mem_erase hxw)).1.ne, fun h => hT2_not_N1 u hu w hw (h ▸ hy1)⟩, hxy.ne⟩
                exact no_c5_in_S hno568 ((hNS_mem v u).mp hu).1 ((hNS_mem u w).mp (mem_of_mem_erase hw)).1
                  ((hNS_mem w x).mp (mem_of_mem_erase hxw)).1 hxy ((hNS_mem v y).mp hy1).1.symm
                  ⟨hvS, hN1_sub hu, hT2_sub u hu hw, hT3_sub u hu w hw hxw, hN1_sub hy1⟩ hnodup
            · -- y ∈ N2, y ≠ w: x ∈ T3 u' y, contradicting uniqueness of N3!
              rcases mem_biUnion.mp hy2 with ⟨u', hu', hyw'⟩
              have hxy_in : x ∈ T3 u' y := mem_erase.mpr ⟨fun h => hT3_not_N1 u hu w hw x hxw (h ▸ hu'), (hNS_mem y x).mpr ⟨hxy.symm, hT3_sub u hu w hw hxw⟩⟩
              have hu_eq : u = u' := hB3_uniq u hu u' hu' x (mem_biUnion.mpr ⟨w, hw, hxw⟩) (mem_biUnion.mpr ⟨y, hyw', hxy_in⟩)
              subst hu_eq
              exact hyw (hT3_uniq_same_u u hu w hw y hyw' x hxw hxy_in).symm
            · exact hy3 hy3'
        · rintro (⟨⟨hxy, hyS⟩, hy3⟩ | ⟨⟨hxy, hyS⟩, hy4⟩)
          · exact ⟨fun h => by
              rcases mem_biUnion.mp hy3 with ⟨u', hu', h1⟩
              rcases mem_biUnion.mp h1 with ⟨w', hw', h2⟩
              exact hT3_not_N2 u' hu' w' hw' y h2 (h ▸ mem_biUnion.mpr ⟨u, hu, hw⟩), hxy, hyS⟩
          · exact ⟨fun h => (mem_sdiff.mp hy4).2 (mem_union_left _ (mem_union_right _ (h ▸ mem_biUnion.mpr ⟨u, hu, hw⟩))), hxy, hyS⟩
      have hdisj : Disjoint (NS x ∩ N3) (NS x ∩ N4) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_union_right _ (mem_inter.mp h1).2)
      have hcard := card_erase_of_mem hw_in
      rw [hdeg x (hN3_sub hx), hpart, card_union_of_disjoint hdisj] at hcard; omega
    have hE3_sum : E3.card = ∑ x ∈ N3, (NS x ∩ N3).card := by
      have hbi : E3 = N3.biUnion (fun x => (NS x ∩ N3).image (fun y => (x, y))) := by
        ext ⟨x, y⟩; simp only [E3, mem_filter, mem_product, mem_biUnion, mem_image, mem_inter, hNS_mem]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy⟩; exact ⟨x, hx, y, ⟨⟨hxy, hN3_sub hy⟩, hy⟩, rfl⟩
        · rintro ⟨x', hx', y', ⟨⟨hxy, _⟩, hy'⟩, h⟩; cases h; exact ⟨⟨hx', hy'⟩, hxy⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      · intro x1 _ x2 _ hne'; simp only [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        simp only [mem_image] at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h; exact hne' rfl
    have hOut3_sum : Out3.card = ∑ x ∈ N3, (NS x ∩ N4).card := by
      have hbi : Out3 = N3.biUnion (fun x => (NS x ∩ N4).image (fun y => (x, y))) := by
        ext ⟨x, y⟩; simp only [Out3, mem_filter, mem_product, mem_biUnion, mem_image, mem_inter, hNS_mem]
        constructor
        · rintro ⟨⟨hx, hy⟩, hxy⟩; exact ⟨x, hx, y, ⟨⟨hxy, (mem_sdiff.mp hy).1⟩, hy⟩, rfl⟩
        · rintro ⟨x', hx', y', ⟨⟨hxy, _⟩, hy'⟩, h⟩; cases h; exact ⟨⟨hx', hy'⟩, hxy⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      · intro x1 _ x2 _ hne'; simp only [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        simp only [mem_image] at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h; exact hne' rfl
    have htot : E3.card + Out3.card = 24 := by
      rw [hE3_sum, hOut3_sum, ← Finset.sum_add_distrib]
      calc ∑ x ∈ N3, ((NS x ∩ N3).card + (NS x ∩ N4).card) = ∑ _x ∈ N3, 2 := Finset.sum_congr rfl hper_x
        _ = 24 := by simp [hN3_card]
    omega
  -- Prod.snd is injective on Out3 (else C4, C6, or C8)!
  have hOut3_le_N4 : Out3.card ≤ N4.card := by
    have hinj : Set.InjOn (@Prod.snd (Fin n) (Fin n)) Out3 := by
      intro p1 h1 p2 h2 hy
      have h1m := mem_filter.mp h1; have h2m := mem_filter.mp h2
      rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩; dsimp only at hy; subst hy
      refine Prod.ext ?_ rfl; by_contra hx
      rcases mem_biUnion.mp (mem_product.mp h1m.1).1 with ⟨u1, hu1, h1b⟩
      rcases mem_biUnion.mp h1b with ⟨w1, hw1, hx1w1⟩
      rcases mem_biUnion.mp (mem_product.mp h2m.1).1 with ⟨u2, hu2, h2b⟩
      rcases mem_biUnion.mp h2b with ⟨w2, hw2, hx2w2⟩
      have hyS : y1 ∈ S := (mem_sdiff.mp (mem_product.mp h1m.1).2).1
      have hy_not_B : y1 ∉ Base := (mem_sdiff.mp (mem_product.mp h1m.1).2).2
      have hy_not_v : y1 ≠ v := fun h => hy_not_B (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton.mpr h))))
      have hy_not_N1 : y1 ∉ N1 := fun h => hy_not_B (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      have hy_not_N2 : y1 ∉ N2 := fun h => hy_not_B (mem_union_left _ (mem_union_right _ h))
      have hy_not_N3 : y1 ∉ N3 := fun h => hy_not_B (mem_union_right _ h)
      by_cases hw : w1 = w2
      · subst hw
        exact hx (hcommon w1 (hT2_sub u1 hu1 hw1) y1 hyS (fun h => hy_not_N2 (h.symm ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩))
          x1 (hT3_sub u1 hu1 w1 hw1 hx1w1) x2 (hT3_sub u2 hu2 w1 hw2 hx2w2)
          ((hNS_mem w1 x1).mp (mem_of_mem_erase hx1w1)).1 h1m.2.symm
          ((hNS_mem w1 x2).mp (mem_of_mem_erase hx2w2)).1 h2m.2.symm)
      · by_cases hu : u1 = u2
        · subst hu
          have hnodup : ([u1, w1, x1, y1, x2, w2] : List (Fin n)).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨((hNS_mem u1 w1).mp (mem_of_mem_erase hw1)).1.ne, fun h => hT3_not_N1 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ hu1),
                fun h => hy_not_N1 (h ▸ hu1), fun h => hT3_not_N1 u1 hu1 w2 hw2 x2 hx2w2 (h ▸ hu1),
                ((hNS_mem u1 w2).mp (mem_of_mem_erase hw2)).1.ne⟩,
              ⟨((hNS_mem w1 x1).mp (mem_of_mem_erase hx1w1)).1.ne, fun h => hy_not_N2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩),
                fun h => hT3_not_N2 u1 hu1 w2 hw2 x2 hx2w2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩), hw⟩,
              ⟨h1m.2.ne, hx, fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw2⟩)⟩,
              ⟨h2m.2.ne.symm, fun h => hy_not_N2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw2⟩)⟩,
              ((hNS_mem w2 x2).mp (mem_of_mem_erase hx2w2)).1.ne.symm⟩
          exact no_c6_in_S hno568 ((hNS_mem u1 w1).mp (mem_of_mem_erase hw1)).1 ((hNS_mem w1 x1).mp (mem_of_mem_erase hx1w1)).1
            h1m.2 h2m.2.symm ((hNS_mem w2 x2).mp (mem_of_mem_erase hx2w2)).1.symm ((hNS_mem u1 w2).mp (mem_of_mem_erase hw2)).1.symm
            ⟨hN1_sub hu1, hT2_sub u1 hu1 hw1, hT3_sub u1 hu1 w1 hw1 hx1w1, hyS, hT3_sub u1 hu1 w2 hw2 hx2w2, hT2_sub u1 hu1 hw2⟩ hnodup
        · have hnodup : ([v, u1, w1, x1, y1, x2, w2, u2] : List (Fin n)).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨((hNS_mem v u1).mp hu1).1.ne, (hT2_not_v u1 hu1 w1 hw1).symm, (hT3_not_v u1 hu1 w1 hw1 x1 hx1w1).symm,
                hy_not_v.symm, (hT3_not_v u2 hu2 w2 hw2 x2 hx2w2).symm, (hT2_not_v u2 hu2 w2 hw2).symm, ((hNS_mem v u2).mp hu2).1.ne⟩,
              ⟨((hNS_mem u1 w1).mp (mem_of_mem_erase hw1)).1.ne, fun h => hT3_not_N1 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ hu1),
                fun h => hy_not_N1 (h ▸ hu1), fun h => hT3_not_N1 u2 hu2 w2 hw2 x2 hx2w2 (h ▸ hu1),
                fun h => hT2_not_N1 u2 hu2 w2 hw2 (h ▸ hu1), hu⟩,
              ⟨((hNS_mem w1 x1).mp (mem_of_mem_erase hx1w1)).1.ne, fun h => hy_not_N2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩),
                fun h => hT3_not_N2 u2 hu2 w2 hw2 x2 hx2w2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩), hw,
                fun h => hT2_not_N1 u1 hu1 w1 hw1 (h ▸ hu2)⟩,
              ⟨h1m.2.ne, hx, fun h => hT3_not_N2 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩),
                fun h => hT3_not_N1 u1 hu1 w1 hw1 x1 hx1w1 (h ▸ hu2)⟩,
              ⟨h2m.2.ne.symm, fun h => hy_not_N2 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩), fun h => hy_not_N1 (h ▸ hu2)⟩,
              ⟨((hNS_mem w2 x2).mp (mem_of_mem_erase hx2w2)).1.ne.symm, fun h => hT3_not_N1 u2 hu2 w2 hw2 x2 hx2w2 (h ▸ hu2)⟩,
              ((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.ne.symm⟩
          exact no_c8_in_S hno568 ((hNS_mem v u1).mp hu1).1 ((hNS_mem u1 w1).mp (mem_of_mem_erase hw1)).1
            ((hNS_mem w1 x1).mp (mem_of_mem_erase hx1w1)).1 h1m.2 h2m.2.symm
            ((hNS_mem w2 x2).mp (mem_of_mem_erase hx2w2)).1.symm ((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.symm
            ((hNS_mem v u2).mp hu2).1.symm
            ⟨hvS, hN1_sub hu1, hT2_sub u1 hu1 hw1, hT3_sub u1 hu1 w1 hw1 hx1w1, hyS,
              hT3_sub u2 hu2 w2 hw2 hx2w2, hT2_sub u2 hu2 hw2, hN1_sub hu2⟩ hnodup
    have hsub : Out3.image Prod.snd ⊆ N4 := fun y hy => by
      rcases mem_image.mp hy with ⟨p, hp, rfl⟩; exact (mem_product.mp (mem_filter.mp hp).1).2
    have hle := card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hle; exact hle
  have hS_split := card_union_of_disjoint (disjoint_sdiff : Disjoint Base (S \ Base))
  rw [union_sdiff_of_subset hBase_sub] at hS_split
  have hN4_eq : (S \ Base).card = N4.card := rfl
  have hS_ge34 : 34 ≤ S.card := by omega
  refine ⟨hS_ge34, ?_⟩
  intro hS34 Z
  have hE3_eq12 : E3.card = 12 := by omega
  -- Bijection between Z_v = {f ∈ Z | f 0 = v} and E3 via f ↦ (f 3, f 4)
  let Zv := Z.filter (fun f => f 0 = v)
  have himg : Zv.image (fun f => (f 3, f 4)) = E3 := by
    ext ⟨x, y⟩
    simp only [Zv, Z, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨f, ⟨⟨hfS, hfinj, hfadj⟩, hf0⟩, hxy⟩
      have hx : f 3 = x := congrArg Prod.fst hxy
      have hy : f 4 = y := congrArg Prod.snd hxy
      have h01 : G.Adj v (f 1) := by simpa [hf0] using hfadj 0
      have h12 : G.Adj (f 1) (f 2) := hfadj 1
      have h23 : G.Adj (f 2) (f 3) := hfadj 2
      have h34 : G.Adj (f 3) (f 4) := hfadj 3
      have h45 : G.Adj (f 4) (f 5) := hfadj 4
      have h56 : G.Adj (f 5) (f 6) := hfadj 5
      have h60 : G.Adj (f 6) v := by simpa [hf0] using hfadj 6
      have hf1 : f 1 ∈ N1 := (hNS_mem v (f 1)).mpr ⟨h01, hfS 1⟩
      have hf6 : f 6 ∈ N1 := (hNS_mem v (f 6)).mpr ⟨h60.symm, hfS 6⟩
      have hf2 : f 2 ∈ T2 (f 1) := mem_erase.mpr ⟨fun h => by exact absurd (hfinj (h.trans hf0.symm)) (by decide), (hNS_mem (f 1) (f 2)).mpr ⟨h12, hfS 2⟩⟩
      have hf5 : f 5 ∈ T2 (f 6) := mem_erase.mpr ⟨fun h => by exact absurd (hfinj (h.trans hf0.symm)) (by decide), (hNS_mem (f 6) (f 5)).mpr ⟨h56.symm, hfS 5⟩⟩
      have hf3 : f 3 ∈ T3 (f 1) (f 2) := mem_erase.mpr ⟨fun h => by exact absurd (hfinj h) (by decide), (hNS_mem (f 2) (f 3)).mpr ⟨h23, hfS 3⟩⟩
      have hf4 : f 4 ∈ T3 (f 6) (f 5) := mem_erase.mpr ⟨fun h => by exact absurd (hfinj h) (by decide), (hNS_mem (f 5) (f 4)).mpr ⟨h45.symm, hfS 4⟩⟩
      have hxN3 : x ∈ N3 := hx ▸ mem_biUnion.mpr ⟨f 1, hf1, mem_biUnion.mpr ⟨f 2, hf2, hf3⟩⟩
      have hyN3 : y ∈ N3 := hy ▸ mem_biUnion.mpr ⟨f 6, hf6, mem_biUnion.mpr ⟨f 5, hf5, hf4⟩⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hxN3, hyN3⟩, hx ▸ hy ▸ h34⟩
    · intro hxyE3
      have hm := mem_filter.mp hxyE3
      rcases mem_biUnion.mp (mem_product.mp hm.1).1 with ⟨u1, hu1, h1⟩
      rcases mem_biUnion.mp h1 with ⟨w1, hw1, hxw1⟩
      rcases mem_biUnion.mp (mem_product.mp hm.1).2 with ⟨u2, hu2, h2⟩
      rcases mem_biUnion.mp h2 with ⟨w2, hw2, hyw2⟩
      have hu12 : u1 ≠ u2 := fun h => hE3_diff_branch u1 hu1 x (mem_biUnion.mpr ⟨w1, hw1, hxw1⟩)
        y (h ▸ mem_biUnion.mpr ⟨w2, hw2, hyw2⟩) hm.2
      have hw12 : w1 ≠ w2 := fun h => hu12 (hT2_uniq u1 hu1 u2 hu2 w1 hw1 (h ▸ hw2))
      let f : Fin 7 → Fin n := ![v, u1, w1, x, y, w2, u2]
      have hnodup : ([v, u1, w1, x, y, w2, u2] : List (Fin n)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨((hNS_mem v u1).mp hu1).1.ne, (hT2_not_v u1 hu1 w1 hw1).symm, (hT3_not_v u1 hu1 w1 hw1 x hxw1).symm,
            (hT3_not_v u2 hu2 w2 hw2 y hyw2).symm, (hT2_not_v u2 hu2 w2 hw2).symm, ((hNS_mem v u2).mp hu2).1.ne⟩,
          ⟨((hNS_mem u1 w1).mp (mem_of_mem_erase hw1)).1.ne, fun h => hT3_not_N1 u1 hu1 w1 hw1 x hxw1 (h ▸ hu1),
            fun h => hT3_not_N1 u2 hu2 w2 hw2 y hyw2 (h ▸ hu1), fun h => hT2_not_N1 u2 hu2 w2 hw2 (h ▸ hu1), hu12⟩,
          ⟨((hNS_mem w1 x).mp (mem_of_mem_erase hxw1)).1.ne, fun h => hT3_not_N2 u2 hu2 w2 hw2 y hyw2 (h ▸ mem_biUnion.mpr ⟨u1, hu1, hw1⟩),
            hw12, fun h => hT2_not_N1 u1 hu1 w1 hw1 (h ▸ hu2)⟩,
          ⟨hm.2.ne, fun h => hT3_not_N2 u1 hu1 w1 hw1 x hxw1 (h ▸ mem_biUnion.mpr ⟨u2, hu2, hw2⟩),
            fun h => hT3_not_N1 u1 hu1 w1 hw1 x hxw1 (h ▸ hu2)⟩,
          ⟨((hNS_mem w2 y).mp (mem_of_mem_erase hyw2)).1.ne.symm, fun h => hT3_not_N1 u2 hu2 w2 hw2 y hyw2 (h ▸ hu2)⟩,
          ((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.ne.symm⟩
      have hfinj : Function.Injective f := by
        intro i j hij
        have hL : ([v, u1, w1, x, y, w2, u2] : List (Fin n))[i.val]'(by simp [i.isLt]) = f i := by fin_cases i <;> rfl
        have hR : ([v, u1, w1, x, y, w2, u2] : List (Fin n))[j.val]'(by simp [j.isLt]) = f j := by fin_cases j <;> rfl
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp (by rw [hL, hR, hij]))
      refine ⟨f, ⟨⟨?_, hfinj, ?_⟩, rfl⟩, rfl⟩
      · intro i; fin_cases i
        · exact hvS
        · exact hN1_sub hu1
        · exact hT2_sub u1 hu1 hw1
        · exact hT3_sub u1 hu1 w1 hw1 hxw1
        · exact hT3_sub u2 hu2 w2 hw2 hyw2
        · exact hT2_sub u2 hu2 hw2
        · exact hN1_sub hu2
      · intro i; fin_cases i
        · exact ((hNS_mem v u1).mp hu1).1
        · exact ((hNS_mem u1 w1).mp (mem_of_mem_erase hw1)).1
        · exact ((hNS_mem w1 x).mp (mem_of_mem_erase hxw1)).1
        · exact hm.2
        · exact ((hNS_mem w2 y).mp (mem_of_mem_erase hyw2)).1.symm
        · exact ((hNS_mem u2 w2).mp (mem_of_mem_erase hw2)).1.symm
        · exact ((hNS_mem v u2).mp hu2).1.symm
  have hinj : Set.InjOn (fun f : Fin 7 → Fin n => (f 3, f 4)) (Zv : Set (Fin 7 → Fin n)) := by
    intro f hf g hg hfg
    simp only [Finset.mem_coe, Zv, Z, mem_filter, mem_univ, true_and] at hf hg
    rcases hf with ⟨⟨hfS, hfinj, hfadj⟩, hf0⟩
    rcases hg with ⟨⟨hgS, hginj, hgadj⟩, hg0⟩
    have h3 : f 3 = g 3 := congrArg Prod.fst hfg
    have h4 : f 4 = g 4 := congrArg Prod.snd hfg
    have hf1 : f 1 ∈ N1 := (hNS_mem v (f 1)).mpr ⟨by simpa [hf0] using hfadj 0, hfS 1⟩
    have hg1 : g 1 ∈ N1 := (hNS_mem v (g 1)).mpr ⟨by simpa [hg0] using hgadj 0, hgS 1⟩
    have hf6 : f 6 ∈ N1 := (hNS_mem v (f 6)).mpr ⟨((by simpa [hf0] using hfadj 6 : G.Adj (f 6) v)).symm, hfS 6⟩
    have hg6 : g 6 ∈ N1 := (hNS_mem v (g 6)).mpr ⟨((by simpa [hg0] using hgadj 6 : G.Adj (g 6) v)).symm, hgS 6⟩
    have hf2 : f 2 ∈ T2 (f 1) := mem_erase.mpr ⟨fun h => absurd (hfinj (h.trans hf0.symm)) (by decide), (hNS_mem (f 1) (f 2)).mpr ⟨hfadj 1, hfS 2⟩⟩
    have hg2 : g 2 ∈ T2 (g 1) := mem_erase.mpr ⟨fun h => absurd (hginj (h.trans hg0.symm)) (by decide), (hNS_mem (g 1) (g 2)).mpr ⟨hgadj 1, hgS 2⟩⟩
    have hf5 : f 5 ∈ T2 (f 6) := mem_erase.mpr ⟨fun h => absurd (hfinj (h.trans hf0.symm)) (by decide), (hNS_mem (f 6) (f 5)).mpr ⟨(hfadj 5).symm, hfS 5⟩⟩
    have hg5 : g 5 ∈ T2 (g 6) := mem_erase.mpr ⟨fun h => absurd (hginj (h.trans hg0.symm)) (by decide), (hNS_mem (g 6) (g 5)).mpr ⟨(hgadj 5).symm, hgS 5⟩⟩
    have hf3 : f 3 ∈ T3 (f 1) (f 2) := mem_erase.mpr ⟨fun h => absurd (hfinj h) (by decide), (hNS_mem (f 2) (f 3)).mpr ⟨hfadj 2, hfS 3⟩⟩
    have hg3 : g 3 ∈ T3 (g 1) (g 2) := mem_erase.mpr ⟨fun h => absurd (hginj h) (by decide), (hNS_mem (g 2) (g 3)).mpr ⟨hgadj 2, hgS 3⟩⟩
    have hf4 : f 4 ∈ T3 (f 6) (f 5) := mem_erase.mpr ⟨fun h => absurd (hfinj h) (by decide), (hNS_mem (f 5) (f 4)).mpr ⟨(hfadj 4).symm, hfS 4⟩⟩
    have hg4 : g 4 ∈ T3 (g 6) (g 5) := mem_erase.mpr ⟨fun h => absurd (hginj h) (by decide), (hNS_mem (g 5) (g 4)).mpr ⟨(hgadj 4).symm, hgS 4⟩⟩
    have h1 : f 1 = g 1 := hB3_uniq (f 1) hf1 (g 1) hg1 (f 3) (mem_biUnion.mpr ⟨f 2, hf2, hf3⟩) (h3 ▸ mem_biUnion.mpr ⟨g 2, hg2, hg3⟩)
    have h2 : f 2 = g 2 := hT3_uniq_same_u (f 1) hf1 (f 2) hf2 (g 2) (h1 ▸ hg2) (f 3) hf3 (h3 ▸ h1 ▸ hg3)
    have h6 : f 6 = g 6 := hB3_uniq (f 6) hf6 (g 6) hg6 (f 4) (mem_biUnion.mpr ⟨f 5, hf5, hf4⟩) (h4 ▸ mem_biUnion.mpr ⟨g 5, hg5, hg4⟩)
    have h5 : f 5 = g 5 := hT3_uniq_same_u (f 6) hf6 (f 5) hf5 (g 5) (h6 ▸ hg5) (f 4) hf4 (h4 ▸ h6 ▸ hg4)
    funext i; fin_cases i
    · exact hf0.trans hg0.symm
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  have hcard := Finset.card_image_of_injOn hinj
  rw [himg, hE3_eq12] at hcard
  exact hcard.symm

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro n _ _ _ G _ S hS35 hne hdeg htri hno4 hno568 _
  exfalso
  rcases hne with ⟨v0, hv0⟩
  have hS34_ge : 34 ≤ S.card := (shell_and_c7_fiber hdeg htri hno4 hno568 hv0).1
  have heven : S.card % 2 = 0 := even_card_of_cubic_induced hdeg
  have hS34 : S.card = 34 := by omega
  let Z : Finset (Fin 7 → Fin n) :=
    Finset.univ.filter (fun f : Fin 7 → Fin n =>
      (∀ i, f i ∈ S) ∧ Function.Injective f ∧ ∀ i : Fin 7, G.Adj (f i) (f (i + 1)))
  -- Sum over v ∈ S gives Z.card = 34 * 12 = 408
  have hZ_sum : Z.card = 408 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun f : Fin 7 → Fin n => f 0) (s := Z) (t := S)
      (fun f hf => (mem_filter.mp hf).2.1 0)
    rw [hpart]
    calc ∑ v ∈ S, (Z.filter (fun f => f 0 = v)).card
        = ∑ _v ∈ S, 12 := Finset.sum_congr rfl fun v hv => (shell_and_c7_fiber hdeg htri hno4 hno568 hv).2 hS34
      _ = 408 := by rw [Finset.sum_const, smul_eq_mul, hS34]
  -- Cyclic shift on Z gives 7 ∣ Z.card via unique minimum element in each orbit
  let Zmin := Z.filter (fun f => ∀ k : Fin 7, f 0 ≤ f k)
  let shift : Fin 7 × (Fin 7 → Fin n) → (Fin 7 → Fin n) := fun p i => p.2 (i - p.1)
  have hshift_img : ((Finset.univ : Finset (Fin 7)) ×ˢ Zmin).image shift = Z := by
    ext g
    simp only [Zmin, Z, shift, mem_image, mem_product, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨k, f⟩, ⟨⟨hfS, hfinj, hfadj⟩, _⟩, rfl⟩
      refine ⟨fun i => hfS (i - k), fun i j hij => by have := hfinj hij; exact sub_left_inj.mp this, fun i => ?_⟩
      have hsub : (i + 1) - k = (i - k) + 1 := by fin_cases i <;> fin_cases k <;> decide
      dsimp only; rw [hsub]; exact hfadj (i - k)
    · rintro ⟨hgS, hginj, hgadj⟩
      rcases Finset.exists_min_image (Finset.univ : Finset (Fin 7)) g ⟨0, mem_univ 0⟩ with ⟨m, _, hm⟩
      refine ⟨(m, fun i => g (i + m)), ⟨⟨fun i => hgS (i + m), fun i j hij => add_right_cancel (hginj hij), fun i => ?_⟩, ?_⟩, ?_⟩
      · have hadd : (i + 1) + m = (i + m) + 1 := by fin_cases i <;> fin_cases m <;> decide
        dsimp only; rw [hadd]; exact hgadj (i + m)
      · intro k; simpa using hm (k + m) (mem_univ _)
      · funext i; simp [sub_add_cancel]
  have hshift_inj : Set.InjOn shift (((Finset.univ : Finset (Fin 7)) ×ˢ Zmin : Finset _) : Set _) := by
    rintro ⟨k1, f1⟩ h1 ⟨k2, f2⟩ h2 heq
    simp only [Finset.mem_coe, mem_product, mem_univ, true_and, Zmin, Z, mem_filter] at h1 h2
    have hpt : ∀ i : Fin 7, f1 (i - k1) = f2 (i - k2) := congrFun heq
    have hle1 : f1 0 ≤ f2 0 := by
      have := hpt k2; rw [sub_self] at this; rw [← this]; exact h1.2 (k2 - k1)
    have hle2 : f2 0 ≤ f1 0 := by
      have := hpt k1; rw [sub_self] at this; rw [this]; exact h2.2 (k1 - k2)
    have h0 : f1 0 = f2 0 := le_antisymm hle1 hle2
    have hk : k1 = k2 := by
      have h1' := hpt k2; rw [sub_self, ← h0] at h1'
      have hsub0 : k2 - k1 = 0 := h1.1.2.1 h1'
      exact (sub_eq_zero.mp hsub0).symm
    subst hk
    have hf : f1 = f2 := by
      funext j; have := hpt (j + k1); simpa [add_sub_cancel_right] using this
    exact Prod.ext rfl hf
  have h7dvd : Z.card = 7 * Zmin.card := by
    rw [← hshift_img, Finset.card_image_of_injOn hshift_inj, card_product, Finset.card_univ, Fintype.card_fin]
  omega
