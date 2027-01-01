import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H2_R1

/-!
Proof of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H2.R1.H1`:
Every finite simple graph with `9 ≤ |V| ≤ 11`, `minDegree ≥ 3`, some vertex `v0` of degree
`≥ 4`, `∀ v, 1 + 2 * degree v ≤ |V|`, `C_4`-free, and `C_8`-free is impossible.

Proof outline (elementary Moore-layer analysis around `v0`):
1. By `1 + 2 * degree v0 ≤ 11`, `degree v0 ∈ {4, 5}`. If `degree v0 = 5`, edges inside
   `N(v0)` form a matching (by `C_4`-freeness), leaving an unmatched vertex with `≥ 2`
   neighbors in `N_2` and 4 vertices with `≥ 1` each, forcing `|V| ≥ 1 + 5 + 6 = 12 > 11`.
2. Hence `degree v0 = 4`, with `N_1 = {u1, u2, u3, u4}` and `R = V \ ({v0} ∪ N_1)` of size
   `4 ≤ |R| ≤ 6`. Edges inside `N_1` form a matching of size `t ∈ {0, 1, 2}`:
   - `t = 0`: `|N_2| ≥ 8 > 6`, impossible.
   - `t = 1` (`u1 ~ u2`, `u3, u4` unmatched): `|N_2| ≥ 6`, so `R = {w1, w2, a1, a2, b1, b2}`.
     By `C_4`-freeness, `w1 ≁ w2` and each of `w1, w2` has exactly 1 neighbor in `{a1, a2}`
     and 1 in `{b1, b2}`. Any opposite choice yields an explicit 8-cycle
     `(v0, u1, w1, a1, u3, a2, w2, u2, v0)`, so `w1, w2` share two neighbors, contradicting `C_4`-freeness.
   - `t = 2` (bowtie `u1 ~ u2`, `u3 ~ u4`): `N_2` contains 4 distinct neighbors `w1, w2, w3, w4`
     with `Z = R \ {w1, w2, w3, w4}` of size `≤ 2`.
     * No `z ∈ Z` can touch both `{w1, w2}` and `{w3, w4}` (else an explicit 8-cycle).
     * Neither `{w1, w2}` nor `{w3, w4}` can avoid `Z` completely (else all 4 cross-edges
       between them exist, forming a `C_4`).
     * Hence `|Z| = 2`, say `Z = {z1, z2}` with `z1` touching `{w1, w2}` and `z2` touching
       `{w3, w4}`. Then `z1 ≁ z2` (else an explicit 8-cycle), forcing `z1` to connect to
       `w1, w2` and some `u_j ∈ {u3, u4}`, and `z2` to connect to `w3, w4` and some
       `u_i ∈ {u1, u2}`, which produces an explicit 8-cycle `(v0, u_{i'}, w_{i'}, z1, u_j, w_j, z2, u_i, v0)`.
-/

open SimpleGraph

namespace Erdos64NonCubicLe11

private lemma c8_of_eight {V : Type} (G : SimpleGraph V)
    {x0 x1 x2 x3 x4 x5 x6 x7 : V}
    (hnd : ([x0, x1, x2, x3, x4, x5, x6, x7] : List V).Nodup)
    (e0 : G.Adj x0 x1) (e1 : G.Adj x1 x2) (e2 : G.Adj x2 x3) (e3 : G.Adj x3 x4)
    (e4 : G.Adj x4 x5) (e5 : G.Adj x5 x6) (e6 : G.Adj x6 x7) (e7 : G.Adj x7 x0) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  let c : G.Walk x0 x0 :=
    .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil)))))))
  refine ⟨x0, c, ?_, rfl⟩
  refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
  · -- Show c.edges.Nodup directly from hnd (distinct vertices => distinct edges)
    have hpair : ∀ {a b c d : V}, a ≠ c → a ≠ d → b ≠ c → b ≠ d → s(a, b) ≠ s(c, d) := by
      intro a b c d hac had hbc hbd h
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hac rfl
      · exact had rfl
    have hnd_all := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd_all
    rcases hnd_all with ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩, ⟨h12, h13, h14, h15, h16, h17⟩,
      ⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
    simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, List.mem_nil_iff, not_false_eq_true, or_false, not_or, List.nodup_nil, and_true]
    repeat' constructor
    all_goals intro h; rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    all_goals first
      | exact h01 ha | exact h02 ha | exact h03 ha | exact h04 ha | exact h05 ha | exact h06 ha | exact h07 ha
      | exact h12 ha | exact h13 ha | exact h14 ha | exact h15 ha | exact h16 ha | exact h17 ha
      | exact h23 ha | exact h24 ha | exact h25 ha | exact h26 ha | exact h27 ha
      | exact h34 ha | exact h35 ha | exact h36 ha | exact h37 ha
      | exact h45 ha | exact h46 ha | exact h47 ha | exact h56 ha | exact h57 ha | exact h67 ha
      | exact h01 hb | exact h02 hb | exact h03 hb | exact h04 hb | exact h05 hb | exact h06 hb | exact h07 hb
      | exact h12 hb | exact h13 hb | exact h14 hb | exact h15 hb | exact h16 hb | exact h17 hb
      | exact h23 hb | exact h24 hb | exact h25 hb | exact h26 hb | exact h27 hb
      | exact h34 hb | exact h35 hb | exact h36 hb | exact h37 hb
      | exact h45 hb | exact h46 hb | exact h47 hb | exact h56 hb | exact h57 hb | exact h67 hb
      | exact h01 ha.symm | exact h02 ha.symm | exact h03 ha.symm | exact h04 ha.symm | exact h05 ha.symm | exact h06 ha.symm | exact h07 ha.symm
      | exact h12 ha.symm | exact h13 ha.symm | exact h14 ha.symm | exact h15 ha.symm | exact h16 ha.symm | exact h17 ha.symm
      | exact h23 ha.symm | exact h24 ha.symm | exact h25 ha.symm | exact h26 ha.symm | exact h27 ha.symm
      | exact h34 ha.symm | exact h35 ha.symm | exact h36 ha.symm | exact h37 ha.symm
      | exact h45 ha.symm | exact h46 ha.symm | exact h47 ha.symm | exact h56 ha.symm | exact h57 ha.symm | exact h67 ha.symm
      | exact h01 hb.symm | exact h02 hb.symm | exact h03 hb.symm | exact h04 hb.symm | exact h05 hb.symm | exact h06 hb.symm | exact h07 hb.symm
      | exact h12 hb.symm | exact h13 hb.symm | exact h14 hb.symm | exact h15 hb.symm | exact h16 hb.symm | exact h17 hb.symm
      | exact h23 hb.symm | exact h24 hb.symm | exact h25 hb.symm | exact h26 hb.symm | exact h27 hb.symm
      | exact h34 hb.symm | exact h35 hb.symm | exact h36 hb.symm | exact h37 hb.symm
      | exact h45 hb.symm | exact h46 hb.symm | exact h47 hb.symm | exact h56 hb.symm | exact h57 hb.symm | exact h67 hb.symm
  · have hnd' := List.nodup_cons.mp hnd
    have htail : ([x1, x2, x3, x4, x5, x6, x7] : List V).Nodup := hnd'.2
    have hx0 : x0 ∉ ([x1, x2, x3, x4, x5, x6, x7] : List V) := hnd'.1
    have hsup : c.support.tail = [x1, x2, x3, x4, x5, x6, x7] ++ [x0] := rfl
    rw [hsup, List.nodup_append]
    exact ⟨htail, List.nodup_singleton x0, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fun h => hx0 (h ▸ ha)⟩

private theorem noncubic_le_11_false
    (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hle : Fintype.card V ≤ 11)
    (hmin : 3 ≤ G.minDegree)
    (hhi : ∃ v, 4 ≤ G.degree v)
    (hbound : ∀ v, 1 + 2 * G.degree v ≤ Fintype.card V)
    (hcn : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (hc8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) :
    False := by
  classical
  obtain ⟨v0, hv0_ge4⟩ := hhi
  have hv0_le5 : G.degree v0 ≤ 5 := by have := hbound v0; omega
  let N1 : Finset V := G.neighborFinset v0
  let R : Finset V := Finset.univ \ insert v0 N1
  have hv0_not_N1 : v0 ∉ N1 := by simp [N1, SimpleGraph.mem_neighborFinset]
  have hN1_card : N1.card = G.degree v0 := G.card_neighborFinset_eq_degree v0
  have hR_card : R.card + 1 + G.degree v0 = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) (insert v0 N1)
    change R.card + (Finset.univ ∩ insert v0 N1).card = (Finset.univ : Finset V).card at h1
    rw [Finset.univ_inter, Finset.card_insert_of_notMem hv0_not_N1, Finset.card_univ, hN1_card] at h1
    omega
  -- For each u ∈ N1, let B u = N(u) ∩ R
  let B : V → Finset V := fun u => G.neighborFinset u ∩ R
  have hB_disj : (N1 : Set V).PairwiseDisjoint B := by
    intro u1 hu1 u2 hu2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (SimpleGraph.mem_neighborFinset G u1 w).mp (Finset.mem_inter.mp hw1).1
    have h2 := (SimpleGraph.mem_neighborFinset G u2 w).mp (Finset.mem_inter.mp hw2).1
    have hv1 := (SimpleGraph.mem_neighborFinset G v0 u1).mp hu1
    have hv2 := (SimpleGraph.mem_neighborFinset G v0 u2).mp hu2
    have hw_ne : w ≠ v0 := by
      have := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).2
      exact fun h => this (h ▸ Finset.mem_insert_self v0 N1)
    exact hw_ne (hcn u1 u2 w v0 hne h1 h2 hv1.symm hv2.symm)
  -- Each u ∈ N1 has at most 1 neighbor in N1
  have hN1_inter_le1 : ∀ u ∈ N1, (G.neighborFinset u ∩ N1).card ≤ 1 := by
    intro u hu
    have hvu := (SimpleGraph.mem_neighborFinset G v0 u).mp hu
    by_contra hlt; push Not at hlt
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hp hq
    exact hpq (hcn u v0 p q hvu.ne.symm hp.1 hp.2 hq.1 hq.2)
  -- Exact lower bound on (B u).card: ≥ 1 if u has a neighbor in N1, ≥ 2 if not
  have hB_card_ge : ∀ u ∈ N1, (B u).card ≥ if (G.neighborFinset u ∩ N1).Nonempty then 1 else 2 := by
    intro u hu
    have hvu := (SimpleGraph.mem_neighborFinset G v0 u).mp hu
    have hdu : 3 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact le_trans hmin (G.minDegree_le_degree u)
    have hsplit : (B u).card + (G.neighborFinset u ∩ insert v0 N1).card = (G.neighborFinset u).card := by
      have h1 : B u = G.neighborFinset u \ insert v0 N1 := by
        ext x; simp [B, R, Finset.mem_inter, Finset.mem_sdiff]
      rw [h1]; exact Finset.card_sdiff_add_card_inter _ _
    have hv_in : v0 ∈ G.neighborFinset u ∩ insert v0 N1 :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u v0).mpr hvu.symm, Finset.mem_insert_self v0 N1⟩
    have hins : G.neighborFinset u ∩ insert v0 N1 = insert v0 (G.neighborFinset u ∩ N1) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, rfl | hxN⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxN⟩
      · rintro (hxv | ⟨hx, hxN⟩)
        · rw [hxv]; exact ⟨(SimpleGraph.mem_neighborFinset G u v0).mpr hvu.symm, Or.inl rfl⟩
        · exact ⟨hx, Or.inr hxN⟩
    have hv_not : v0 ∉ G.neighborFinset u ∩ N1 := fun h => hv0_not_N1 (Finset.mem_inter.mp h).2
    rw [hins, Finset.card_insert_of_notMem hv_not] at hsplit
    have hle1 := hN1_inter_le1 u hu
    split_ifs with hne
    · omega
    · have h0 : (G.neighborFinset u ∩ N1).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      omega
  have hsum_B_le_R : ∑ u ∈ N1, (B u).card ≤ R.card := by
    rw [← Finset.card_biUnion hB_disj]
    exact Finset.card_le_card (fun x hx => by
      obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hxu).2)
  -- Case 1: degree v0 = 5 => |R| <= 5, yet N1 (size 5) has an unmatched vertex (since edges inside N1 form a matching => even count)
  by_cases hd5 : G.degree v0 = 5
  · have hR_le5 : R.card ≤ 5 := by omega
    -- Matched vertices in N1 form an involution with no fixed points, so even cardinality; since |N1| = 5 is odd, some u0 ∈ N1 is unmatched!
    let M1 := N1.filter (fun u => (G.neighborFinset u ∩ N1).Nonempty)
    have hM1_even : Even M1.card := by
      -- Map each u ∈ M1 to its unique neighbor in N1
      let mate (u : V) : V :=
        if h : (G.neighborFinset u ∩ N1).Nonempty then Classical.choose h else u
      have hmate_spec : ∀ u ∈ M1, mate u ∈ M1 ∧ mate u ≠ u ∧ mate (mate u) = u := by
        intro u hu
        have huN := (Finset.mem_filter.mp hu).1
        have hne := (Finset.mem_filter.mp hu).2
        have hmu : mate u ∈ G.neighborFinset u ∩ N1 := by simp only [mate, dif_pos hne]; exact Classical.choose_spec hne
        have hadj : G.Adj u (mate u) := (SimpleGraph.mem_neighborFinset G u (mate u)).mp (Finset.mem_inter.mp hmu).1
        have hmuN : mate u ∈ N1 := (Finset.mem_inter.mp hmu).2
        have hne' : (G.neighborFinset (mate u) ∩ N1).Nonempty :=
          ⟨u, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G (mate u) u).mpr hadj.symm, huN⟩⟩
        have hmuM : mate u ∈ M1 := Finset.mem_filter.mpr ⟨hmuN, hne'⟩
        have hback : mate (mate u) ∈ G.neighborFinset (mate u) ∩ N1 := by
          simp only [mate, dif_pos hne']; exact Classical.choose_spec hne'
        have hle1 := hN1_inter_le1 (mate u) hmuN
        have hcard1 : (G.neighborFinset (mate u) ∩ N1).card = 1 := by
          have := Finset.card_pos.mpr hne'; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have h1 : mate (mate u) = x := Finset.mem_singleton.mp (hx ▸ hback)
        have h2 : u = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G (mate u) u).mpr hadj.symm, huN⟩)
        exact ⟨hmuM, hadj.ne.symm, h1.trans h2.symm⟩
      -- Partition M1 into pairs {u, mate u} -> card = 2 * (# pairs)
      let Pairs : Finset (Finset V) := M1.image (fun u => {u, mate u})
      have hbi : M1 = Pairs.biUnion id := by
        ext u; simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, id_eq]
        constructor
        · intro hu; exact ⟨{u, mate u}, ⟨u, hu, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, hu⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hx
          · exact (hmate_spec x hx).1
      have hpw : (Pairs : Set (Finset V)).PairwiseDisjoint id := by
        intro P1 h1 P2 h2 hne
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp h2
        rw [Function.onFun, Finset.disjoint_left]
        intro w hw1 hw2
        simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        have hs1 := hmate_spec x1 hx1; have hs2 := hmate_spec x2 hx2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · subst h; exact hne rfl
        · subst h; exact hne (by rw [hs2.2.2]; exact Finset.pair_comm (mate x2) x2)
        · subst h; exact hne (by rw [hs1.2.2]; exact Finset.pair_comm x1 (mate x1))
        · have heq : x1 = x2 := by rw [← hs1.2.2, h, hs2.2.2]
          subst heq; exact hne rfl
      have hcard2 : M1.card = 2 * Pairs.card := by
        rw [hbi, Finset.card_biUnion hpw]
        have hinner : ∀ P ∈ Pairs, P.card = 2 := by
          intro P hP; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
          exact Finset.card_pair (hmate_spec x hx).2.1.symm
        dsimp only [id_eq]; rw [Finset.sum_congr rfl hinner]; simp [mul_comm]
      exact ⟨Pairs.card, by omega⟩
    have hex_unmatched : ∃ u0 ∈ N1, ¬ (G.neighborFinset u0 ∩ N1).Nonempty := by
      by_contra hno; push Not at hno
      have hEq : M1 = N1 := by
        ext u; simp only [M1, Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hno u h⟩⟩
      rw [hEq, hN1_card, hd5] at hM1_even
      obtain ⟨k, hk⟩ := hM1_even; omega
    obtain ⟨u0, hu0, hu0_un⟩ := hex_unmatched
    have hge2 : 2 ≤ (B u0).card := by have := hB_card_ge u0 hu0; rw [if_neg hu0_un] at this; exact this
    have hrest : ∑ u ∈ N1.erase u0, (B u).card ≥ 4 := by
      have h1 : ∑ u ∈ N1.erase u0, (B u).card ≥ ∑ _u ∈ N1.erase u0, 1 :=
        Finset.sum_le_sum (fun u hu => by
          have := hB_card_ge u (Finset.mem_of_mem_erase hu); split_ifs at this <;> omega)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu0, hN1_card, hd5] at h1
      omega
    have hsplit := Finset.add_sum_erase N1 (fun u => (B u).card) hu0
    omega
  -- Case 2: degree v0 = 4, |R| in {4, 5, 6}
  have hd4 : G.degree v0 = 4 := by omega
  have hR_le6 : R.card ≤ 6 := by omega
  have hN1_4 : N1.card = 4 := by rw [hN1_card, hd4]
  -- Helper: any w ∈ B u has u as its ONLY neighbor in insert v0 N1
  have hB_only_u : ∀ {u w : V}, u ∈ N1 → w ∈ B u → ∀ x ∈ insert v0 N1, G.Adj w x → x = u := by
    intro u w hu hw x hx hwx
    have hwR := (Finset.mem_inter.mp hw).2
    have hwu := ((SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1).symm
    have hw_not_v0 : w ≠ v0 := fun h => (Finset.mem_sdiff.mp hwR).2 (h ▸ Finset.mem_insert_self v0 N1)
    rcases Finset.mem_insert.mp hx with hxv | hxN
    · rw [hxv] at hwx
      exact absurd ((SimpleGraph.mem_neighborFinset G v0 w).mpr hwx.symm)
        (fun h => (Finset.mem_sdiff.mp hwR).2 (Finset.mem_insert_of_mem h))
    · by_contra hxu
      have hvu := (SimpleGraph.mem_neighborFinset G v0 u).mp hu
      have hvx := (SimpleGraph.mem_neighborFinset G v0 x).mp hxN
      exact hw_not_v0 (hcn u x w v0 (Ne.symm hxu) hwu.symm hwx.symm hvu.symm hvx.symm)
  -- Helper: any w ∈ B u has ≥ 2 neighbors in R
  have hB_degR : ∀ {u w : V}, u ∈ N1 → w ∈ B u → 2 ≤ (G.neighborFinset w ∩ R).card := by
    intro u w hu hw
    have hdw : 3 ≤ (G.neighborFinset w).card := by
      rw [G.card_neighborFinset_eq_degree]; exact le_trans hmin (G.minDegree_le_degree w)
    have hsplit : (G.neighborFinset w ∩ R).card + (G.neighborFinset w ∩ insert v0 N1).card = (G.neighborFinset w).card := by
      have h1 : G.neighborFinset w ∩ R = G.neighborFinset w \ insert v0 N1 := by
        ext x; simp [R, Finset.mem_inter, Finset.mem_sdiff]
      rw [h1]; exact Finset.card_sdiff_add_card_inter _ _
    have hsub : G.neighborFinset w ∩ insert v0 N1 ⊆ {u} := by
      intro x hx
      rw [Finset.mem_singleton]
      exact hB_only_u hu hw x (Finset.mem_inter.mp hx).2 ((SimpleGraph.mem_neighborFinset G w x).mp (Finset.mem_inter.mp hx).1)
    have hle1 : (G.neighborFinset w ∩ insert v0 N1).card ≤ 1 := by
      calc _ ≤ ({u} : Finset V).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton u
    omega
  -- Case split on whether N1 has ANY edge (t = 0 vs t >= 1)
  by_cases hhasEdge : ∃ u1 ∈ N1, ∃ u2 ∈ N1, G.Adj u1 u2
  · obtain ⟨u1, hu1, u2, hu2, hu12⟩ := hhasEdge
    have hu1_ne_u2 : u1 ≠ u2 := hu12.ne
    have hrem_card : ((N1.erase u1).erase u2).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu1_ne_u2.symm, hu2⟩),
          Finset.card_erase_of_mem hu1, hN1_4]
    obtain ⟨u3, u4, hu34_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hu3_mem : u3 ∈ (N1.erase u1).erase u2 := hrem_eq ▸ Finset.mem_insert_self u3 {u4}
    have hu4_mem : u4 ∈ (N1.erase u1).erase u2 := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u4)
    have hu3 : u3 ∈ N1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_mem).2).2
    have hu4 : u4 ∈ N1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu4_mem).2).2
    have hu3_ne_u2 : u3 ≠ u2 := (Finset.mem_erase.mp hu3_mem).1
    have hu3_ne_u1 : u3 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_mem).2).1
    have hu4_ne_u2 : u4 ≠ u2 := (Finset.mem_erase.mp hu4_mem).1
    have hu4_ne_u1 : u4 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu4_mem).2).1
    have hN1_eq : N1 = {u1, u2, u3, u4} := by
      ext x; constructor
      · intro hx
        by_cases h1 : x = u1
        · subst h1; simp
        · by_cases h2 : x = u2
          · subst h2; simp
          · have : x ∈ (N1.erase u1).erase u2 := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩
            rw [hrem_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl <;> simp
      · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hv1 : G.Adj v0 u1 := (SimpleGraph.mem_neighborFinset G v0 u1).mp hu1
    have hv2 : G.Adj v0 u2 := (SimpleGraph.mem_neighborFinset G v0 u2).mp hu2
    have hv3 : G.Adj v0 u3 := (SimpleGraph.mem_neighborFinset G v0 u3).mp hu3
    have hv4 : G.Adj v0 u4 := (SimpleGraph.mem_neighborFinset G v0 u4).mp hu4
    -- Neither u3 nor u4 can be adjacent to u1 or u2 (since u1 ~ u2 already uses their 1 N1-neighbor!)
    have hno_u1_u3 : ¬ G.Adj u1 u3 := fun h => hu3_ne_u2 (hcn u1 v0 u3 u2 hv1.ne.symm h hv3 hu12 hv2)
    have hno_u1_u4 : ¬ G.Adj u1 u4 := fun h => hu4_ne_u2 (hcn u1 v0 u4 u2 hv1.ne.symm h hv4 hu12 hv2)
    have hno_u2_u3 : ¬ G.Adj u2 u3 := fun h => hu3_ne_u1 (hcn u2 v0 u3 u1 hv2.ne.symm h hv3 hu12.symm hv1)
    have hno_u2_u4 : ¬ G.Adj u2 u4 := fun h => hu4_ne_u1 (hcn u2 v0 u4 u1 hv2.ne.symm h hv4 hu12.symm hv1)
    -- Pick w1 ∈ B u1, w2 ∈ B u2
    have hB1_pos : 1 ≤ (B u1).card := by have := hB_card_ge u1 hu1; split_ifs at this <;> omega
    have hB2_pos : 1 ≤ (B u2).card := by have := hB_card_ge u2 hu2; split_ifs at this <;> omega
    obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < (B u1).card)
    obtain ⟨w2, hw2⟩ := Finset.card_pos.mp (by omega : 0 < (B u2).card)
    have hu1w1 : G.Adj u1 w1 := (SimpleGraph.mem_neighborFinset G u1 w1).mp (Finset.mem_inter.mp hw1).1
    have hu2w2 : G.Adj u2 w2 := (SimpleGraph.mem_neighborFinset G u2 w2).mp (Finset.mem_inter.mp hw2).1
    have hw1_ne_w2 : w1 ≠ w2 := fun h =>
      Finset.disjoint_left.mp (hB_disj hu1 hu2 hu1_ne_u2) hw1 (h ▸ hw2)
    have hno_w1_w2 : ¬ G.Adj w1 w2 := fun h =>
      hu1_ne_u2 (by
        have := hcn u1 w2 u2 w1 (fun heq => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).2).2 (heq ▸ Finset.mem_insert_of_mem hu1))
          hu12 hu2w2.symm hu1w1 h.symm
        exact absurd this (fun heq => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).2 (heq ▸ Finset.mem_insert_of_mem hu2)))
    -- Split on whether u3 ~ u4 (t = 2 bowtie vs t = 1)
    by_cases hu34 : G.Adj u3 u4
    · -- === SUBCASE t = 2 (bowtie: u1 ~ u2, u3 ~ u4) ===
      have hB3_pos : 1 ≤ (B u3).card := by have := hB_card_ge u3 hu3; split_ifs at this <;> omega
      have hB4_pos : 1 ≤ (B u4).card := by have := hB_card_ge u4 hu4; split_ifs at this <;> omega
      obtain ⟨w3, hw3⟩ := Finset.card_pos.mp (by omega : 0 < (B u3).card)
      obtain ⟨w4, hw4⟩ := Finset.card_pos.mp (by omega : 0 < (B u4).card)
      have hu3w3 : G.Adj u3 w3 := (SimpleGraph.mem_neighborFinset G u3 w3).mp (Finset.mem_inter.mp hw3).1
      have hu4w4 : G.Adj u4 w4 := (SimpleGraph.mem_neighborFinset G u4 w4).mp (Finset.mem_inter.mp hw4).1
      have hw1_ne_w3 : w1 ≠ w3 := fun h => Finset.disjoint_left.mp (hB_disj hu1 hu3 hu3_ne_u1.symm) hw1 (h ▸ hw3)
      have hw1_ne_w4 : w1 ≠ w4 := fun h => Finset.disjoint_left.mp (hB_disj hu1 hu4 hu4_ne_u1.symm) hw1 (h ▸ hw4)
      have hw2_ne_w3 : w2 ≠ w3 := fun h => Finset.disjoint_left.mp (hB_disj hu2 hu3 hu3_ne_u2.symm) hw2 (h ▸ hw3)
      have hw2_ne_w4 : w2 ≠ w4 := fun h => Finset.disjoint_left.mp (hB_disj hu2 hu4 hu4_ne_u2.symm) hw2 (h ▸ hw4)
      have hw3_ne_w4 : w3 ≠ w4 := fun h => Finset.disjoint_left.mp (hB_disj hu3 hu4 hu34_ne) hw3 (h ▸ hw4)
      have hno_w3_w4 : ¬ G.Adj w3 w4 := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw3).2).2 (by
          have := hcn u3 w4 u4 w3 (fun heq => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw4).2).2 (heq ▸ Finset.mem_insert_of_mem hu3))
            hu34 hu4w4.symm hu3w3 h.symm
          exact this ▸ Finset.mem_insert_of_mem hu4)
      let W : Finset V := {w1, w2, w3, w4}
      have hW_sub : W ⊆ R := by
        intro x hx; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (Finset.mem_inter.mp hw1).2
        · exact (Finset.mem_inter.mp hw2).2
        · exact (Finset.mem_inter.mp hw3).2
        · exact (Finset.mem_inter.mp hw4).2
      have hW_card : W.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw3_ne_w4]
        · simp [hw2_ne_w3, hw2_ne_w4]
        · simp [hw1_ne_w2, hw1_ne_w3, hw1_ne_w4]
      let Z : Finset V := R \ W
      have hZ_card : Z.card ≤ 2 := by
        have h1 := Finset.card_sdiff_add_card_inter R W
        change Z.card + (R ∩ W).card = R.card at h1
        rw [Finset.inter_eq_right.mpr hW_sub, hW_card] at h1; omega
      -- Helper: any x ∈ R is distinct from v0, u1, u2, u3, u4
      have hR_ne : ∀ x ∈ R, x ≠ v0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 ∧ x ≠ u4 := by
        intro x hx
        have hnot := (Finset.mem_sdiff.mp hx).2
        refine ⟨fun h => hnot (h ▸ Finset.mem_insert_self v0 N1),
                fun h => hnot (h ▸ Finset.mem_insert_of_mem hu1),
                fun h => hnot (h ▸ Finset.mem_insert_of_mem hu2),
                fun h => hnot (h ▸ Finset.mem_insert_of_mem hu3),
                fun h => hnot (h ▸ Finset.mem_insert_of_mem hu4)⟩
      -- (F3) Neither {w1, w2} nor {w3, w4} can have zero edges to Z
      have hW12_needs_Z : ∃ z ∈ Z, G.Adj w1 z ∨ G.Adj w2 z := by
        by_contra hno; push Not at hno
        have hsub1 : G.neighborFinset w1 ∩ R ⊆ {w3, w4} := by
          intro x hx
          have hwx := (SimpleGraph.mem_neighborFinset G w1 x).mp (Finset.mem_inter.mp hx).1
          have hxR := (Finset.mem_inter.mp hx).2
          have hxW : x ∈ W := by
            by_contra hnotW; exact (hno x (Finset.mem_sdiff.mpr ⟨hxR, hnotW⟩)).1 hwx
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
          rcases hxW with rfl | rfl | rfl | rfl
          · exact absurd rfl hwx.ne
          · exact absurd hwx hno_w1_w2
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hsub2 : G.neighborFinset w2 ∩ R ⊆ {w3, w4} := by
          intro x hx
          have hwx := (SimpleGraph.mem_neighborFinset G w2 x).mp (Finset.mem_inter.mp hx).1
          have hxR := (Finset.mem_inter.mp hx).2
          have hxW : x ∈ W := by
            by_contra hnotW; exact (hno x (Finset.mem_sdiff.mpr ⟨hxR, hnotW⟩)).2 hwx
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
          rcases hxW with rfl | rfl | rfl | rfl
          · exact absurd hwx.symm hno_w1_w2
          · exact absurd rfl hwx.ne
          · exact Or.inl rfl
          · exact Or.inr rfl
        have heq1 : G.neighborFinset w1 ∩ R = {w3, w4} :=
          Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair hw3_ne_w4]; exact hB_degR hu1 hw1)
        have heq2 : G.neighborFinset w2 ∩ R = {w3, w4} :=
          Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hw3_ne_w4]; exact hB_degR hu2 hw2)
        have h13 : G.Adj w1 w3 := (SimpleGraph.mem_neighborFinset G w1 w3).mp (Finset.mem_inter.mp (heq1 ▸ Finset.mem_insert_self w3 {w4})).1
        have h14 : G.Adj w1 w4 := (SimpleGraph.mem_neighborFinset G w1 w4).mp (Finset.mem_inter.mp (heq1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w4))).1
        have h23 : G.Adj w2 w3 := (SimpleGraph.mem_neighborFinset G w2 w3).mp (Finset.mem_inter.mp (heq2 ▸ Finset.mem_insert_self w3 {w4})).1
        have h24 : G.Adj w2 w4 := (SimpleGraph.mem_neighborFinset G w2 w4).mp (Finset.mem_inter.mp (heq2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w4))).1
        exact hw3_ne_w4 (hcn w1 w2 w3 w4 hw1_ne_w2 h13 h23 h14 h24)
      have hW34_needs_Z : ∃ z ∈ Z, G.Adj w3 z ∨ G.Adj w4 z := by
        by_contra hno; push Not at hno
        have hsub3 : G.neighborFinset w3 ∩ R ⊆ {w1, w2} := by
          intro x hx
          have hwx := (SimpleGraph.mem_neighborFinset G w3 x).mp (Finset.mem_inter.mp hx).1
          have hxR := (Finset.mem_inter.mp hx).2
          have hxW : x ∈ W := by
            by_contra hnotW; exact (hno x (Finset.mem_sdiff.mpr ⟨hxR, hnotW⟩)).1 hwx
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
          rcases hxW with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hwx.ne
          · exact absurd hwx hno_w3_w4
        have hsub4 : G.neighborFinset w4 ∩ R ⊆ {w1, w2} := by
          intro x hx
          have hwx := (SimpleGraph.mem_neighborFinset G w4 x).mp (Finset.mem_inter.mp hx).1
          have hxR := (Finset.mem_inter.mp hx).2
          have hxW : x ∈ W := by
            by_contra hnotW; exact (hno x (Finset.mem_sdiff.mpr ⟨hxR, hnotW⟩)).2 hwx
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
          rcases hxW with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hwx.symm hno_w3_w4
          · exact absurd rfl hwx.ne
        have heq3 : G.neighborFinset w3 ∩ R = {w1, w2} :=
          Finset.eq_of_subset_of_card_le hsub3 (by rw [Finset.card_pair hw1_ne_w2]; exact hB_degR hu3 hw3)
        have heq4 : G.neighborFinset w4 ∩ R = {w1, w2} :=
          Finset.eq_of_subset_of_card_le hsub4 (by rw [Finset.card_pair hw1_ne_w2]; exact hB_degR hu4 hw4)
        have h31 : G.Adj w3 w1 := (SimpleGraph.mem_neighborFinset G w3 w1).mp (Finset.mem_inter.mp (heq3 ▸ Finset.mem_insert_self w1 {w2})).1
        have h32 : G.Adj w3 w2 := (SimpleGraph.mem_neighborFinset G w3 w2).mp (Finset.mem_inter.mp (heq3 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).1
        have h41 : G.Adj w4 w1 := (SimpleGraph.mem_neighborFinset G w4 w1).mp (Finset.mem_inter.mp (heq4 ▸ Finset.mem_insert_self w1 {w2})).1
        have h42 : G.Adj w4 w2 := (SimpleGraph.mem_neighborFinset G w4 w2).mp (Finset.mem_inter.mp (heq4 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).1
        exact hw1_ne_w2 (hcn w3 w4 w1 w2 hw3_ne_w4 h31 h41 h32 h42)
      -- (F4) No z ∈ Z can touch both {w1, w2} and {w3, w4} (explicit 8-cycle!)
      have hZ_no_both : ∀ z ∈ Z, ¬ ((G.Adj w1 z ∨ G.Adj w2 z) ∧ (G.Adj w3 z ∨ G.Adj w4 z)) := by
        intro z hz ⟨h12, h34⟩
        have hzR := (Finset.mem_sdiff.mp hz).1
        have hzW := (Finset.mem_sdiff.mp hz).2
        have hzne := hR_ne z hzR
        have hz_ne_w1 : z ≠ w1 := fun h => hzW (h ▸ by simp [W])
        have hz_ne_w2 : z ≠ w2 := fun h => hzW (h ▸ by simp [W])
        have hz_ne_w3 : z ≠ w3 := fun h => hzW (h ▸ by simp [W])
        have hz_ne_w4 : z ≠ w4 := fun h => hzW (h ▸ by simp [W])
        have h1ne := hR_ne w1 (Finset.mem_inter.mp hw1).2
        have h2ne := hR_ne w2 (Finset.mem_inter.mp hw2).2
        have h3ne := hR_ne w3 (Finset.mem_inter.mp hw3).2
        have h4ne := hR_ne w4 (Finset.mem_inter.mp hw4).2
        rcases h12 with h1z | h2z <;> rcases h34 with h3z | h4z
        · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
            hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
            hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
            h1ne, h3ne, hzne, h1ne.1.symm, h1ne.2.1.symm, h1ne.2.2.1.symm, h1ne.2.2.2.1.symm, h1ne.2.2.2.2.symm,
            h3ne.1.symm, h3ne.2.1.symm, h3ne.2.2.1.symm, h3ne.2.2.2.1.symm, h3ne.2.2.2.2.symm,
            hzne.1.symm, hzne.2.1.symm, hzne.2.2.1.symm, hzne.2.2.2.1.symm, hzne.2.2.2.2.symm,
            hz_ne_w1, hz_ne_w1.symm, hz_ne_w3, hz_ne_w3.symm, hw1_ne_w3, hw1_ne_w3.symm])
            hv2 hu12.symm hu1w1 h1z h3z.symm hu3w3.symm hu34 hv4.symm)
        · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
            hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
            hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
            h1ne, h4ne, hzne, h1ne.1.symm, h1ne.2.1.symm, h1ne.2.2.1.symm, h1ne.2.2.2.1.symm, h1ne.2.2.2.2.symm,
            h4ne.1.symm, h4ne.2.1.symm, h4ne.2.2.1.symm, h4ne.2.2.2.1.symm, h4ne.2.2.2.2.symm,
            hzne.1.symm, hzne.2.1.symm, hzne.2.2.1.symm, hzne.2.2.2.1.symm, hzne.2.2.2.2.symm,
            hz_ne_w1, hz_ne_w1.symm, hz_ne_w4, hz_ne_w4.symm, hw1_ne_w4, hw1_ne_w4.symm])
            hv2 hu12.symm hu1w1 h1z h4z.symm hu4w4.symm hu34.symm hv3.symm)
        · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
            hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
            hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
            h2ne, h3ne, hzne, h2ne.1.symm, h2ne.2.1.symm, h2ne.2.2.1.symm, h2ne.2.2.2.1.symm, h2ne.2.2.2.2.symm,
            h3ne.1.symm, h3ne.2.1.symm, h3ne.2.2.1.symm, h3ne.2.2.2.1.symm, h3ne.2.2.2.2.symm,
            hzne.1.symm, hzne.2.1.symm, hzne.2.2.1.symm, hzne.2.2.2.1.symm, hzne.2.2.2.2.symm,
            hz_ne_w2, hz_ne_w2.symm, hz_ne_w3, hz_ne_w3.symm, hw2_ne_w3, hw2_ne_w3.symm])
            hv1 hu12 hu2w2 h2z h3z.symm hu3w3.symm hu34 hv4.symm)
        · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
            hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
            hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
            h2ne, h4ne, hzne, h2ne.1.symm, h2ne.2.1.symm, h2ne.2.2.1.symm, h2ne.2.2.2.1.symm, h2ne.2.2.2.2.symm,
            h4ne.1.symm, h4ne.2.1.symm, h4ne.2.2.1.symm, h4ne.2.2.2.1.symm, h4ne.2.2.2.2.symm,
            hzne.1.symm, hzne.2.1.symm, hzne.2.2.1.symm, hzne.2.2.2.1.symm, hzne.2.2.2.2.symm,
            hz_ne_w2, hz_ne_w2.symm, hz_ne_w4, hz_ne_w4.symm, hw2_ne_w4, hw2_ne_w4.symm])
            hv1 hu12 hu2w2 h2z h4z.symm hu4w4.symm hu34.symm hv3.symm)
      -- Pick z1 ∈ Z touching W12 and z2 ∈ Z touching W34; they must be distinct, so Z = {z1, z2}!
      obtain ⟨z1, hz1, hz1_12⟩ := hW12_needs_Z
      obtain ⟨z2, hz2, hz2_34⟩ := hW34_needs_Z
      have hz1_ne_z2 : z1 ≠ z2 := fun h => hZ_no_both z1 hz1 ⟨hz1_12, h ▸ hz2_34⟩
      have hZ_eq : Z = {z1, z2} :=
        (Finset.eq_of_subset_of_card_le (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hz1_ne_z2]; exact hZ_card)).symm
      have hz1_no_34 : ¬ G.Adj w3 z1 ∧ ¬ G.Adj w4 z1 :=
        ⟨fun h => hZ_no_both z1 hz1 ⟨hz1_12, Or.inl h⟩, fun h => hZ_no_both z1 hz1 ⟨hz1_12, Or.inr h⟩⟩
      have hz2_no_12 : ¬ G.Adj w1 z2 ∧ ¬ G.Adj w2 z2 :=
        ⟨fun h => hZ_no_both z2 hz2 ⟨Or.inl h, hz2_34⟩, fun h => hZ_no_both z2 hz2 ⟨Or.inr h, hz2_34⟩⟩
      have h1ne := hR_ne w1 (Finset.mem_inter.mp hw1).2
      have h2ne := hR_ne w2 (Finset.mem_inter.mp hw2).2
      have h3ne := hR_ne w3 (Finset.mem_inter.mp hw3).2
      have h4ne := hR_ne w4 (Finset.mem_inter.mp hw4).2
      have hz1ne := hR_ne z1 (Finset.mem_sdiff.mp hz1).1
      have hz2ne := hR_ne z2 (Finset.mem_sdiff.mp hz2).1
      have hz1W := (Finset.mem_sdiff.mp hz1).2
      have hz2W := (Finset.mem_sdiff.mp hz2).2
      have hz1_ne_w1 : z1 ≠ w1 := fun h => hz1W (h ▸ by simp [W])
      have hz1_ne_w2 : z1 ≠ w2 := fun h => hz1W (h ▸ by simp [W])
      have hz1_ne_w3 : z1 ≠ w3 := fun h => hz1W (h ▸ by simp [W])
      have hz1_ne_w4 : z1 ≠ w4 := fun h => hz1W (h ▸ by simp [W])
      have hz2_ne_w1 : z2 ≠ w1 := fun h => hz2W (h ▸ by simp [W])
      have hz2_ne_w2 : z2 ≠ w2 := fun h => hz2W (h ▸ by simp [W])
      have hz2_ne_w3 : z2 ≠ w3 := fun h => hz2W (h ▸ by simp [W])
      have hz2_ne_w4 : z2 ≠ w4 := fun h => hz2W (h ▸ by simp [W])
      -- (F5) z1 ≁ z2 (else explicit 8-cycle!)
      have hno_z1_z2 : ¬ G.Adj z1 z2 := by
        intro hz12
        rcases hz1_12 with h1z | h2z <;> rcases hz2_34 with h3z | h4z
        · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
            hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
            hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
            h1ne, h3ne, hz1ne, hz2ne,
            h1ne.1.symm, h1ne.2.1.symm, h1ne.2.2.1.symm, h1ne.2.2.2.1.symm, h1ne.2.2.2.2.symm,
            h3ne.1.symm, h3ne.2.1.symm, h3ne.2.2.1.symm, h3ne.2.2.2.1.symm, h3ne.2.2.2.2.symm,
            hz1ne.1.symm, hz1ne.2.1.symm, hz1ne.2.2.1.symm, hz1ne.2.2.2.1.symm, hz1ne.2.2.2.2.symm,
            hz2ne.1.symm, hz2ne.2.1.symm, hz2ne.2.2.1.symm, hz2ne.2.2.2.1.symm, hz2ne.2.2.2.2.symm,
            hz1_ne_z2, hz1_ne_z2.symm, hz1_ne_w1, hz1_ne_w1.symm, hz1_ne_w3, hz1_ne_w3.symm,
            hz2_ne_w1, hz2_ne_w1.symm, hz2_ne_w3, hz2_ne_w3.symm, hw1_ne_w3, hw1_ne_w3.symm])
            hv1 hu1w1 h1z hz12 h3z.symm hu3w3.symm hu34 hv4.symm)
        · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
            hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
            hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
            h1ne, h4ne, hz1ne, hz2ne,
            h1ne.1.symm, h1ne.2.1.symm, h1ne.2.2.1.symm, h1ne.2.2.2.1.symm, h1ne.2.2.2.2.symm,
            h4ne.1.symm, h4ne.2.1.symm, h4ne.2.2.1.symm, h4ne.2.2.2.1.symm, h4ne.2.2.2.2.symm,
            hz1ne.1.symm, hz1ne.2.1.symm, hz1ne.2.2.1.symm, hz1ne.2.2.2.1.symm, hz1ne.2.2.2.2.symm,
            hz2ne.1.symm, hz2ne.2.1.symm, hz2ne.2.2.1.symm, hz2ne.2.2.2.1.symm, hz2ne.2.2.2.2.symm,
            hz1_ne_z2, hz1_ne_z2.symm, hz1_ne_w1, hz1_ne_w1.symm, hz1_ne_w4, hz1_ne_w4.symm,
            hz2_ne_w1, hz2_ne_w1.symm, hz2_ne_w4, hz2_ne_w4.symm, hw1_ne_w4, hw1_ne_w4.symm])
            hv1 hu1w1 h1z hz12 h4z.symm hu4w4.symm hu34.symm hv3.symm)
        · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
            hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
            hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
            h2ne, h3ne, hz1ne, hz2ne,
            h2ne.1.symm, h2ne.2.1.symm, h2ne.2.2.1.symm, h2ne.2.2.2.1.symm, h2ne.2.2.2.2.symm,
            h3ne.1.symm, h3ne.2.1.symm, h3ne.2.2.1.symm, h3ne.2.2.2.1.symm, h3ne.2.2.2.2.symm,
            hz1ne.1.symm, hz1ne.2.1.symm, hz1ne.2.2.1.symm, hz1ne.2.2.2.1.symm, hz1ne.2.2.2.2.symm,
            hz2ne.1.symm, hz2ne.2.1.symm, hz2ne.2.2.1.symm, hz2ne.2.2.2.1.symm, hz2ne.2.2.2.2.symm,
            hz1_ne_z2, hz1_ne_z2.symm, hz1_ne_w2, hz1_ne_w2.symm, hz1_ne_w3, hz1_ne_w3.symm,
            hz2_ne_w2, hz2_ne_w2.symm, hz2_ne_w3, hz2_ne_w3.symm, hw2_ne_w3, hw2_ne_w3.symm])
            hv2 hu2w2 h2z hz12 h3z.symm hu3w3.symm hu34 hv4.symm)
        · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
            hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
            hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
            h2ne, h4ne, hz1ne, hz2ne,
            h2ne.1.symm, h2ne.2.1.symm, h2ne.2.2.1.symm, h2ne.2.2.2.1.symm, h2ne.2.2.2.2.symm,
            h4ne.1.symm, h4ne.2.1.symm, h4ne.2.2.1.symm, h4ne.2.2.2.1.symm, h4ne.2.2.2.2.symm,
            hz1ne.1.symm, hz1ne.2.1.symm, hz1ne.2.2.1.symm, hz1ne.2.2.2.1.symm, hz1ne.2.2.2.2.symm,
            hz2ne.1.symm, hz2ne.2.1.symm, hz2ne.2.2.1.symm, hz2ne.2.2.2.1.symm, hz2ne.2.2.2.2.symm,
            hz1_ne_z2, hz1_ne_z2.symm, hz1_ne_w2, hz1_ne_w2.symm, hz1_ne_w4, hz1_ne_w4.symm,
            hz2_ne_w2, hz2_ne_w2.symm, hz2_ne_w4, hz2_ne_w4.symm, hw2_ne_w4, hw2_ne_w4.symm])
            hv2 hu2w2 h2z hz12 h4z.symm hu4w4.symm hu34.symm hv3.symm)
      -- Now deg(z1) >= 3 forces z1 ~ w1, z1 ~ w2, and z1 ~ u3 or u4
      have hz1_N1_le1 : (G.neighborFinset z1 ∩ N1).card ≤ 1 := by
        by_contra hlt; push Not at hlt
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hp hq
        exact hpq (hcn z1 v0 p q hz1ne.1 hp.1 hp.2 hq.1 hq.2)
      have hz1_R_sub : G.neighborFinset z1 ∩ R ⊆ {w1, w2} := by
        intro x hx
        have hzx := (SimpleGraph.mem_neighborFinset G z1 x).mp (Finset.mem_inter.mp hx).1
        have hxR := (Finset.mem_inter.mp hx).2
        by_cases hxW : x ∈ W
        · simp only [W, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
          rcases hxW with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hzx.symm hz1_no_34.1
          · exact absurd hzx.symm hz1_no_34.2
        · have hxZ : x ∈ Z := Finset.mem_sdiff.mpr ⟨hxR, hxW⟩
          rw [hZ_eq] at hxZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ
          rcases hxZ with rfl | rfl
          · exact absurd rfl hzx.ne
          · exact absurd hzx hno_z1_z2
      have hz1_not_v0 : v0 ∉ G.neighborFinset z1 := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz1).1).2
          (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v0 z1).mpr ((SimpleGraph.mem_neighborFinset G z1 v0).mp h).symm))
      have hz1_deg_split : (G.neighborFinset z1 ∩ R).card + (G.neighborFinset z1 ∩ N1).card = (G.neighborFinset z1).card := by
        have h1 : G.neighborFinset z1 ∩ R = G.neighborFinset z1 \ insert v0 N1 := by
          ext x; simp [R, Finset.mem_inter, Finset.mem_sdiff]
        have h2 : G.neighborFinset z1 ∩ insert v0 N1 = G.neighborFinset z1 ∩ N1 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.resolve_left (fun hxv => hz1_not_v0 (hxv ▸ hx))⟩, fun ⟨hx, h⟩ => ⟨hx, Or.inr h⟩⟩
        rw [h1, ← h2]; exact Finset.card_sdiff_add_card_inter _ _
      have hdz1 : 3 ≤ (G.neighborFinset z1).card := by
        rw [G.card_neighborFinset_eq_degree]; exact le_trans hmin (G.minDegree_le_degree z1)
      have hz1_R_eq : G.neighborFinset z1 ∩ R = {w1, w2} :=
        Finset.eq_of_subset_of_card_le hz1_R_sub (by rw [Finset.card_pair hw1_ne_w2]; omega)
      have hz1_w1 : G.Adj z1 w1 := (SimpleGraph.mem_neighborFinset G z1 w1).mp (Finset.mem_inter.mp (hz1_R_eq ▸ Finset.mem_insert_self w1 {w2})).1
      have hz1_w2 : G.Adj z1 w2 := (SimpleGraph.mem_neighborFinset G z1 w2).mp (Finset.mem_inter.mp (hz1_R_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).1
      obtain ⟨uk, huk⟩ := Finset.card_pos.mp (by
        have hle2 : (G.neighborFinset z1 ∩ R).card ≤ 2 := by rw [hz1_R_eq, Finset.card_pair hw1_ne_w2]
        omega : 0 < (G.neighborFinset z1 ∩ N1).card)
      have hz1_uk : G.Adj z1 uk := (SimpleGraph.mem_neighborFinset G z1 uk).mp (Finset.mem_inter.mp huk).1
      have huk_N1 : uk ∈ N1 := (Finset.mem_inter.mp huk).2
      have hz1_u34 : G.Adj z1 u3 ∨ G.Adj z1 u4 := by
        rw [hN1_eq] at huk_N1; simp only [Finset.mem_insert, Finset.mem_singleton] at huk_N1
        rcases huk_N1 with h | h | h | h
        · rw [h] at hz1_uk; exact absurd (hcn u1 w2 u2 z1 h2ne.2.1.symm hu12 hu2w2.symm hz1_uk.symm hz1_w2.symm) hz1ne.2.2.1.symm
        · rw [h] at hz1_uk; exact absurd (hcn u2 w1 u1 z1 h1ne.2.2.1.symm hu12.symm hu1w1.symm hz1_uk.symm hz1_w1.symm) hz1ne.2.1.symm
        · rw [h] at hz1_uk; exact Or.inl hz1_uk
        · rw [h] at hz1_uk; exact Or.inr hz1_uk
      -- Symmetrically, deg(z2) >= 3 forces z2 ~ w3, z2 ~ w4, and z2 ~ u1 or u2
      have hz2_N1_le1 : (G.neighborFinset z2 ∩ N1).card ≤ 1 := by
        by_contra hlt; push Not at hlt
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hp hq
        exact hpq (hcn z2 v0 p q hz2ne.1 hp.1 hp.2 hq.1 hq.2)
      have hz2_R_sub : G.neighborFinset z2 ∩ R ⊆ {w3, w4} := by
        intro x hx
        have hzx := (SimpleGraph.mem_neighborFinset G z2 x).mp (Finset.mem_inter.mp hx).1
        have hxR := (Finset.mem_inter.mp hx).2
        by_cases hxW : x ∈ W
        · simp only [W, Finset.mem_insert, Finset.mem_singleton] at hxW ⊢
          rcases hxW with rfl | rfl | rfl | rfl
          · exact absurd hzx.symm hz2_no_12.1
          · exact absurd hzx.symm hz2_no_12.2
          · exact Or.inl rfl
          · exact Or.inr rfl
        · have hxZ : x ∈ Z := Finset.mem_sdiff.mpr ⟨hxR, hxW⟩
          rw [hZ_eq] at hxZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ
          rcases hxZ with rfl | rfl
          · exact absurd hzx.symm hno_z1_z2
          · exact absurd rfl hzx.ne
      have hz2_not_v0 : v0 ∉ G.neighborFinset z2 := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz2).1).2
          (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v0 z2).mpr ((SimpleGraph.mem_neighborFinset G z2 v0).mp h).symm))
      have hz2_deg_split : (G.neighborFinset z2 ∩ R).card + (G.neighborFinset z2 ∩ N1).card = (G.neighborFinset z2).card := by
        have h1 : G.neighborFinset z2 ∩ R = G.neighborFinset z2 \ insert v0 N1 := by
          ext x; simp [R, Finset.mem_inter, Finset.mem_sdiff]
        have h2 : G.neighborFinset z2 ∩ insert v0 N1 = G.neighborFinset z2 ∩ N1 := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.resolve_left (fun hxv => hz2_not_v0 (hxv ▸ hx))⟩, fun ⟨hx, h⟩ => ⟨hx, Or.inr h⟩⟩
        rw [h1, ← h2]; exact Finset.card_sdiff_add_card_inter _ _
      have hdz2 : 3 ≤ (G.neighborFinset z2).card := by
        rw [G.card_neighborFinset_eq_degree]; exact le_trans hmin (G.minDegree_le_degree z2)
      have hz2_R_eq : G.neighborFinset z2 ∩ R = {w3, w4} :=
        Finset.eq_of_subset_of_card_le hz2_R_sub (by rw [Finset.card_pair hw3_ne_w4]; omega)
      have hz2_w3 : G.Adj z2 w3 := (SimpleGraph.mem_neighborFinset G z2 w3).mp (Finset.mem_inter.mp (hz2_R_eq ▸ Finset.mem_insert_self w3 {w4})).1
      have hz2_w4 : G.Adj z2 w4 := (SimpleGraph.mem_neighborFinset G z2 w4).mp (Finset.mem_inter.mp (hz2_R_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w4))).1
      obtain ⟨ul, hul⟩ := Finset.card_pos.mp (by
        have hle2 : (G.neighborFinset z2 ∩ R).card ≤ 2 := by rw [hz2_R_eq, Finset.card_pair hw3_ne_w4]
        omega : 0 < (G.neighborFinset z2 ∩ N1).card)
      have hz2_ul : G.Adj z2 ul := (SimpleGraph.mem_neighborFinset G z2 ul).mp (Finset.mem_inter.mp hul).1
      have hul_N1 : ul ∈ N1 := (Finset.mem_inter.mp hul).2
      have hz2_u12 : G.Adj z2 u1 ∨ G.Adj z2 u2 := by
        rw [hN1_eq] at hul_N1; simp only [Finset.mem_insert, Finset.mem_singleton] at hul_N1
        rcases hul_N1 with h | h | h | h
        · rw [h] at hz2_ul; exact Or.inl hz2_ul
        · rw [h] at hz2_ul; exact Or.inr hz2_ul
        · rw [h] at hz2_ul; exact absurd (hcn u3 w4 u4 z2 h4ne.2.2.2.1.symm hu34 hu4w4.symm hz2_ul.symm hz2_w4.symm) hz2ne.2.2.2.2.symm
        · rw [h] at hz2_ul; exact absurd (hcn u4 w3 u3 z2 h3ne.2.2.2.2.symm hu34.symm hu3w3.symm hz2_ul.symm hz2_w3.symm) hz2ne.2.2.2.1.symm
      -- Final 8-cycle: (v0, u_{i'}, w_{i'}, z1, u_j, w_j, z2, u_i, v0)!
      rcases hz2_u12 with hz2u1 | hz2u2 <;> rcases hz1_u34 with hz1u3 | hz1u4
      · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
          hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
          hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
          h2ne, h3ne, hz1ne, hz2ne,
          h2ne.1.symm, h2ne.2.1.symm, h2ne.2.2.1.symm, h2ne.2.2.2.1.symm, h2ne.2.2.2.2.symm,
          h3ne.1.symm, h3ne.2.1.symm, h3ne.2.2.1.symm, h3ne.2.2.2.1.symm, h3ne.2.2.2.2.symm,
          hz1ne.1.symm, hz1ne.2.1.symm, hz1ne.2.2.1.symm, hz1ne.2.2.2.1.symm, hz1ne.2.2.2.2.symm,
          hz2ne.1.symm, hz2ne.2.1.symm, hz2ne.2.2.1.symm, hz2ne.2.2.2.1.symm, hz2ne.2.2.2.2.symm,
          hz1_ne_z2, hz1_ne_z2.symm, hz1_ne_w2, hz1_ne_w2.symm, hz1_ne_w3, hz1_ne_w3.symm,
          hz2_ne_w2, hz2_ne_w2.symm, hz2_ne_w3, hz2_ne_w3.symm, hw2_ne_w3, hw2_ne_w3.symm])
          hv2 hu2w2 hz1_w2.symm hz1u3 hu3w3 hz2_w3.symm hz2u1 hv1.symm)
      · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
          hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
          hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
          h2ne, h4ne, hz1ne, hz2ne,
          h2ne.1.symm, h2ne.2.1.symm, h2ne.2.2.1.symm, h2ne.2.2.2.1.symm, h2ne.2.2.2.2.symm,
          h4ne.1.symm, h4ne.2.1.symm, h4ne.2.2.1.symm, h4ne.2.2.2.1.symm, h4ne.2.2.2.2.symm,
          hz1ne.1.symm, hz1ne.2.1.symm, hz1ne.2.2.1.symm, hz1ne.2.2.2.1.symm, hz1ne.2.2.2.2.symm,
          hz2ne.1.symm, hz2ne.2.1.symm, hz2ne.2.2.1.symm, hz2ne.2.2.2.1.symm, hz2ne.2.2.2.2.symm,
          hz1_ne_z2, hz1_ne_z2.symm, hz1_ne_w2, hz1_ne_w2.symm, hz1_ne_w4, hz1_ne_w4.symm,
          hz2_ne_w2, hz2_ne_w2.symm, hz2_ne_w4, hz2_ne_w4.symm, hw2_ne_w4, hw2_ne_w4.symm])
          hv2 hu2w2 hz1_w2.symm hz1u4 hu4w4 hz2_w4.symm hz2u1 hv1.symm)
      · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
          hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
          hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
          h1ne, h3ne, hz1ne, hz2ne,
          h1ne.1.symm, h1ne.2.1.symm, h1ne.2.2.1.symm, h1ne.2.2.2.1.symm, h1ne.2.2.2.2.symm,
          h3ne.1.symm, h3ne.2.1.symm, h3ne.2.2.1.symm, h3ne.2.2.2.1.symm, h3ne.2.2.2.2.symm,
          hz1ne.1.symm, hz1ne.2.1.symm, hz1ne.2.2.1.symm, hz1ne.2.2.2.1.symm, hz1ne.2.2.2.2.symm,
          hz2ne.1.symm, hz2ne.2.1.symm, hz2ne.2.2.1.symm, hz2ne.2.2.2.1.symm, hz2ne.2.2.2.2.symm,
          hz1_ne_z2, hz1_ne_z2.symm, hz1_ne_w1, hz1_ne_w1.symm, hz1_ne_w3, hz1_ne_w3.symm,
          hz2_ne_w1, hz2_ne_w1.symm, hz2_ne_w3, hz2_ne_w3.symm, hw1_ne_w3, hw1_ne_w3.symm])
          hv1 hu1w1 hz1_w1.symm hz1u3 hu3w3 hz2_w3.symm hz2u2 hv2.symm)
      · exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne, hv4.ne,
          hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu4_ne_u1, hu4_ne_u2, hu34_ne,
          hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm, hu34_ne.symm,
          h1ne, h4ne, hz1ne, hz2ne,
          h1ne.1.symm, h1ne.2.1.symm, h1ne.2.2.1.symm, h1ne.2.2.2.1.symm, h1ne.2.2.2.2.symm,
          h4ne.1.symm, h4ne.2.1.symm, h4ne.2.2.1.symm, h4ne.2.2.2.1.symm, h4ne.2.2.2.2.symm,
          hz1ne.1.symm, hz1ne.2.1.symm, hz1ne.2.2.1.symm, hz1ne.2.2.2.1.symm, hz1ne.2.2.2.2.symm,
          hz2ne.1.symm, hz2ne.2.1.symm, hz2ne.2.2.1.symm, hz2ne.2.2.2.1.symm, hz2ne.2.2.2.2.symm,
          hz1_ne_z2, hz1_ne_z2.symm, hz1_ne_w1, hz1_ne_w1.symm, hz1_ne_w4, hz1_ne_w4.symm,
          hz2_ne_w1, hz2_ne_w1.symm, hz2_ne_w4, hz2_ne_w4.symm, hw1_ne_w4, hw1_ne_w4.symm])
          hv1 hu1w1 hz1_w1.symm hz1u4 hu4w4 hz2_w4.symm hz2u2 hv2.symm)
    · -- === SUBCASE t = 1 (u1 ~ u2, u3 ≁ u4) ===
      have hu3_un : ¬ (G.neighborFinset u3 ∩ N1).Nonempty := by
        rintro ⟨x, hx⟩
        have h3x := (SimpleGraph.mem_neighborFinset G u3 x).mp (Finset.mem_inter.mp hx).1
        have hxN := (Finset.mem_inter.mp hx).2
        rw [hN1_eq] at hxN; simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
        rcases hxN with rfl | rfl | rfl | rfl
        · exact hno_u1_u3 h3x.symm
        · exact hno_u2_u3 h3x.symm
        · exact h3x.ne rfl
        · exact hu34 h3x
      have hu4_un : ¬ (G.neighborFinset u4 ∩ N1).Nonempty := by
        rintro ⟨x, hx⟩
        have h4x := (SimpleGraph.mem_neighborFinset G u4 x).mp (Finset.mem_inter.mp hx).1
        have hxN := (Finset.mem_inter.mp hx).2
        rw [hN1_eq] at hxN; simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
        rcases hxN with rfl | rfl | rfl | rfl
        · exact hno_u1_u4 h4x.symm
        · exact hno_u2_u4 h4x.symm
        · exact hu34 h4x.symm
        · exact h4x.ne rfl
      have hB3_ge2 : 2 ≤ (B u3).card := by have := hB_card_ge u3 hu3; rw [if_neg hu3_un] at this; exact this
      have hB4_ge2 : 2 ≤ (B u4).card := by have := hB_card_ge u4 hu4; rw [if_neg hu4_un] at this; exact this
      have hsum4 : (B u1).card + (B u2).card + (B u3).card + (B u4).card ≤ R.card := by
        have h := hsum_B_le_R
        rw [hN1_eq] at h
        rw [Finset.sum_insert (by simp [hu1_ne_u2, hu3_ne_u1.symm, hu4_ne_u1.symm]),
            Finset.sum_insert (by simp [hu3_ne_u2.symm, hu4_ne_u2.symm]),
            Finset.sum_insert (by simp [hu34_ne]), Finset.sum_singleton] at h
        omega
      have hB1_eq1 : (B u1).card = 1 := by omega
      have hB2_eq1 : (B u2).card = 1 := by omega
      have hB3_eq2 : (B u3).card = 2 := by omega
      have hB4_eq2 : (B u4).card = 2 := by omega
      have hR_eq6 : R.card = 6 := by omega
      obtain ⟨a1, a2, ha12_ne, hB3_eq⟩ := Finset.card_eq_two.mp hB3_eq2
      obtain ⟨b1, b2, hb12_ne, hB4_eq⟩ := Finset.card_eq_two.mp hB4_eq2
      have hB1_eq : B u1 = {w1} := (Finset.card_eq_one.mp hB1_eq1).elim (fun x hx => by
        have : w1 = x := Finset.mem_singleton.mp (hx ▸ hw1); exact this ▸ hx)
      have hB2_eq : B u2 = {w2} := (Finset.card_eq_one.mp hB2_eq1).elim (fun x hx => by
        have : w2 = x := Finset.mem_singleton.mp (hx ▸ hw2); exact this ▸ hx)
      have hR_eq : R = B u1 ∪ B u2 ∪ B u3 ∪ B u4 := by
        have hU_sub : N1.biUnion B ⊆ R := fun x hx => by
          obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hxu).2
        have hU_card : (N1.biUnion B).card = R.card := by
          rw [Finset.card_biUnion hB_disj, hN1_eq,
              Finset.sum_insert (by simp [hu1_ne_u2, hu3_ne_u1.symm, hu4_ne_u1.symm]),
              Finset.sum_insert (by simp [hu3_ne_u2.symm, hu4_ne_u2.symm]),
              Finset.sum_insert (by simp [hu34_ne]), Finset.sum_singleton]
          omega
        have hU_eq : N1.biUnion B = R := Finset.eq_of_subset_of_card_le hU_sub (by omega)
        rw [← hU_eq, hN1_eq]
        ext x; simp [Finset.mem_biUnion, or_assoc]
      have ha1_B3 : a1 ∈ B u3 := hB3_eq ▸ Finset.mem_insert_self a1 {a2}
      have ha2_B3 : a2 ∈ B u3 := hB3_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2)
      have hb1_B4 : b1 ∈ B u4 := hB4_eq ▸ Finset.mem_insert_self b1 {b2}
      have hb2_B4 : b2 ∈ B u4 := hB4_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2)
      have hu3a1 : G.Adj u3 a1 := (SimpleGraph.mem_neighborFinset G u3 a1).mp (Finset.mem_inter.mp ha1_B3).1
      have hu3a2 : G.Adj u3 a2 := (SimpleGraph.mem_neighborFinset G u3 a2).mp (Finset.mem_inter.mp ha2_B3).1
      have hu4b1 : G.Adj u4 b1 := (SimpleGraph.mem_neighborFinset G u4 b1).mp (Finset.mem_inter.mp hb1_B4).1
      have hu4b2 : G.Adj u4 b2 := (SimpleGraph.mem_neighborFinset G u4 b2).mp (Finset.mem_inter.mp hb2_B4).1
      -- Each of w1, w2 has <= 1 neighbor in B u3 and <= 1 in B u4, and neither touches {w1, w2}, so BOTH have >= 1 in B u3 and >= 1 in B u4!
      have hw_in_B3_B4 : ∀ {w : V}, w ∈ ({w1, w2} : Finset V) →
          (∃ a ∈ B u3, G.Adj w a) ∧ (∃ b ∈ B u4, G.Adj w b) := by
        intro w hw
        have hdegw : 2 ≤ (G.neighborFinset w ∩ R).card := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hB_degR hu1 hw1
          · exact hB_degR hu2 hw2
        have hsub : G.neighborFinset w ∩ R ⊆ (G.neighborFinset w ∩ B u3) ∪ (G.neighborFinset w ∩ B u4) := by
          intro x hx
          have hwx := (SimpleGraph.mem_neighborFinset G w x).mp (Finset.mem_inter.mp hx).1
          have hxR := (Finset.mem_inter.mp hx).2
          rw [hR_eq, hB1_eq, hB2_eq] at hxR
          simp only [Finset.mem_union, Finset.mem_singleton] at hxR
          rcases hxR with ((rfl | rfl) | hx3) | hx4
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact absurd rfl hwx.ne
            · exact absurd hwx.symm hno_w1_w2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact absurd hwx hno_w1_w2
            · exact absurd rfl hwx.ne
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx3⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx4⟩)
        have hw_ne_u3 : w ≠ u3 := fun h => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).2 (h ▸ Finset.mem_insert_of_mem hu3)
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).2).2 (h ▸ Finset.mem_insert_of_mem hu3)
        have hw_ne_u4 : w ≠ u4 := fun h => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).2 (h ▸ Finset.mem_insert_of_mem hu4)
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).2).2 (h ▸ Finset.mem_insert_of_mem hu4)
        have hle3 : (G.neighborFinset w ∩ B u3).card ≤ 1 := by
          by_contra hlt; push Not at hlt
          obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
          exact hpq (hcn w u3 p q hw_ne_u3
            ((SimpleGraph.mem_neighborFinset G w p).mp (Finset.mem_inter.mp hp).1)
            ((SimpleGraph.mem_neighborFinset G u3 p).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hp).2).1)
            ((SimpleGraph.mem_neighborFinset G w q).mp (Finset.mem_inter.mp hq).1)
            ((SimpleGraph.mem_neighborFinset G u3 q).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hq).2).1))
        have hle4 : (G.neighborFinset w ∩ B u4).card ≤ 1 := by
          by_contra hlt; push Not at hlt
          obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
          exact hpq (hcn w u4 p q hw_ne_u4
            ((SimpleGraph.mem_neighborFinset G w p).mp (Finset.mem_inter.mp hp).1)
            ((SimpleGraph.mem_neighborFinset G u4 p).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hp).2).1)
            ((SimpleGraph.mem_neighborFinset G w q).mp (Finset.mem_inter.mp hq).1)
            ((SimpleGraph.mem_neighborFinset G u4 q).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hq).2).1))
        have hleU := Finset.card_le_card hsub
        have hunion := Finset.card_union_le (G.neighborFinset w ∩ B u3) (G.neighborFinset w ∩ B u4)
        have hpos3 : 0 < (G.neighborFinset w ∩ B u3).card := by omega
        have hpos4 : 0 < (G.neighborFinset w ∩ B u4).card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos3
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos4
        exact ⟨⟨a, (Finset.mem_inter.mp ha).2, (SimpleGraph.mem_neighborFinset G w a).mp (Finset.mem_inter.mp ha).1⟩,
               ⟨b, (Finset.mem_inter.mp hb).2, (SimpleGraph.mem_neighborFinset G w b).mp (Finset.mem_inter.mp hb).1⟩⟩
      obtain ⟨⟨x1, hx1, hw1x1⟩, ⟨y1, hy1, hw1y1⟩⟩ := @hw_in_B3_B4 w1 (by simp)
      obtain ⟨⟨x2, hx2, hw2x2⟩, ⟨y2, hy2, hw2y2⟩⟩ := @hw_in_B3_B4 w2 (by simp)
      have hR_ne : ∀ x ∈ R, x ≠ v0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 ∧ x ≠ u4 := by
        intro x hx; have hnot := (Finset.mem_sdiff.mp hx).2
        exact ⟨fun h => hnot (h ▸ Finset.mem_insert_self v0 N1),
               fun h => hnot (h ▸ Finset.mem_insert_of_mem hu1),
               fun h => hnot (h ▸ Finset.mem_insert_of_mem hu2),
               fun h => hnot (h ▸ Finset.mem_insert_of_mem hu3),
               fun h => hnot (h ▸ Finset.mem_insert_of_mem hu4)⟩
      -- If x1 != x2, (v0, u1, w1, x1, u3, x2, w2, u2, v0) is an 8-cycle!
      have hx12 : x1 = x2 := by
        by_contra hne
        have h1ne := hR_ne w1 (Finset.mem_inter.mp hw1).2
        have h2ne := hR_ne w2 (Finset.mem_inter.mp hw2).2
        have hx1ne := hR_ne x1 (Finset.mem_inter.mp hx1).2
        have hx2ne := hR_ne x2 (Finset.mem_inter.mp hx2).2
        have hw1x1_ne : w1 ≠ x1 := fun h => Finset.disjoint_left.mp (hB_disj hu1 hu3 hu3_ne_u1.symm) hw1 (h ▸ hx1)
        have hw1x2_ne : w1 ≠ x2 := fun h => Finset.disjoint_left.mp (hB_disj hu1 hu3 hu3_ne_u1.symm) hw1 (h ▸ hx2)
        have hw2x1_ne : w2 ≠ x1 := fun h => Finset.disjoint_left.mp (hB_disj hu2 hu3 hu3_ne_u2.symm) hw2 (h ▸ hx1)
        have hw2x2_ne : w2 ≠ x2 := fun h => Finset.disjoint_left.mp (hB_disj hu2 hu3 hu3_ne_u2.symm) hw2 (h ▸ hx2)
        have hu3x1 := (SimpleGraph.mem_neighborFinset G u3 x1).mp (Finset.mem_inter.mp hx1).1
        have hu3x2 := (SimpleGraph.mem_neighborFinset G u3 x2).mp (Finset.mem_inter.mp hx2).1
        exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv3.ne,
          hu1_ne_u2, hu3_ne_u1, hu3_ne_u2, hu1_ne_u2.symm, hu3_ne_u1.symm, hu3_ne_u2.symm,
          h1ne, h2ne, hx1ne, hx2ne,
          h1ne.1.symm, h1ne.2.1.symm, h1ne.2.2.1.symm, h1ne.2.2.2.1.symm,
          h2ne.1.symm, h2ne.2.1.symm, h2ne.2.2.1.symm, h2ne.2.2.2.1.symm,
          hx1ne.1.symm, hx1ne.2.1.symm, hx1ne.2.2.1.symm, hx1ne.2.2.2.1.symm,
          hx2ne.1.symm, hx2ne.2.1.symm, hx2ne.2.2.1.symm, hx2ne.2.2.2.1.symm,
          hw1_ne_w2, hw1_ne_w2.symm, hne, Ne.symm hne,
          hw1x1_ne, hw1x1_ne.symm, hw1x2_ne, hw1x2_ne.symm, hw2x1_ne, hw2x1_ne.symm, hw2x2_ne, hw2x2_ne.symm])
          hv1 hu1w1 hw1x1 hu3x1.symm hu3x2 hw2x2.symm hu2w2.symm hv2.symm)
      -- If y1 != y2, (v0, u1, w1, y1, u4, y2, w2, u2, v0) is an 8-cycle!
      have hy12 : y1 = y2 := by
        by_contra hne
        have h1ne := hR_ne w1 (Finset.mem_inter.mp hw1).2
        have h2ne := hR_ne w2 (Finset.mem_inter.mp hw2).2
        have hy1ne := hR_ne y1 (Finset.mem_inter.mp hy1).2
        have hy2ne := hR_ne y2 (Finset.mem_inter.mp hy2).2
        have hw1y1_ne : w1 ≠ y1 := fun h => Finset.disjoint_left.mp (hB_disj hu1 hu4 hu4_ne_u1.symm) hw1 (h ▸ hy1)
        have hw1y2_ne : w1 ≠ y2 := fun h => Finset.disjoint_left.mp (hB_disj hu1 hu4 hu4_ne_u1.symm) hw1 (h ▸ hy2)
        have hw2y1_ne : w2 ≠ y1 := fun h => Finset.disjoint_left.mp (hB_disj hu2 hu4 hu4_ne_u2.symm) hw2 (h ▸ hy1)
        have hw2y2_ne : w2 ≠ y2 := fun h => Finset.disjoint_left.mp (hB_disj hu2 hu4 hu4_ne_u2.symm) hw2 (h ▸ hy2)
        have hu4y1 := (SimpleGraph.mem_neighborFinset G u4 y1).mp (Finset.mem_inter.mp hy1).1
        have hu4y2 := (SimpleGraph.mem_neighborFinset G u4 y2).mp (Finset.mem_inter.mp hy2).1
        exact hc8 (c8_of_eight G (by simp [List.nodup_cons, hv1.ne, hv2.ne, hv4.ne,
          hu1_ne_u2, hu4_ne_u1, hu4_ne_u2, hu1_ne_u2.symm, hu4_ne_u1.symm, hu4_ne_u2.symm,
          h1ne, h2ne, hy1ne, hy2ne,
          h1ne.1.symm, h1ne.2.1.symm, h1ne.2.2.1.symm, h1ne.2.2.2.2.symm,
          h2ne.1.symm, h2ne.2.1.symm, h2ne.2.2.1.symm, h2ne.2.2.2.2.symm,
          hy1ne.1.symm, hy1ne.2.1.symm, hy1ne.2.2.1.symm, hy1ne.2.2.2.2.symm,
          hy2ne.1.symm, hy2ne.2.1.symm, hy2ne.2.2.1.symm, hy2ne.2.2.2.2.symm,
          hw1_ne_w2, hw1_ne_w2.symm, hne, Ne.symm hne,
          hw1y1_ne, hw1y1_ne.symm, hw1y2_ne, hw1y2_ne.symm, hw2y1_ne, hw2y1_ne.symm, hw2y2_ne, hw2y2_ne.symm])
          hv1 hu1w1 hw1y1 hu4y1.symm hu4y2 hw2y2.symm hu2w2.symm hv2.symm)
      subst hx12; subst hy12
      have hx1_ne_y1 : x1 ≠ y1 := fun h => Finset.disjoint_left.mp (hB_disj hu3 hu4 hu34_ne) hx1 (h ▸ hy1)
      exact hx1_ne_y1 (hcn w1 w2 x1 y1 hw1_ne_w2 hw1x1 hw2x2 hw1y1 hw2y2)
  · -- === SUBCASE t = 0 (no edges inside N1 => |R| >= 8 > 6) ===
    push Not at hhasEdge
    have hsum8 : 8 ≤ ∑ u ∈ N1, (B u).card := by
      have h1 : ∑ u ∈ N1, (B u).card ≥ ∑ _u ∈ N1, 2 :=
        Finset.sum_le_sum (fun u hu => by
          have hun : ¬ (G.neighborFinset u ∩ N1).Nonempty := by
            rintro ⟨x, hx⟩
            exact hhasEdge u hu x (Finset.mem_inter.mp hx).2 ((SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_inter.mp hx).1)
          have := hB_card_ge u hu; rw [if_neg hun] at this; exact this)
      rw [Finset.sum_const, smul_eq_mul, hN1_4] at h1; omega
    omega

end Erdos64NonCubicLe11

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ _h9 hle hmin hhi hbound _hcut _hcov hcn hc8 _hext _htri _hnotri
  exact False.elim (Erdos64NonCubicLe11.noncubic_le_11_false V G hle hmin hhi hbound hcn hc8)
