import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1_H2_R1

/-
Direct proof of `Erdos64.erdos_64.R3.H1.R1.H1.R3.H2.R1.H2.R1.H1`:
Every C4-free graph satisfying the hypotheses has `|S| ≥ 7` and `|V \ S| ≥ 9`,
hence `|V| ≥ 16`, contradicting `|V| ≤ 15`.
-/

open SimpleGraph Finset

private lemma c4_of_adj {V : Type} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  refine ⟨2, a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), le_rfl, ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp, ?_⟩
  · simp [SimpleGraph.Walk.edges, hab.ne, hbc.ne, hcd.ne, hda.ne, hac, hbd, hab.ne.symm, hda.ne.symm, hac.symm]
  · simp [SimpleGraph.Walk.support, hbc.ne, hcd.ne, hda.ne, hbd, hab.ne.symm, hac.symm]

private lemma common_le1 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hno4 : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (x z : V) (hzx : z ≠ x) : (G.neighborFinset z ∩ G.neighborFinset x).card ≤ 1 := by
  by_contra hgt
  rcases Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset z ∩ G.neighborFinset x).card) with
    ⟨v1, hv1, v2, hv2, hv12⟩
  exact hno4 x v1 z v2 hzx.symm hv12
    ((mem_neighborFinset G x v1).mp (mem_inter.mp hv1).2)
    ((mem_neighborFinset G z v1).mp (mem_inter.mp hv1).1).symm
    ((mem_neighborFinset G z v2).mp (mem_inter.mp hv2).1)
    ((mem_neighborFinset G x v2).mp (mem_inter.mp hv2).2).symm

private lemma sum_internal_deg_even {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (A : Finset V) :
    Even (∑ u ∈ A, (G.neighborFinset u ∩ A).card) := by
  let H : SimpleGraph A := G.induce (A : Set V)
  have hsum : ∑ u ∈ A, (G.neighborFinset u ∩ A).card = ∑ v : A, H.degree v := by
    rw [← Finset.sum_attach A]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, (mem_inter.mp hw).2⟩) ?_ ?_ ?_
    · intro w hw; simp [H, SimpleGraph.mem_neighborFinset, (mem_neighborFinset G v.1 w).mp (mem_inter.mp hw).1]
    · intro w1 _ w2 _ h; exact congrArg Subtype.val h
    · intro b hb
      refine ⟨b.1, mem_inter.mpr ⟨(mem_neighborFinset G v.1 b.1).mpr ?_, b.2⟩, rfl⟩
      simpa [H, SimpleGraph.mem_neighborFinset] using hb
  rw [hsum]
  exact ⟨(H.edgeFinset).card, by rw [SimpleGraph.sum_degrees_eq_twice_card_edges, two_mul]⟩

/-- Core C4-free neighborhood expansion:
If `A ⊆ N(u)` has `3 ≤ A.card`, and every `v ∈ A` has `3 ≤ deg v` and
`N(v) ⊆ insert u (A ∪ W ∪ {z})` with `u ∉ A`, `u ∉ W`, `z ≠ u`, `z ∉ A`, `z ∉ W`, `Disjoint A W`,
then `6 ≤ A.card + W.card`. -/
private lemma c4_free_expand_ge6 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hno4 : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    (u z : V) (A W : Finset V)
    (hA_sub : A ⊆ G.neighborFinset u)
    (hA3 : 3 ≤ A.card)
    (huA : u ∉ A) (huW : u ∉ W) (hzu : z ≠ u) (hzA : z ∉ A) (hzW : z ∉ W)
    (_hAW : Disjoint A W)
    (hN_sub : ∀ v ∈ A, G.neighborFinset v ⊆ insert u (A ∪ W ∪ {z})) :
    6 ≤ A.card + W.card := by
  have hcm := common_le1 hno4
  have hdeg_split : ∀ v ∈ A,
      G.degree v ≤ 1 + (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ W).card +
        (G.neighborFinset v ∩ {z}).card := by
    intro v hv
    have huv : u ∈ G.neighborFinset v :=
      (mem_neighborFinset G v u).mpr ((mem_neighborFinset G u v).mp (hA_sub hv)).symm
    have hsub : G.neighborFinset v ⊆
        insert u ((G.neighborFinset v ∩ A) ∪ (G.neighborFinset v ∩ W) ∪ (G.neighborFinset v ∩ {z})) := by
      intro w hw
      have hmem := hN_sub v hv hw
      simp only [mem_insert, mem_union, mem_singleton, mem_inter] at hmem ⊢
      rcases hmem with rfl | ((hwA | hwW) | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl ⟨hw, hwA⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨hw, hwW⟩))
      · exact Or.inr (Or.inr ⟨hw, rfl⟩)
    have h1 := card_le_card hsub
    have h2 := card_insert_le u ((G.neighborFinset v ∩ A) ∪ (G.neighborFinset v ∩ W) ∪ (G.neighborFinset v ∩ {z}))
    have h3 := card_union_le ((G.neighborFinset v ∩ A) ∪ (G.neighborFinset v ∩ W)) (G.neighborFinset v ∩ {z})
    have h4 := card_union_le (G.neighborFinset v ∩ A) (G.neighborFinset v ∩ W)
    have hd : G.degree v = (G.neighborFinset v).card := rfl
    omega
  have hint_le : ∑ v ∈ A, (G.neighborFinset v ∩ A).card ≤ 2 * (A.card / 2) := by
    have h1 : ∑ v ∈ A, (G.neighborFinset v ∩ A).card ≤ A.card := by
      calc ∑ v ∈ A, (G.neighborFinset v ∩ A).card
          ≤ ∑ _v ∈ A, 1 := Finset.sum_le_sum fun v hv => by
            calc (G.neighborFinset v ∩ A).card
                ≤ (G.neighborFinset v ∩ G.neighborFinset u).card := card_le_card (inter_subset_inter_left hA_sub)
              _ ≤ 1 := hcm u v (fun h => huA (h ▸ hv))
        _ = A.card := by simp
    rcases sum_internal_deg_even (G := G) A with ⟨m, hm⟩
    omega
  have hcrossW : ∑ v ∈ A, (G.neighborFinset v ∩ W).card ≤ W.card := by
    have hcomm : ∑ v ∈ A, (G.neighborFinset v ∩ W).card = ∑ w ∈ W, (G.neighborFinset w ∩ A).card := by
      have hL : ∀ v ∈ A, (G.neighborFinset v ∩ W).card = ∑ w ∈ W, if G.Adj v w then 1 else 0 := fun v _ => by
        rw [← Finset.card_filter]; congr 1; ext w; simp [mem_neighborFinset, and_comm]
      have hR : ∀ w ∈ W, (G.neighborFinset w ∩ A).card = ∑ v ∈ A, if G.Adj v w then 1 else 0 := fun w _ => by
        rw [← Finset.card_filter]; congr 1; ext v; simp [mem_neighborFinset, G.adj_comm, and_comm]
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    rw [hcomm]
    calc ∑ w ∈ W, (G.neighborFinset w ∩ A).card
        ≤ ∑ _w ∈ W, 1 := Finset.sum_le_sum fun w hw => by
          calc (G.neighborFinset w ∩ A).card
              ≤ (G.neighborFinset w ∩ G.neighborFinset u).card := card_le_card (inter_subset_inter_left hA_sub)
            _ ≤ 1 := hcm u w (fun h => huW (h ▸ hw))
      _ = W.card := by simp
  have hcrossZ : ∑ v ∈ A, (G.neighborFinset v ∩ {z}).card ≤ 1 := by
    have heq : ∑ v ∈ A, (G.neighborFinset v ∩ {z}).card = (G.neighborFinset z ∩ A).card := by
      have hL : ∀ v ∈ A, (G.neighborFinset v ∩ {z}).card = if G.Adj z v then 1 else 0 := fun v _ => by
        by_cases h : G.Adj z v
        · have : G.neighborFinset v ∩ {z} = {z} := by
            ext w; simp [mem_neighborFinset]; intro rfl; exact h.symm
          rw [this, card_singleton, if_pos h]
        · have : G.neighborFinset v ∩ {z} = ∅ := by
            ext w; simp [mem_neighborFinset]; intro hw rfl; exact h hw.symm
          rw [this, card_empty, if_neg h]
      rw [Finset.sum_congr rfl hL, ← Finset.card_filter]
      congr 1; ext v; simp [mem_neighborFinset, and_comm]
    rw [heq]
    calc (G.neighborFinset z ∩ A).card
        ≤ (G.neighborFinset z ∩ G.neighborFinset u).card := card_le_card (inter_subset_inter_left hA_sub)
      _ ≤ 1 := hcm u z hzu
  have hsum_ge : 3 * A.card ≤ ∑ v ∈ A, G.degree v := by
    calc 3 * A.card = ∑ _v ∈ A, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ A, G.degree v := Finset.sum_le_sum fun v _ => hdeg3 v
  have hsum_le : ∑ v ∈ A, G.degree v ≤
      A.card + (∑ v ∈ A, (G.neighborFinset v ∩ A).card) +
      (∑ v ∈ A, (G.neighborFinset v ∩ W).card) +
      (∑ v ∈ A, (G.neighborFinset v ∩ {z}).card) := by
    calc ∑ v ∈ A, G.degree v
        ≤ ∑ v ∈ A, (1 + (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ W).card +
            (G.neighborFinset v ∩ {z}).card) := Finset.sum_le_sum hdeg_split
      _ = A.card + (∑ v ∈ A, (G.neighborFinset v ∩ A).card) +
          (∑ v ∈ A, (G.neighborFinset v ∩ W).card) +
          (∑ v ∈ A, (G.neighborFinset v ∩ {z}).card) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- Inside the separated side `Sf`, we always have `7 ≤ Sf.card`. -/
private lemma side_card_ge7 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hno4 : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    (x z u1 : V) (Sf : Finset V)
    (hxS : x ∉ Sf) (hzS : z ∉ Sf) (hu1S : u1 ∈ Sf)
    (hu1_deg : 4 ≤ G.degree u1)
    (hxu1 : G.Adj x u1)
    (hx_uniq : G.neighborFinset x ∩ Sf = {u1})
    (hzS2 : (G.neighborFinset z ∩ Sf).card = 2)
    (hsep : ∀ a ∈ Sf, ∀ b : V, G.Adj a b → b ∈ Sf ∨ b = x ∨ b = z) :
    7 ≤ Sf.card := by
  have hcm := common_le1 hno4
  let A1 : Finset V := G.neighborFinset u1 ∩ Sf
  let Y : Finset V := (Sf.erase u1) \ A1
  have hu1A1 : u1 ∉ A1 := by simp [A1]
  have hu1Y : u1 ∉ Y := by simp [Y]
  have hzu1 : z ≠ u1 := fun h => hzS (h ▸ hu1S)
  have hzA1 : z ∉ A1 := fun h => hzS (mem_inter.mp h).2
  have hzY : z ∉ Y := fun h => hzS (mem_of_mem_erase (mem_sdiff.mp h).1)
  have hA1Y_disj : Disjoint A1 Y := Finset.disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp h2).2 h1
  have hSf_eq : Sf = insert u1 (A1 ∪ Y) := by
    ext w; simp only [mem_insert, mem_union, Y, mem_sdiff, mem_erase]
    constructor
    · intro hw
      by_cases hwu : w = u1
      · exact Or.inl hwu
      · by_cases hwA : w ∈ A1
        · exact Or.inr (Or.inl hwA)
        · exact Or.inr (Or.inr ⟨⟨hwu, hw⟩, hwA⟩)
    · rintro (rfl | hwA | ⟨⟨_, hw⟩, _⟩)
      · exact hu1S
      · exact (mem_inter.mp hwA).2
      · exact hw
  have hSf_card : Sf.card = 1 + A1.card + Y.card := by
    have hnot : u1 ∉ A1 ∪ Y := by simp [hu1A1, hu1Y]
    rw [hSf_eq, card_insert_of_notMem hnot, card_union_of_disjoint hA1Y_disj]; omega
  have hnot_adj_x : ∀ w ∈ Sf, w ≠ u1 → ¬ G.Adj x w := fun w hw hwu hxw => by
    have : w ∈ G.neighborFinset x ∩ Sf := mem_inter.mpr ⟨(mem_neighborFinset G x w).mpr hxw, hw⟩
    rw [hx_uniq, mem_singleton] at this; exact hwu this
  have hN_A1 : ∀ v ∈ A1, G.neighborFinset v ⊆ insert u1 (A1 ∪ Y ∪ {z}) := by
    intro v hv w hw
    have hvS : v ∈ Sf := (mem_inter.mp hv).2
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw
    rcases hsep v hvS w hvw with hwS | rfl | rfl
    · rw [hSf_eq] at hwS
      simp only [mem_insert, mem_union] at hwS ⊢
      rcases hwS with rfl | hA | hY
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl hA))
      · exact Or.inr (Or.inl (Or.inr hY))
    · exact absurd hvw.symm (hnot_adj_x v hvS (fun h => hu1A1 (h ▸ hv)))
    · simp
  by_cases hA1_3 : 3 ≤ A1.card
  · have h6 := c4_free_expand_ge6 hno4 hdeg3 u1 z A1 Y inter_subset_left hA1_3
      hu1A1 hu1Y hzu1 hzA1 hzY hA1Y_disj hN_A1
    omega
  · -- A1.card ≤ 2; since deg(u1) ≥ 4 and N(u1) ⊆ insert x (insert z A1), we must have A1.card = 2 and G.Adj u1 z.
    have hu1_sub : G.neighborFinset u1 ⊆ insert x (insert z A1) := by
      intro w hw
      rcases hsep u1 hu1S w ((mem_neighborFinset G u1 w).mp hw) with hwS | hw' | hw'
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hw, hwS⟩))
      · subst w; exact mem_insert_self x _
      · subst w; exact mem_insert_of_mem (mem_insert_self z _)
    have hA1_ge2 : 2 ≤ A1.card := by
      have h1 := card_le_card hu1_sub
      have h2 := card_insert_le x (insert z A1)
      have h3 := card_insert_le z A1
      have hd : G.degree u1 = (G.neighborFinset u1).card := rfl
      omega
    have hA1_eq2 : A1.card = 2 := by omega
    have hu1z : G.Adj u1 z := by
      by_contra hnz
      have hu1_sub2 : G.neighborFinset u1 ⊆ insert x A1 := by
        intro w hw
        rcases hsep u1 hu1S w ((mem_neighborFinset G u1 w).mp hw) with hwS | hw' | hw'
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hw, hwS⟩)
        · subst w; exact mem_insert_self x _
        · subst w; exact absurd ((mem_neighborFinset G u1 z).mp hw) hnz
      have h1 := card_le_card hu1_sub2
      have h2 := card_insert_le x A1
      have hd : G.degree u1 = (G.neighborFinset u1).card := rfl
      omega
    -- Since u1 ∈ N(z) ∩ Sf and |N(z) ∩ Sf| = 2, at most 1 vertex of Y is adjacent to z.
    have hzY_le1 : (G.neighborFinset z ∩ Y).card ≤ 1 := by
      have hu1_in : u1 ∈ G.neighborFinset z ∩ Sf :=
        mem_inter.mpr ⟨(mem_neighborFinset G z u1).mpr hu1z.symm, hu1S⟩
      have hsub : G.neighborFinset z ∩ Y ⊆ (G.neighborFinset z ∩ Sf).erase u1 := by
        intro w hw
        exact mem_erase.mpr ⟨fun h => hu1Y (h ▸ (mem_inter.mp hw).2),
          mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_of_mem_erase (mem_sdiff.mp (mem_inter.mp hw).2).1⟩⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hu1_in, hzS2] at h1; exact h1
    -- For every y ∈ Y, N(y) ⊆ A1 ∪ Y ∪ {z} and |N(y) ∩ A1| ≤ 1.
    have hN_Y : ∀ y ∈ Y, G.neighborFinset y ⊆ A1 ∪ (Y.erase y) ∪ {z} := by
      intro y hy w hw
      have hyS : y ∈ Sf := mem_of_mem_erase (mem_sdiff.mp hy).1
      have hyu1 : y ≠ u1 := (mem_erase.mp (mem_sdiff.mp hy).1).1
      have hyw : G.Adj y w := (mem_neighborFinset G y w).mp hw
      rcases hsep y hyS w hyw with hwS | hw' | hw'
      · rw [hSf_eq] at hwS; simp only [mem_insert, mem_union] at hwS
        rcases hwS with hw' | hwA | hwY
        · subst w; exact absurd (mem_inter.mpr ⟨(mem_neighborFinset G u1 y).mpr hyw.symm, hyS⟩) (mem_sdiff.mp hy).2
        · exact mem_union_left _ (mem_union_left _ hwA)
        · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hyw.ne.symm, hwY⟩))
      · subst w; exact absurd hyw.symm (hnot_adj_x y hyS hyu1)
      · subst w; exact mem_union_right _ (mem_singleton_self z)
    have hY_A1_le1 : ∀ y ∈ Y, (G.neighborFinset y ∩ A1).card ≤ 1 := fun y hy =>
      le_trans (card_le_card (inter_subset_inter_left inter_subset_left)) (hcm u1 y (fun h => hu1Y (h ▸ hy)))
    -- Prove 4 ≤ Y.card (contradicting Y.card ≤ 3).
    suffices hY4 : 4 ≤ Y.card by omega
    by_contra hY_lt4
    -- First rule out Y.card = 0 (then both vertices of A1 must be adjacent to z, forming C4 with u1).
    rcases Finset.card_eq_two.mp hA1_eq2 with ⟨v1, v2, hv12, hA1_pair⟩
    have hv1A : v1 ∈ A1 := hA1_pair ▸ mem_insert_self v1 {v2}
    have hv2A : v2 ∈ A1 := hA1_pair ▸ mem_insert_of_mem (mem_singleton_self v2)
    have hu1v1 : G.Adj u1 v1 := (mem_neighborFinset G u1 v1).mp (mem_inter.mp hv1A).1
    have hu1v2 : G.Adj u1 v2 := (mem_neighborFinset G u1 v2).mp (mem_inter.mp hv2A).1
    by_cases hY0 : Y.card = 0
    · have hY_emp : Y = ∅ := Finset.card_eq_zero.mp hY0
      have hv1z : G.Adj v1 z := by
        by_contra hnz
        have hsub : G.neighborFinset v1 ⊆ {u1, v2} := by
          intro w hw
          have hmem := hN_A1 v1 hv1A hw
          rw [hA1_pair, hY_emp] at hmem; simp only [union_empty, mem_insert, mem_union, mem_singleton] at hmem
          rcases hmem with hw' | (hw' | hw') | hw' <;> subst w
          · exact mem_insert_self u1 {v2}
          · exact absurd ((mem_neighborFinset G v1 v1).mp hw) (G.loopless.irrefl v1)
          · exact mem_insert_of_mem (mem_singleton_self v2)
          · exact absurd ((mem_neighborFinset G v1 z).mp hw) hnz
        have h1 := card_le_card hsub; have h2 := card_insert_le u1 {v2}; have h3 : 3 ≤ (G.neighborFinset v1).card := hdeg3 v1; simp at h2; omega
      have hv2z : G.Adj v2 z := by
        by_contra hnz
        have hsub : G.neighborFinset v2 ⊆ {u1, v1} := by
          intro w hw
          have hmem := hN_A1 v2 hv2A hw
          rw [hA1_pair, hY_emp] at hmem; simp only [union_empty, mem_insert, mem_union, mem_singleton] at hmem
          rcases hmem with hw' | (hw' | hw') | hw' <;> subst w
          · exact mem_insert_self u1 {v1}
          · exact mem_insert_of_mem (mem_singleton_self v1)
          · exact absurd ((mem_neighborFinset G v2 v2).mp hw) (G.loopless.irrefl v2)
          · exact absurd ((mem_neighborFinset G v2 z).mp hw) hnz
        have h1 := card_le_card hsub; have h2 := card_insert_le u1 {v1}; have h3 : 3 ≤ (G.neighborFinset v2).card := hdeg3 v2; simp at h2; omega
      exact hno4 u1 v1 z v2 hzu1.symm hv12 hu1v1 hv1z hv2z.symm hu1v2.symm
    · -- Now Y.card ∈ {1, 2, 3}.
      have hY_sub_deg : ∀ y ∈ Y, G.degree y ≤
          (G.neighborFinset y ∩ A1).card + (G.neighborFinset y ∩ Y.erase y).card +
          (G.neighborFinset y ∩ {z}).card := by
        intro y hy
        have hsub : G.neighborFinset y ⊆
            (G.neighborFinset y ∩ A1) ∪ (G.neighborFinset y ∩ Y.erase y) ∪ (G.neighborFinset y ∩ {z}) := by
          intro w hw
          have hmem := hN_Y y hy hw
          simp only [mem_union, mem_inter] at hmem ⊢
          rcases hmem with (h1 | h2) | h3
          · exact Or.inl (Or.inl ⟨hw, h1⟩)
          · exact Or.inl (Or.inr ⟨hw, h2⟩)
          · exact Or.inr ⟨hw, h3⟩
        have h1 := card_le_card hsub
        have h2 := card_union_le ((G.neighborFinset y ∩ A1) ∪ (G.neighborFinset y ∩ Y.erase y)) (G.neighborFinset y ∩ {z})
        have h3 := card_union_le (G.neighborFinset y ∩ A1) (G.neighborFinset y ∩ Y.erase y)
        have hd : G.degree y = (G.neighborFinset y).card := rfl
        omega
      -- Every y ∈ Y with ¬ G.Adj z y has (N(y) ∩ Y.erase y).card ≥ 2!
      have hY_nz_ge2 : ∀ y ∈ Y, ¬ G.Adj z y → 2 ≤ (G.neighborFinset y ∩ Y.erase y).card ∧ (G.neighborFinset y ∩ A1).card = 1 := by
        intro y hy hnz
        have hz0 : (G.neighborFinset y ∩ {z}).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; simp only [mem_inter, mem_singleton, mem_neighborFinset] at hw
          exact hnz (hw.2 ▸ hw.1.symm)
        have hle1 := hY_A1_le1 y hy
        have h3 := hdeg3 y
        have hsp := hY_sub_deg y hy
        have hYe : (G.neighborFinset y ∩ Y.erase y).card ≤ Y.card - 1 := by
          calc (G.neighborFinset y ∩ Y.erase y).card ≤ (Y.erase y).card := card_le_card inter_subset_right
            _ = Y.card - 1 := card_erase_of_mem hy
        omega
      -- Count vertices in Y  G.neighborFinset z: card ≥ Y.card - 1.
      have hYnz_card : Y.card - 1 ≤ (Y \ G.neighborFinset z).card := by
        have h1 := card_sdiff (s := G.neighborFinset z) (t := Y)
        have h2 : (G.neighborFinset z ∩ Y).card = (Y ∩ G.neighborFinset z).card := by rw [inter_comm]
        omega
      have hY_ge1 : 1 ≤ Y.card := by omega
      have hY_le3 : Y.card ≤ 3 := by omega
      interval_cases hYc : Y.card
      · -- Y.card = 1: the unique y has |N(y) ∩ Y.erase y| = 0, so deg(y) ≤ 1 + 0 + 1 = 2 < 3!
        rcases Finset.card_eq_one.mp hYc with ⟨y, hy_eq⟩
        have hy : y ∈ Y := hy_eq ▸ mem_singleton_self y
        have hYe : (G.neighborFinset y ∩ Y.erase y).card = 0 := by
          have : (Y.erase y).card = 0 := by rw [card_erase_of_mem hy, hYc]
          have := card_le_card (inter_subset_right : G.neighborFinset y ∩ Y.erase y ⊆ Y.erase y); omega
        have hz1 : (G.neighborFinset y ∩ {z}).card ≤ 1 := le_trans (card_le_card inter_subset_right) (by simp)
        have h1 := hY_A1_le1 y hy; have h3 := hdeg3 y; have hsp := hY_sub_deg y hy; omega
      · -- Y.card = 2: some y ∈ Y has ¬ G.Adj z y, so |N(y) ∩ Y.erase y| ≥ 2 > 1 = Y.card - 1!
        rcases Finset.card_pos.mp (by omega : 0 < (Y \ G.neighborFinset z).card) with ⟨y, hy_mem⟩
        have hy : y ∈ Y := (mem_sdiff.mp hy_mem).1
        have hnz : ¬ G.Adj z y := fun h => (mem_sdiff.mp hy_mem).2 ((mem_neighborFinset G z y).mpr h)
        have hge2 := (hY_nz_ge2 y hy hnz).1
        have hle1 : (G.neighborFinset y ∩ Y.erase y).card ≤ 1 := by
          calc (G.neighborFinset y ∩ Y.erase y).card ≤ (Y.erase y).card := card_le_card inter_subset_right
            _ = 1 := by rw [card_erase_of_mem hy, hYc]
        omega
      · -- Y.card = 3: at least 2 vertices y1, y2 ∈ Y are not adjacent to z; both are adj to all of Y.erase themselves!
        rcases Finset.one_lt_card.mp (by omega : 1 < (Y \ G.neighborFinset z).card) with ⟨y1, hy1_m, y2, hy2_m, hy12⟩
        have hy1 : y1 ∈ Y := (mem_sdiff.mp hy1_m).1
        have hy2 : y2 ∈ Y := (mem_sdiff.mp hy2_m).1
        have hnz1 : ¬ G.Adj z y1 := fun h => (mem_sdiff.mp hy1_m).2 ((mem_neighborFinset G z y1).mpr h)
        have hnz2 : ¬ G.Adj z y2 := fun h => (mem_sdiff.mp hy2_m).2 ((mem_neighborFinset G z y2).mpr h)
        have hrem1 : ((Y.erase y1).erase y2).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm, hy2⟩), card_erase_of_mem hy1, hYc]
        rcases Finset.card_eq_one.mp hrem1 with ⟨y3, hy3_eq⟩
        have hy3_mem : y3 ∈ (Y.erase y1).erase y2 := hy3_eq ▸ mem_singleton_self y3
        have hy32 : y3 ≠ y2 := (mem_erase.mp hy3_mem).1
        have hy31 : y3 ≠ y1 := (mem_erase.mp (mem_of_mem_erase hy3_mem)).1
        have hy3 : y3 ∈ Y := mem_of_mem_erase (mem_of_mem_erase hy3_mem)
        have hY_triple : Y = {y1, y2, y3} := by
          apply (eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
          · rw [hYc, card_insert_of_notMem (by simp [hy12, hy31.symm]), card_pair hy32.symm]
        have ⟨h1_Ye, h1_A1⟩ := hY_nz_ge2 y1 hy1 hnz1
        have ⟨h2_Ye, h2_A1⟩ := hY_nz_ge2 y2 hy2 hnz2
        have h1_all : G.neighborFinset y1 ∩ Y.erase y1 = Y.erase y1 :=
          eq_of_subset_of_card_le inter_subset_right (by rw [card_erase_of_mem hy1, hYc]; exact h1_Ye)
        have h2_all : G.neighborFinset y2 ∩ Y.erase y2 = Y.erase y2 :=
          eq_of_subset_of_card_le inter_subset_right (by rw [card_erase_of_mem hy2, hYc]; exact h2_Ye)
        have hy1y2 : G.Adj y1 y2 := (mem_neighborFinset G y1 y2).mp (mem_inter.mp (h1_all ▸ mem_erase.mpr ⟨hy12.symm, hy2⟩)).1
        have hy1y3 : G.Adj y1 y3 := (mem_neighborFinset G y1 y3).mp (mem_inter.mp (h1_all ▸ mem_erase.mpr ⟨hy31, hy3⟩)).1
        have hy2y3 : G.Adj y2 y3 := (mem_neighborFinset G y2 y3).mp (mem_inter.mp (h2_all ▸ mem_erase.mpr ⟨hy32, hy3⟩)).1
        rcases Finset.card_eq_one.mp h1_A1 with ⟨w1, hw1_eq⟩
        rcases Finset.card_eq_one.mp h2_A1 with ⟨w2, hw2_eq⟩
        have hw1A : w1 ∈ A1 := (mem_inter.mp (hw1_eq ▸ mem_singleton_self w1)).2
        have hw2A : w2 ∈ A1 := (mem_inter.mp (hw2_eq ▸ mem_singleton_self w2)).2
        have hy1w1 : G.Adj y1 w1 := (mem_neighborFinset G y1 w1).mp (mem_inter.mp (hw1_eq ▸ mem_singleton_self w1)).1
        have hy2w2 : G.Adj y2 w2 := (mem_neighborFinset G y2 w2).mp (mem_inter.mp (hw2_eq ▸ mem_singleton_self w2)).1
        by_cases hw12 : w1 = w2
        · -- C4: w1 - y1 - y3 - y2 - w1
          have hw1y3 : w1 ≠ y3 := fun h => Finset.disjoint_left.mp hA1Y_disj hw1A (h ▸ hy3)
          exact hno4 w1 y1 y3 y2 hw1y3 hy12 hy1w1.symm hy1y3 hy2y3.symm (hw12 ▸ hy2w2)
        · -- A1 = {w1, w2}, and both w1, w2 must be adjacent to z!
          have hA1_w : A1 = {w1, w2} :=
            (eq_of_subset_of_card_le (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption)
              (by rw [hA1_eq2, card_pair hw12])).symm
          have hnw1w2 : ¬ G.Adj w1 w2 := fun h =>
            hno4 w1 w2 y2 y1 (fun heq => Finset.disjoint_left.mp hA1Y_disj hw1A (heq ▸ hy2))
              (fun heq => Finset.disjoint_left.mp hA1Y_disj hw2A (heq ▸ hy1)) h hy2w2.symm hy1y2.symm hy1w1
          have hnw1y2 : ¬ G.Adj w1 y2 := fun h => by
            have : w1 ∈ G.neighborFinset y2 ∩ A1 := mem_inter.mpr ⟨(mem_neighborFinset G y2 w1).mpr h.symm, hw1A⟩
            rw [hw2_eq, mem_singleton] at this; exact hw12 this
          have hnw2y1 : ¬ G.Adj w2 y1 := fun h => by
            have : w2 ∈ G.neighborFinset y1 ∩ A1 := mem_inter.mpr ⟨(mem_neighborFinset G y1 w2).mpr h.symm, hw2A⟩
            rw [hw1_eq, mem_singleton] at this; exact hw12 this.symm
          have hnw1y3 : ¬ G.Adj w1 y3 := fun h =>
            hno4 w1 y1 y2 y3 (fun heq => Finset.disjoint_left.mp hA1Y_disj hw1A (heq ▸ hy2)) hy31.symm hy1w1.symm hy1y2 hy2y3 h.symm
          have hnw2y3 : ¬ G.Adj w2 y3 := fun h =>
            hno4 w2 y2 y1 y3 (fun heq => Finset.disjoint_left.mp hA1Y_disj hw2A (heq ▸ hy1)) hy32.symm hy2w2.symm hy1y2.symm hy1y3 h.symm
          have hw1z : G.Adj w1 z := by
            by_contra hnz
            have hsub : G.neighborFinset w1 ⊆ {u1, y1} := by
              intro w hw
              have hmem := hN_A1 w1 hw1A hw
              rw [hA1_w, hY_triple] at hmem
              simp only [mem_insert, mem_union, mem_singleton] at hmem
              have hw1w : G.Adj w1 w := (mem_neighborFinset G w1 w).mp hw
              rcases hmem with hw' | ((hw' | hw') | (hw' | hw' | hw')) | hw' <;> subst w
              · exact mem_insert_self u1 {y1}
              · exact absurd hw1w (G.loopless.irrefl w1)
              · exact absurd hw1w hnw1w2
              · exact mem_insert_of_mem (mem_singleton_self y1)
              · exact absurd hw1w hnw1y2
              · exact absurd hw1w hnw1y3
              · exact absurd hw1w hnz
            have h1 := card_le_card hsub; have h2 := card_insert_le u1 {y1}; have h3 : 3 ≤ (G.neighborFinset w1).card := hdeg3 w1; simp at h2; omega
          have hw2z : G.Adj w2 z := by
            by_contra hnz
            have hsub : G.neighborFinset w2 ⊆ {u1, y2} := by
              intro w hw
              have hmem := hN_A1 w2 hw2A hw
              rw [hA1_w, hY_triple] at hmem
              simp only [mem_insert, mem_union, mem_singleton] at hmem
              have hw2w : G.Adj w2 w := (mem_neighborFinset G w2 w).mp hw
              rcases hmem with hw' | ((hw' | hw') | (hw' | hw' | hw')) | hw' <;> subst w
              · exact mem_insert_self u1 {y2}
              · exact absurd hw2w.symm hnw1w2
              · exact absurd hw2w (G.loopless.irrefl w2)
              · exact absurd hw2w hnw2y1
              · exact mem_insert_of_mem (mem_singleton_self y2)
              · exact absurd hw2w hnw2y3
              · exact absurd hw2w hnz
            have h1 := card_le_card hsub; have h2 := card_insert_le u1 {y2}; have h3 : 3 ≤ (G.neighborFinset w2).card := hdeg3 w2; simp at h2; omega
          exact hno4 u1 w1 z w2 hzu1.symm hw12
            ((mem_neighborFinset G u1 w1).mp (mem_inter.mp hw1A).1) hw1z hw2z.symm
            ((mem_neighborFinset G u1 w2).mp (mem_inter.mp hw2A).1).symm

/-- Outside the separated side `Sf`, `T = univ \ Sf` always has `9 ≤ T.card`. -/
private lemma outside_card_ge9 {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hno4 : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    (hno_adj4 : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (x z u1 u2 u3 : V) (Sf : Finset V)
    (hzx : z ≠ x) (hxS : x ∉ Sf) (hzS : z ∉ Sf) (hu1S : u1 ∈ Sf)
    (hu2S : u2 ∉ Sf) (hu3S : u3 ∉ Sf)
    (hNx_eq : G.neighborFinset x = {u1, u2, u3})
    (hu23 : u2 ≠ u3) (hu2_deg : 4 ≤ G.degree u2) (hu3_deg : 4 ≤ G.degree u3)
    (hzS2 : (G.neighborFinset z ∩ Sf).card = 2)
    (hsep : ∀ a ∈ Sf, ∀ b : V, G.Adj a b → b ∈ Sf ∨ b = x ∨ b = z) :
    9 ≤ (univ \ Sf).card := by
  let T : Finset V := univ \ Sf
  have hT_mem : ∀ w : V, w ∈ T ↔ w ∉ Sf := fun w => by simp [T]
  -- Helper: given u, u' with {u, u'} = {u2, u3}, u ≠ z, ¬ G.Adj u z, deduce 9 ≤ T.card!
  have hfrom_u : ∀ u u' : V, u ≠ u' → u ∉ Sf → u' ∉ Sf → u ≠ z → ¬ G.Adj u z →
      G.neighborFinset x = {u1, u, u'} → G.Adj x u → G.Adj x u' → 4 ≤ G.degree u → 4 ≤ G.degree u' → 9 ≤ T.card := by
    intro u u' huu' huS hu'S huz hnuz hNx_u hxu hxu' hu_deg hu'_deg
    have hnuu' : ¬ G.Adj u u' := fun h => by
      rcases hno_adj4 u u' h with h3 | h3 <;> omega
    let K : Finset V := {x, z, u, u'}
    have hK_sub : K ⊆ T := by
      intro w hw; simp only [K, mem_insert, mem_singleton] at hw
      rw [hT_mem]; rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hK_ge3 : 3 ≤ K.card := by
      have hsub : ({x, u, u'} : Finset V) ⊆ K := by intro w hw; simp [K] at hw ⊢; tauto
      have hc : ({x, u, u'} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hxu.ne, hxu'.ne]), card_pair huu']
      exact hc ▸ card_le_card hsub
    let A : Finset V := (G.neighborFinset u).erase x
    have hA_sub_N : A ⊆ G.neighborFinset u := erase_subset x _
    have hA3 : 3 ≤ A.card := by
      have hxu_in : x ∈ G.neighborFinset u := (mem_neighborFinset G u x).mpr hxu.symm
      rw [card_erase_of_mem hxu_in, SimpleGraph.card_neighborFinset_eq_degree]; omega
    have hA_sub_TK : A ⊆ T \ K := by
      intro v hv
      have huv : G.Adj u v := (mem_neighborFinset G u v).mp (mem_of_mem_erase hv)
      have hvx : v ≠ x := (mem_erase.mp hv).1
      have hvS : v ∉ Sf := fun hvS => by
        rcases hsep v hvS u huv.symm with h | h | h
        · exact huS h
        · exact hxu.ne h.symm
        · exact huz h
      have hvz : v ≠ z := fun h => hnuz (h ▸ huv)
      have hvu : v ≠ u := huv.ne.symm
      have hvu' : v ≠ u' := fun h => hnuu' (h ▸ huv)
      exact mem_sdiff.mpr ⟨(hT_mem v).mpr hvS, by simp [K, hvx, hvz, hvu, hvu']⟩
    let W : Finset V := (T \ K) \ A
    have hT_card : T.card = K.card + A.card + W.card := by
      have h1 := card_union_of_disjoint (disjoint_sdiff : Disjoint K (T \ K))
      rw [union_sdiff_of_subset hK_sub] at h1
      have h2 := card_union_of_disjoint (disjoint_sdiff : Disjoint A ((T \ K) \ A))
      rw [union_sdiff_of_subset hA_sub_TK] at h2
      change (T \ K).card = A.card + W.card at h2
      omega
    have hN_sub : ∀ v ∈ A, G.neighborFinset v ⊆ insert u (A ∪ W ∪ {z}) := by
      intro v hv w hw
      have hvTK := hA_sub_TK hv
      have hvS : v ∉ Sf := (hT_mem v).mp (mem_sdiff.mp hvTK).1
      have hvK : v ∉ K := (mem_sdiff.mp hvTK).2
      have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw
      have huv : G.Adj u v := (mem_neighborFinset G u v).mp (mem_of_mem_erase hv)
      have hwS : w ∉ Sf := fun hwS => by
        rcases hsep w hwS v hvw.symm with h | h | h
        · exact hvS h
        · exact hvK (by simp [K, h])
        · exact hvK (by simp [K, h])
      by_cases hwu : w = u
      · rw [hwu]; exact mem_insert_self u _
      by_cases hwz : w = z
      · rw [hwz]; exact mem_insert_of_mem (mem_union_right _ (mem_singleton_self z))
      have hwx : w ≠ x := fun h => by
        have hxv : G.Adj x v := h ▸ hvw.symm
        have hv_in : v ∈ G.neighborFinset x := (mem_neighborFinset G x v).mpr hxv
        rw [hNx_u] at hv_in; simp only [mem_insert, mem_singleton] at hv_in
        rcases hv_in with hv' | hv' | hv'
        · exact hvS (hv' ▸ hu1S)
        · exact hvK (by simp [K, hv'])
        · exact hvK (by simp [K, hv'])
      have hwu' : w ≠ u' := fun h =>
        hno4 x u v u' (fun heq => hvK (by simp [K, heq])) huu' hxu huv (h ▸ hvw) hxu'.symm
      have hwTK : w ∈ T \ K := mem_sdiff.mpr ⟨(hT_mem w).mpr hwS, by simp [K, hwx, hwz, hwu, hwu']⟩
      by_cases hwA : w ∈ A
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ hwA))
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hwTK, hwA⟩)))
    have huA : u ∉ A := fun h => (G.loopless.irrefl u) ((mem_neighborFinset G u u).mp (mem_of_mem_erase h))
    have huW : u ∉ W := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (by simp [K])
    have hzA : z ∉ A := fun h => (mem_sdiff.mp (hA_sub_TK h)).2 (by simp [K])
    have hzW : z ∉ W := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (by simp [K])
    have h6 := c4_free_expand_ge6 hno4 hdeg3 u z A W hA_sub_N hA3 huA huW huz.symm hzA hzW disjoint_sdiff hN_sub
    omega
  have hxu2 : G.Adj x u2 := (mem_neighborFinset G x u2).mp (by rw [hNx_eq]; simp)
  have hxu3 : G.Adj x u3 := (mem_neighborFinset G x u3).mp (by rw [hNx_eq]; simp)
  by_cases hz2 : z = u2
  · have hnu3z : ¬ G.Adj u3 z := fun h => by
      subst z; rcases hno_adj4 u3 u2 h with h3 | h3 <;> omega
    exact hfrom_u u3 u2 hu23.symm hu3S hu2S (hz2 ▸ hu23.symm) hnu3z (by rw [hNx_eq]; ext w; simp; tauto) hxu3 hxu2 hu3_deg hu2_deg
  · by_cases hu2z : G.Adj u2 z
    · -- deg(z) = 3, with 2 nbrs in Sf and 1 nbr u2 ∉ Sf, so ¬ G.Adj u3 z and u3 ≠ z!
      have hz_deg3 : G.degree z = 3 := by
        rcases hno_adj4 u2 z hu2z with h3 | h3 <;> omega
      have hnu23 : ¬ G.Adj u2 u3 := fun h => by
        rcases hno_adj4 u2 u3 h with h3 | h3 <;> omega
      have hz3 : u3 ≠ z := fun h => hnu23 (h ▸ hu2z)
      have hnu3z : ¬ G.Adj u3 z := fun hu3z => by
        have hsub : insert u2 (insert u3 (G.neighborFinset z ∩ Sf)) ⊆ G.neighborFinset z := by
          intro w hw; simp only [mem_insert] at hw
          rcases hw with hw | hw | hw
          · subst w; exact (mem_neighborFinset G z u2).mpr hu2z.symm
          · subst w; exact (mem_neighborFinset G z u3).mpr hu3z.symm
          · exact (mem_inter.mp hw).1
        have h1 := card_le_card hsub
        have hu2_not : u2 ∉ insert u3 (G.neighborFinset z ∩ Sf) := by
          simp [hu23, hu2S]
        have hu3_not : u3 ∉ G.neighborFinset z ∩ Sf := fun h => hu3S (mem_inter.mp h).2
        rw [card_insert_of_notMem hu2_not, card_insert_of_notMem hu3_not, hzS2,
            SimpleGraph.card_neighborFinset_eq_degree, hz_deg3] at h1
        omega
      exact hfrom_u u3 u2 hu23.symm hu3S hu2S hz3 hnu3z (by rw [hNx_eq]; ext w; simp; tauto) hxu3 hxu2 hu3_deg hu2_deg
    · exact hfrom_u u2 u3 hu23 hu2S hu3S (Ne.symm hz2) hu2z hNx_eq hxu2 hxu3 hu2_deg hu3_deg

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro V G _ _ _ hcard15 hmin _ hno_adj4 hex hsep_all
  classical
  by_cases hC4 : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
  · rcases hC4 with ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
    exact c4_of_adj hab hbc hcd hda hac hbd
  have hno4 : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a :=
    fun a b c d hac hbd hab hbc hcd hda => hC4 ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
  rcases hex with ⟨x, hx3, hx_hi⟩
  rcases hsep_all x hx3 hx_hi with ⟨z, S, hzx, _, hxS, hzS, _, hsep, hxS1, hzS2⟩
  let Sf : Finset V := univ.filter (· ∈ S)
  have hxSf : x ∉ Sf := by simp [Sf, hxS]
  have hzSf : z ∉ Sf := by simp [Sf, hzS]
  have hsep_f : ∀ a ∈ Sf, ∀ b : V, G.Adj a b → b ∈ Sf ∨ b = x ∨ b = z := by
    intro a ha b hab
    rcases hsep a (mem_filter.mp ha).2 b hab with h | h | h
    · exact Or.inl (mem_filter.mpr ⟨mem_univ b, h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hx_inter_eq : G.neighborFinset x ∩ Sf = (G.neighborFinset x).filter (· ∈ S) := by
    ext w; simp [Sf]
  have hz_inter_eq : G.neighborFinset z ∩ Sf = (G.neighborFinset z).filter (· ∈ S) := by
    ext w; simp [Sf]
  rw [← hx_inter_eq] at hxS1
  rw [← hz_inter_eq] at hzS2
  rcases Finset.card_eq_one.mp hxS1 with ⟨u1, hu1_eq⟩
  have hu1_mem : u1 ∈ G.neighborFinset x ∩ Sf := hu1_eq ▸ mem_singleton_self u1
  have hxu1 : G.Adj x u1 := (mem_neighborFinset G x u1).mp (mem_inter.mp hu1_mem).1
  have hu1Sf : u1 ∈ Sf := (mem_inter.mp hu1_mem).2
  have hrem2 : ((G.neighborFinset x).erase u1).card = 2 := by
    rw [card_erase_of_mem (mem_inter.mp hu1_mem).1, SimpleGraph.card_neighborFinset_eq_degree, hx3]
  rcases Finset.card_eq_two.mp hrem2 with ⟨u2, u3, hu23, hrem_eq⟩
  have hu2_mem : u2 ∈ (G.neighborFinset x).erase u1 := hrem_eq ▸ mem_insert_self u2 {u3}
  have hu3_mem : u3 ∈ (G.neighborFinset x).erase u1 := hrem_eq ▸ mem_insert_of_mem (mem_singleton_self u3)
  have hxu2 : G.Adj x u2 := (mem_neighborFinset G x u2).mp (mem_of_mem_erase hu2_mem)
  have hxu3 : G.Adj x u3 := (mem_neighborFinset G x u3).mp (mem_of_mem_erase hu3_mem)
  have hu2Sf : u2 ∉ Sf := fun h => by
    have : u2 ∈ G.neighborFinset x ∩ Sf := mem_inter.mpr ⟨mem_of_mem_erase hu2_mem, h⟩
    rw [hu1_eq, mem_singleton] at this; exact (mem_erase.mp hu2_mem).1 this
  have hu3Sf : u3 ∉ Sf := fun h => by
    have : u3 ∈ G.neighborFinset x ∩ Sf := mem_inter.mpr ⟨mem_of_mem_erase hu3_mem, h⟩
    rw [hu1_eq, mem_singleton] at this; exact (mem_erase.mp hu3_mem).1 this
  have hNx_eq : G.neighborFinset x = {u1, u2, u3} := by
    rw [← insert_erase (mem_inter.mp hu1_mem).1, hrem_eq]
  have h7 := side_card_ge7 hno4 hdeg3 x z u1 Sf hxSf hzSf hu1Sf (hx_hi u1 hxu1) hxu1 hu1_eq hzS2 hsep_f
  have h9 := outside_card_ge9 hno4 hdeg3 hno_adj4 x z u1 u2 u3 Sf hzx hxSf hzSf hu1Sf hu2Sf hu3Sf
    hNx_eq hu23 (hx_hi u2 hxu2) (hx_hi u3 hxu3) hzS2 hsep_f
  have hsplit := card_union_of_disjoint (disjoint_sdiff : Disjoint Sf (univ \ Sf))
  rw [union_sdiff_of_subset (subset_univ _), card_univ] at hsplit
  omega
