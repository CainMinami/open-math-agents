import OMAStatements.S_oeis_a261491_c2

namespace OMA_a261491_c2_Proof

open OMA.S_oeis_a261491_c2 Finset

private lemma card_union_shift_x_one (A : Finset Coord) :
    A.card + (A.image Prod.snd).card ≤ (A ∪ A.image (fun p => (p.1 + 1, p.2))).card := by
  have hdisj : Disjoint A ((A.image (fun p => (p.1 + 1, p.2))) \ A) := disjoint_sdiff
  rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint hdisj]
  gcongr
  let f : ℤ → Coord := fun y =>
    if h : (A.filter fun p => p.2 = y).Nonempty then
      (((A.filter fun p => p.2 = y).image Prod.fst).max' (h.image _) + 1, y)
    else (0, y)
  have hf_snd : ∀ y, (f y).2 = y := fun y => by dsimp [f]; split_ifs <;> rfl
  have hf_inj : Set.InjOn f (A.image Prod.snd) := fun y1 _ y2 _ h => by
    have := congrArg Prod.snd h; rwa [hf_snd, hf_snd] at this
  have hf_maps : Set.MapsTo f (A.image Prod.snd : Set ℤ)
      (((A.image (fun p => (p.1 + 1, p.2))) \ A : Finset Coord) : Set Coord) := by
    intro y hy
    rw [mem_coe, mem_image] at hy
    obtain ⟨p0, hp0, rfl⟩ := hy
    have hne : (A.filter fun p => p.2 = p0.2).Nonempty := ⟨p0, mem_filter.mpr ⟨hp0, rfl⟩⟩
    rw [mem_coe, mem_sdiff, mem_image]
    simp only [f, hne, ↓reduceDIte]
    set xs := (A.filter fun p => p.2 = p0.2).image Prod.fst
    set mx := xs.max' (hne.image _)
    obtain ⟨q, hq, hq1⟩ := mem_image.mp (Finset.max'_mem xs (hne.image _))
    rw [mem_filter] at hq
    refine ⟨⟨q, hq.1, Prod.ext (by omega) hq.2⟩, fun hmem => ?_⟩
    have hle : mx + 1 ≤ mx := Finset.le_max' xs (mx + 1)
      (mem_image.mpr ⟨(mx + 1, p0.2), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
    omega
  exact Finset.card_le_card_of_injOn f hf_maps hf_inj

private lemma card_union_shift_x_neg (A : Finset Coord) :
    A.card + (A.image Prod.snd).card ≤ (A ∪ A.image (fun p => (p.1 + -1, p.2))).card := by
  let neg : Coord → Coord := fun p => (-p.1, p.2)
  have hneg_inj : Function.Injective neg := fun ⟨a1, a2⟩ ⟨b1, b2⟩ h => by
    simp [neg] at h; exact Prod.ext h.1 h.2
  have h1 := card_union_shift_x_one (A.image neg)
  have hc1 : (A.image neg).card = A.card := Finset.card_image_of_injective A hneg_inj
  have hc2 : (A.image neg).image Prod.snd = A.image Prod.snd := by ext y; simp [neg]
  have hc3 : (A.image neg ∪ (A.image neg).image (fun p => (p.1 + 1, p.2))) =
      (A ∪ A.image (fun p => (p.1 + -1, p.2))).image neg := by
    ext ⟨x, y⟩
    simp only [mem_union, mem_image, neg]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨b, ⟨a, ha, h1⟩, h2⟩)
      · exact ⟨a, Or.inl ha, h⟩
      · exact ⟨(a.1 + -1, a.2), Or.inr ⟨a, ha, rfl⟩, by
          have hx1 := congrArg Prod.fst h1; have hy1 := congrArg Prod.snd h1
          have hx2 := congrArg Prod.fst h2; have hy2 := congrArg Prod.snd h2
          dsimp at hx1 hy1 hx2 hy2; exact Prod.ext (by omega) (by omega)⟩
    · rintro ⟨b, (hb | ⟨a, ha, h1⟩), h2⟩
      · exact Or.inl ⟨b, hb, h2⟩
      · exact Or.inr ⟨(-a.1, a.2), ⟨a, ha, rfl⟩, by
          have hx1 := congrArg Prod.fst h1; have hy1 := congrArg Prod.snd h1
          have hx2 := congrArg Prod.fst h2; have hy2 := congrArg Prod.snd h2
          dsimp at hx1 hy1 hx2 hy2; exact Prod.ext (by omega) (by omega)⟩
  rw [hc1, hc2, hc3, Finset.card_image_of_injective _ hneg_inj] at h1
  exact h1

private lemma card_union_shift_x (A : Finset Coord) (d : ℤ) (hd : d = 1 ∨ d = -1) :
    A.card + (A.image Prod.snd).card ≤ (A ∪ A.image (fun p => (p.1 + d, p.2))).card := by
  rcases hd with rfl | rfl
  · exact card_union_shift_x_one A
  · exact card_union_shift_x_neg A

private lemma card_union_shift_y (A : Finset Coord) (d : ℤ) (hd : d = 1 ∨ d = -1) :
    A.card + (A.image Prod.fst).card ≤ (A ∪ A.image (fun p => (p.1, p.2 + d))).card := by
  let sw : Coord → Coord := fun p => (p.2, p.1)
  have hsw_inj : Function.Injective sw := fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have h1 := card_union_shift_x (A.image sw) d hd
  have hc1 : (A.image sw).card = A.card := Finset.card_image_of_injective A hsw_inj
  have hc2 : ((A.image sw).image Prod.snd) = A.image Prod.fst := by
    ext x; simp [sw]
  have hc3 : ((A.image sw) ∪ (A.image sw).image (fun p => (p.1 + d, p.2))) =
      (A ∪ A.image (fun p => (p.1, p.2 + d))).image sw := by
    ext ⟨y, x⟩
    simp [sw, Prod.ext_iff]
  rw [hc1, hc2, hc3, Finset.card_image_of_injective _ hsw_inj] at h1
  exact h1

private lemma card_proj1_union_shift_x (A : Finset Coord) (hA : A.Nonempty) (d : ℤ) (hd : d = 1 ∨ d = -1) :
    (A.image Prod.fst).card + 1 ≤ ((A ∪ A.image (fun p => (p.1 + d, p.2))).image Prod.fst).card := by
  set xs := A.image Prod.fst
  have hxs : xs.Nonempty := hA.image Prod.fst
  rcases hd with rfl | rfl
  · set mx := xs.max' hxs
    have hmem : mx + 1 ∈ (A ∪ A.image (fun p => (p.1 + 1, p.2))).image Prod.fst := by
      obtain ⟨q, hq, hq1⟩ := mem_image.mp (Finset.max'_mem xs hxs)
      exact mem_image.mpr ⟨(q.1 + 1, q.2), mem_union_right _ (mem_image.mpr ⟨q, hq, rfl⟩), by dsimp; omega⟩
    have hnot : mx + 1 ∉ xs := fun h => by
      have := Finset.le_max' xs (mx + 1) h; omega
    have hsub : insert (mx + 1) xs ⊆ (A ∪ A.image (fun p => (p.1 + 1, p.2))).image Prod.fst := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hmem
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp hx'
        exact mem_image.mpr ⟨q, mem_union_left _ hq, rfl⟩
    calc xs.card + 1 = (insert (mx + 1) xs).card := (Finset.card_insert_of_notMem hnot).symm
      _ ≤ _ := Finset.card_le_card hsub
  · set mn := xs.min' hxs
    have hmem : mn - 1 ∈ (A ∪ A.image (fun p => (p.1 + -1, p.2))).image Prod.fst := by
      obtain ⟨q, hq, hq1⟩ := mem_image.mp (Finset.min'_mem xs hxs)
      exact mem_image.mpr ⟨(q.1 + -1, q.2), mem_union_right _ (mem_image.mpr ⟨q, hq, rfl⟩), by dsimp; omega⟩
    have hnot : mn - 1 ∉ xs := fun h => by
      have := Finset.min'_le xs (mn - 1) h; omega
    have hsub : insert (mn - 1) xs ⊆ (A ∪ A.image (fun p => (p.1 + -1, p.2))).image Prod.fst := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hmem
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp hx'
        exact mem_image.mpr ⟨q, mem_union_left _ hq, rfl⟩
    calc xs.card + 1 = (insert (mn - 1) xs).card := (Finset.card_insert_of_notMem hnot).symm
      _ ≤ _ := Finset.card_le_card hsub

private lemma neighbors_eq_two_shifts (d : ℤ) (A : Finset Coord) :
    neighbors d A =
      (A ∪ A.image (fun p => (p.1 + d, p.2))) ∪
        (A ∪ A.image (fun p => (p.1 + d, p.2))).image (fun p => (p.1, p.2 + d)) := by
  ext ⟨x, y⟩
  simp only [neighbors, mem_biUnion, mem_product, mem_insert, mem_singleton, mem_union, mem_image]
  constructor
  · rintro ⟨a, ha, h1 | h1, h2 | h2⟩
    · exact Or.inl (Or.inl (by rwa [h1, h2]))
    · exact Or.inr ⟨a, Or.inl ha, Prod.ext h1.symm h2.symm⟩
    · exact Or.inl (Or.inr ⟨a, ha, Prod.ext h1.symm h2.symm⟩)
    · exact Or.inr ⟨(a.1 + d, a.2), Or.inr ⟨a, ha, rfl⟩, Prod.ext h1.symm h2.symm⟩
  · rintro ((ha | ⟨a, ha, h⟩) | ⟨b, (hb | ⟨a, ha, h1⟩), h2⟩)
    · exact ⟨(x, y), ha, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨a, ha, Or.inr (congrArg Prod.fst h).symm, Or.inl (congrArg Prod.snd h).symm⟩
    · exact ⟨b, hb, Or.inl (congrArg Prod.fst h2).symm, Or.inr (congrArg Prod.snd h2).symm⟩
    · exact ⟨a, ha, Or.inr (by have := congrArg Prod.fst h1; have := congrArg Prod.fst h2; omega),
        Or.inr (by have := congrArg Prod.snd h1; have := congrArg Prod.snd h2; omega)⟩

private lemma card_neighbors_ge (d : ℤ) (hd : d = 1 ∨ d = -1) (A : Finset Coord) (hA : A.Nonempty) :
    A.card + (A.image Prod.fst).card + (A.image Prod.snd).card + 1 ≤ (neighbors d A).card := by
  rw [neighbors_eq_two_shifts]
  have h1 := card_union_shift_x A d hd
  have h2 := card_proj1_union_shift_x A hA d hd
  have h3 := card_union_shift_y (A ∪ A.image (fun p => (p.1 + d, p.2))) d hd
  omega

private lemma card_neighbors_sqrt_ge (d : ℤ) (hd : d = 1 ∨ d = -1) (A : Finset Coord) (hA : A.Nonempty) :
    (Real.sqrt (A.card : ℝ) + 1) ^ 2 ≤ ((neighbors d A).card : ℝ) := by
  have hcard := card_neighbors_ge d hd A hA
  have hprod : A.card ≤ (A.image Prod.fst).card * (A.image Prod.snd).card := by
    calc A.card ≤ ((A.image Prod.fst) ×ˢ (A.image Prod.snd)).card :=
          Finset.card_le_card fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
      _ = (A.image Prod.fst).card * (A.image Prod.snd).card := Finset.card_product _ _
  have hprodR : (A.card : ℝ) ≤ ((A.image Prod.fst).card : ℝ) * ((A.image Prod.snd).card : ℝ) := by
    exact_mod_cast hprod
  have hamgm : 2 * Real.sqrt (A.card : ℝ) ≤ ((A.image Prod.fst).card : ℝ) + ((A.image Prod.snd).card : ℝ) := by
    have hsq : (2 * Real.sqrt (A.card : ℝ)) ^ 2 ≤
        (((A.image Prod.fst).card : ℝ) + ((A.image Prod.snd).card : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [sq_nonneg (((A.image Prod.fst).card : ℝ) - ((A.image Prod.snd).card : ℝ))]
    nlinarith [Real.sqrt_nonneg (A.card : ℝ)]
  have hcardR : (A.card : ℝ) + ((A.image Prod.fst).card : ℝ) + ((A.image Prod.snd).card : ℝ) + 1 ≤
      ((neighbors d A).card : ℝ) := by exact_mod_cast hcard
  have hsq : (Real.sqrt (A.card : ℝ) + 1) ^ 2 = (A.card : ℝ) + 2 * Real.sqrt (A.card : ℝ) + 1 := by
    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) A.card)
    linarith [show (Real.sqrt (A.card : ℝ) + 1) ^ 2 =
      Real.sqrt (A.card : ℝ) ^ 2 + 2 * Real.sqrt (A.card : ℝ) + 1 by ring]
  linarith

private lemma touch_iff_mem_neighbors_neg (a b : Coord) :
    Touch a b ↔ b ∈ ({a.1, a.1 + -1} : Finset ℤ) ×ˢ ({a.2, a.2 + -1} : Finset ℤ) := by
  simp only [Touch, mem_product, mem_insert, mem_singleton]
  omega

private lemma touch_iff_mem_neighbors_pos (a b : Coord) :
    Touch a b ↔ a ∈ ({b.1, b.1 + 1} : Finset ℤ) ×ˢ ({b.2, b.2 + 1} : Finset ℤ) := by
  simp only [Touch, mem_product, mem_insert, mem_singleton]

private lemma polyomino_has_neighbor {T : Region} (hP : IsPolyomino T) (h2 : 2 ≤ area T) :
    ∀ x, Inside T x → ∃ y, Inside T y ∧ Adjacent x y := by
  obtain ⟨root, hroot, hreach⟩ := hP
  intro x hx
  by_cases hxr : x = root
  · subst hxr
    have hex_other : ∃ z, Inside T z ∧ z ≠ x := by
      by_contra hall
      push Not at hall
      cases x with
      | inl a =>
        have h1 : T.1 ⊆ {a} := fun c hc => mem_singleton.mpr (Sum.inl.inj (hall (.inl c) hc))
        have h2' : T.2 = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc =>
          Sum.inr_ne_inl (hall (.inr c) hc)
        have hle : T.1.card ≤ 1 := (Finset.card_le_card h1).trans (by simp)
        unfold area at h2; rw [h2', card_empty] at h2; omega
      | inr b =>
        have h1 : T.1 = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc =>
          Sum.inl_ne_inr (hall (.inl c) hc)
        have h2' : T.2 ⊆ {b} := fun c hc => mem_singleton.mpr (Sum.inr.inj (hall (.inr c) hc))
        have hle : T.2.card ≤ 1 := (Finset.card_le_card h2').trans (by simp)
        unfold area at h2; rw [h1, card_empty] at h2; omega
    obtain ⟨z, hz, hzne⟩ := hex_other
    rcases Relation.ReflTransGen.cases_head (hreach z hz) with rfl | ⟨y, hy, _⟩
    · exact absurd rfl hzne
    · exact ⟨y, hy.2.1, hy.2.2⟩
  · rcases Relation.ReflTransGen.cases_tail (hreach x hx) with rfl | ⟨y, _, hy⟩
    · exact absurd rfl hxr
    · refine ⟨y, hy.1, ?_⟩
      cases y <;> cases x <;> simpa [Adjacent] using hy.2.2

private lemma polyomino_subsets {T : Region} (hP : IsPolyomino T) (h2 : 2 ≤ area T) :
    T.1.Nonempty ∧ T.2.Nonempty ∧ T.2 ⊆ neighbors (-1) T.1 ∧ T.1 ⊆ neighbors 1 T.2 := by
  have hnb := polyomino_has_neighbor hP h2
  have hsub2 : T.2 ⊆ neighbors (-1) T.1 := by
    intro b hb
    obtain ⟨y, hy, hadj⟩ := hnb (.inr b) hb
    cases y with
    | inl a => exact mem_biUnion.mpr ⟨a, hy, (touch_iff_mem_neighbors_neg a b).mp hadj⟩
    | inr _ => simp [Adjacent] at hadj
  have hsub1 : T.1 ⊆ neighbors 1 T.2 := by
    intro a ha
    obtain ⟨y, hy, hadj⟩ := hnb (.inl a) ha
    cases y with
    | inl _ => simp [Adjacent] at hadj
    | inr b => exact mem_biUnion.mpr ⟨b, hy, (touch_iff_mem_neighbors_pos a b).mp hadj⟩
  have hne1 : T.1.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h2e : T.2 = ∅ := by
      have : neighbors (-1) T.1 = ∅ := by simp [neighbors, h]
      exact Finset.subset_empty.mp (this ▸ hsub2)
    unfold area at h2; rw [h, h2e] at h2; simp at h2
  have hne2 : T.2.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1e : T.1 = ∅ := by
      have : neighbors 1 T.2 = ∅ := by simp [neighbors, h]
      exact Finset.subset_empty.mp (this ▸ hsub1)
    unfold area at h2; rw [h, h1e] at h2; simp at h2
  exact ⟨hne1, hne2, hsub2, hsub1⟩

private lemma perimeter_lower_bound {n : ℕ} (hn : 1 ≤ n) {T : Region}
    (hP : IsPolyomino T) (hA : area T = n) :
    Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4)) ≤ perimeter T := by
  apply Nat.ceil_le.mpr
  by_cases h1 : n = 1
  · subst h1
    simp only [Nat.cast_one]
    have hsq : Real.sqrt (8 * (1 : ℝ) - 4) = 2 := by
      rw [show (8 * (1 : ℝ) - 4) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hper : 4 ≤ perimeter T := by
      unfold area at hA
      by_cases hc1 : T.1.card = 1
      · have hc2 : T.2.card = 0 := by omega
        have h2e : T.2 = ∅ := Finset.card_eq_zero.mp hc2
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
        unfold perimeter
        rw [ha, h2e, Finset.sdiff_empty]
        have : (neighbors (-1) {a}).card = 4 := by
          simp [neighbors, Finset.card_product, Finset.card_pair (show a.1 ≠ a.1 + -1 by omega),
            Finset.card_pair (show a.2 ≠ a.2 + -1 by omega)]
        omega
      · have hc1' : T.1.card = 0 := by omega
        have hc2 : T.2.card = 1 := by omega
        have h1e : T.1 = ∅ := Finset.card_eq_zero.mp hc1'
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc2
        unfold perimeter
        rw [hb, h1e, Finset.sdiff_empty]
        have : (neighbors 1 {b}).card = 4 := by
          simp [neighbors, Finset.card_product, Finset.card_pair (show b.1 ≠ b.1 + 1 by omega),
            Finset.card_pair (show b.2 ≠ b.2 + 1 by omega)]
        omega
    have : (4 : ℝ) ≤ (perimeter T : ℝ) := by exact_mod_cast hper
    linarith
  · have h2 : 2 ≤ area T := by omega
    obtain ⟨hne1, hne2, hsub2, hsub1⟩ := polyomino_subsets hP h2
    have hP_ge : (Real.sqrt (T.1.card : ℝ) + 1) ^ 2 ≤ ((neighbors (-1) T.1).card : ℝ) :=
      card_neighbors_sqrt_ge (-1) (Or.inr rfl) T.1 hne1
    have hQ_ge : (Real.sqrt (T.2.card : ℝ) + 1) ^ 2 ≤ ((neighbors 1 T.2).card : ℝ) :=
      card_neighbors_sqrt_ge 1 (Or.inl rfl) T.2 hne2
    have hPb : (T.2.card : ℝ) ≤ ((neighbors (-1) T.1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub2
    have hQa : (T.1.card : ℝ) ≤ ((neighbors 1 T.2).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub1
    have hper_eq : (perimeter T : ℝ) =
        ((neighbors (-1) T.1).card : ℝ) + ((neighbors 1 T.2).card : ℝ) - (n : ℝ) := by
      unfold perimeter
      have hc1 : (neighbors (-1) T.1 \ T.2).card + T.2.card = (neighbors (-1) T.1).card :=
        Finset.card_sdiff_add_card_eq_card hsub2
      have hc2 : (neighbors 1 T.2 \ T.1).card + T.1.card = (neighbors 1 T.2).card :=
        Finset.card_sdiff_add_card_eq_card hsub1
      have harea : T.1.card + T.2.card = n := hA
      have : (neighbors (-1) T.1 \ T.2).card + (neighbors 1 T.2 \ T.1).card + n =
          (neighbors (-1) T.1).card + (neighbors 1 T.2).card := by omega
      have hR : ((neighbors (-1) T.1 \ T.2).card : ℝ) + ((neighbors 1 T.2 \ T.1).card : ℝ) + (n : ℝ) =
          ((neighbors (-1) T.1).card : ℝ) + ((neighbors 1 T.2).card : ℝ) := by exact_mod_cast this
      push_cast; linarith
    set x := Real.sqrt (T.1.card : ℝ)
    set y := Real.sqrt (T.2.card : ℝ)
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = (T.1.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hy2 : y ^ 2 = (T.2.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hxy_sum : x ^ 2 + y ^ 2 = (n : ℝ) := by
      rw [hx2, hy2]; exact_mod_cast hA
    rw [hper_eq]
    by_cases hcase1 : y ≤ x + 1 ∧ x ≤ y + 1
    · have h2xy : (n : ℝ) - 1 ≤ 2 * x * y := by
        have hsq : (x - y) ^ 2 ≤ 1 := by
          have h1' : -1 ≤ x - y := by linarith only [hcase1.1]
          have h2' : x - y ≤ 1 := by linarith only [hcase1.2]
          nlinarith only [h1', h2']
        linarith only [hsq, hxy_sum, show (x - y) ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y by ring]
      have hrt : Real.sqrt (8 * (n : ℝ) - 4) ≤ 2 * (x + y) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by linarith only [hx0, hy0], ?_⟩
        linarith only [h2xy, hxy_sum, show (2 * (x + y)) ^ 2 = 4 * (x ^ 2 + y ^ 2) + 8 * (x * y) by ring]
      linarith only [hP_ge, hQ_ge, hrt, hxy_sum,
        show (x + 1) ^ 2 + (y + 1) ^ 2 - (x ^ 2 + y ^ 2) = 2 + 2 * (x + y) by ring]
    · push Not at hcase1
      by_cases hlt : x + 1 < y
      · have hdiff : 0 ≤ (y - 1 - x) * (y - 1 + x) :=
          mul_nonneg (by linarith only [hlt]) (by linarith only [hx0, hlt])
        have h1' : 4 * y - 2 ≤ y ^ 2 - x ^ 2 + 2 * y - 1 := by
          linarith only [hdiff, show (y - 1 - x) * (y - 1 + x) = y ^ 2 - x ^ 2 - 2 * y + 1 by ring]
        have h2' : 8 * (n : ℝ) - 4 ≤ (4 * y - 2) ^ 2 := by
          linarith only [hdiff, hxy_sum, show (4 * y - 2) ^ 2 - (8 * (x ^ 2 + y ^ 2) - 4) =
            8 * ((y - 1 - x) * (y - 1 + x)) by ring]
        have hsq_le : (4 * y - 2) ^ 2 ≤ (y ^ 2 - x ^ 2 + 2 * y - 1) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (by linarith only [hx0, hlt]) h1'
        have hrt : Real.sqrt (8 * (n : ℝ) - 4) ≤ y ^ 2 - x ^ 2 + 2 * y - 1 :=
          Real.sqrt_le_iff.mpr ⟨by linarith only [hx0, hlt, h1'], h2'.trans hsq_le⟩
        linarith only [hPb, hQ_ge, hrt, hxy_sum, hy2,
          show y ^ 2 + (y + 1) ^ 2 - (x ^ 2 + y ^ 2) = 2 + (y ^ 2 - x ^ 2 + 2 * y - 1) by ring]
      · have hlt2 : y + 1 < x := hcase1 (by linarith only [hlt])
        have hdiff : 0 ≤ (x - 1 - y) * (x - 1 + y) :=
          mul_nonneg (by linarith only [hlt2]) (by linarith only [hy0, hlt2])
        have h1' : 4 * x - 2 ≤ x ^ 2 - y ^ 2 + 2 * x - 1 := by
          linarith only [hdiff, show (x - 1 - y) * (x - 1 + y) = x ^ 2 - y ^ 2 - 2 * x + 1 by ring]
        have h2' : 8 * (n : ℝ) - 4 ≤ (4 * x - 2) ^ 2 := by
          linarith only [hdiff, hxy_sum, show (4 * x - 2) ^ 2 - (8 * (x ^ 2 + y ^ 2) - 4) =
            8 * ((x - 1 - y) * (x - 1 + y)) by ring]
        have hsq_le : (4 * x - 2) ^ 2 ≤ (x ^ 2 - y ^ 2 + 2 * x - 1) ^ 2 := by
          rw [sq, sq]; exact mul_self_le_mul_self (by linarith only [hy0, hlt2]) h1'
        have hrt : Real.sqrt (8 * (n : ℝ) - 4) ≤ x ^ 2 - y ^ 2 + 2 * x - 1 :=
          Real.sqrt_le_iff.mpr ⟨by linarith only [hy0, hlt2, h1'], h2'.trans hsq_le⟩
        linarith only [hQa, hP_ge, hrt, hxy_sum, hx2,
          show x ^ 2 + (x + 1) ^ 2 - (x ^ 2 + y ^ 2) = 2 + (x ^ 2 - y ^ 2 + 2 * x - 1) by ring]

private noncomputable def rect (a b : ℤ) (w h : ℕ) : Finset Coord :=
  Finset.Ico a (a + w) ×ˢ Finset.Ico b (b + h)

private lemma card_rect (a b : ℤ) (w h : ℕ) : (rect a b w h).card = w * h := by
  simp [rect, Finset.card_product, Int.card_Ico]

private lemma neighbors_union (d : ℤ) (A B : Finset Coord) :
    neighbors d (A ∪ B) = neighbors d A ∪ neighbors d B :=
  Finset.union_biUnion

private lemma neighbors_neg_rect (a b : ℤ) (w h : ℕ) (hw : 0 < w) (hh : 0 < h) :
    neighbors (-1) (rect a b w h) = rect (a - 1) (b - 1) (w + 1) (h + 1) := by
  ext ⟨x, y⟩
  simp only [neighbors, rect, mem_biUnion, mem_product, mem_Ico, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hx | hx, hy | hy⟩ <;> omega
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine ⟨(if x < a then a else x, if y < b then b else y), ?_, ?_, ?_⟩ <;> split_ifs <;> omega

private lemma neighbors_pos_rect (a b : ℤ) (w h : ℕ) (hw : 0 < w) (hh : 0 < h) :
    neighbors 1 (rect a b w h) = rect a b (w + 1) (h + 1) := by
  ext ⟨x, y⟩
  simp only [neighbors, rect, mem_biUnion, mem_product, mem_Ico, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hx | hx, hy | hy⟩ <;> omega
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    refine ⟨(if x < a + w then x else a + w - 1, if y < b + h then y else b + h - 1), ?_, ?_, ?_⟩ <;>
      split_ifs <;> omega

private lemma reach_rect_pair {S : Region} {w1 h1 w2 h2 : ℕ}
    (h1sub : rect 0 0 w1 h1 ⊆ S.1) (h2sub : rect 0 0 w2 h2 ⊆ S.2)
    (hw : 0 < w1 ∧ 0 < w2) (hh : 0 < h1 ∧ 0 < h2)
    (hw12 : w1 ≤ w2 + 1 ∧ w2 ≤ w1) (hh12 : h1 ≤ h2 + 1 ∧ h2 ≤ h1) :
    ∀ x, (match x with | .inl p => p ∈ rect 0 0 w1 h1 | .inr p => p ∈ rect 0 0 w2 h2) →
      Relation.ReflTransGen (fun a b => Inside S a ∧ Inside S b ∧ Adjacent a b) (.inl (0, 0)) x := by
  have h00_1 : (0, 0) ∈ rect 0 0 w1 h1 := by simp [rect]; omega
  have h00_2 : (0, 0) ∈ rect 0 0 w2 h2 := by simp [rect]; omega
  have hstep_b : ∀ i j : ℕ, i < w2 → j < h2 →
      Relation.ReflTransGen (fun a b => Inside S a ∧ Inside S b ∧ Adjacent a b)
        (.inl (0, 0)) (.inr (i, j)) := by
    intro i j hi hj
    induction i with
    | zero =>
      induction j with
      | zero =>
        exact Relation.ReflTransGen.single ⟨h1sub h00_1, h2sub h00_2, by simp [Adjacent, Touch]⟩
      | succ j ihj =>
        have hprev := ihj (by omega)
        have hmid1 : Inside S (.inl ((0 : ℤ), (j + 1 : ℤ))) := h1sub (by simp [rect]; omega)
        have hcur2 : Inside S (.inr ((0 : ℤ), (j + 1 : ℤ))) := h2sub (by simp [rect]; omega)
        have hprev2 : Inside S (.inr ((0 : ℤ), (j : ℤ))) := h2sub (by simp [rect]; omega)
        exact (hprev.tail ⟨hprev2, hmid1, by simp [Adjacent, Touch]⟩).tail
          ⟨hmid1, hcur2, by simp [Adjacent, Touch]⟩
    | succ i ihi =>
      have hprev := ihi (by omega)
      have hmid1 : Inside S (.inl ((i + 1 : ℤ), (j : ℤ))) := h1sub (by simp [rect]; omega)
      have hcur2 : Inside S (.inr ((i + 1 : ℤ), (j : ℤ))) := h2sub (by simp [rect]; omega)
      have hprev2 : Inside S (.inr ((i : ℤ), (j : ℤ))) := h2sub (by simp [rect]; omega)
      exact (hprev.tail ⟨hprev2, hmid1, by simp [Adjacent, Touch]⟩).tail
        ⟨hmid1, hcur2, by simp [Adjacent, Touch]⟩
  intro x hx
  cases x with
  | inr p =>
    simp only [rect, mem_product, mem_Ico, zero_add] at hx
    have hp1 : (p.1.toNat : ℤ) = p.1 := Int.toNat_of_nonneg hx.1.1
    have hp2 : (p.2.toNat : ℤ) = p.2 := Int.toNat_of_nonneg hx.2.1
    have := hstep_b p.1.toNat p.2.toNat (by omega) (by omega)
    simpa [hp1, hp2] using this
  | inl p =>
    simp only [rect, mem_product, mem_Ico, zero_add] at hx
    let bi : ℕ := if p.1.toNat < w2 then p.1.toNat else w2 - 1
    let bj : ℕ := if p.2.toNat < h2 then p.2.toNat else h2 - 1
    have hbi : bi < w2 := by dsimp [bi]; split_ifs <;> omega
    have hbj : bj < h2 := by dsimp [bj]; split_ifs <;> omega
    have hreach_b := hstep_b bi bj hbi hbj
    have hbp : ((bi : ℤ), (bj : ℤ)) ∈ S.2 := h2sub (by simp [rect]; omega)
    have hap : p ∈ S.1 := h1sub (by simp [rect]; omega)
    have hadj : Adjacent (.inr ((bi : ℤ), (bj : ℤ))) (.inl p) := by
      simp only [Adjacent, Touch]
      dsimp [bi, bj]
      split_ifs <;> omega
    exact hreach_b.tail ⟨hbp, hap, hadj⟩

private lemma exists_optimal_region (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Region, IsPolyomino S ∧ area S = n ∧
      perimeter S = Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4)) := by
  by_cases h1 : n = 1
  · subst h1
    refine ⟨({(0, 0)}, ∅), ?_, by simp [area], ?_⟩
    · refine ⟨.inl (0, 0), by simp [Inside], fun x hx => ?_⟩
      cases x with
      | inl p => simp only [Inside, mem_singleton] at hx; subst hx; exact Relation.ReflTransGen.refl
      | inr p => simp [Inside] at hx
    · have hsq : Real.sqrt (8 * (1 : ℝ) - 4) = 2 := by
        rw [show (8 * (1 : ℝ) - 4) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hceil : Nat.ceil (2 + Real.sqrt (8 * (1 : ℝ) - 4)) = 4 := by
        rw [hsq]; norm_num
      simp only [Nat.cast_one, hceil]
      simp [perimeter, neighbors, Finset.card_product]
  · set p := Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4))
    have hp_ge : 4 ≤ p := by
      have hrt : (2 : ℝ) ≤ Real.sqrt (8 * (n : ℝ) - 4) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        apply Real.sqrt_le_sqrt
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      have hle : (4 : ℝ) ≤ (p : ℝ) := by linarith [Nat.le_ceil (2 + Real.sqrt (8 * (n : ℝ) - 4))]
      exact_mod_cast hle
    set m := p - 2
    have hm_ge : 2 ≤ m := by omega
    have hm_upper : 8 * n ≤ m ^ 2 + 4 := by
      have hle : 2 + Real.sqrt (8 * (n : ℝ) - 4) ≤ (p : ℝ) := Nat.le_ceil _
      have hrt : Real.sqrt (8 * (n : ℝ) - 4) ≤ (m : ℝ) := by
        have hp_eq : (p : ℝ) = (m : ℝ) + 2 := by exact_mod_cast (by omega : p = m + 2)
        linarith
      have hsq := Real.sqrt_le_iff.mp hrt
      have hR : ((8 * n : ℕ) : ℝ) ≤ ((m ^ 2 + 4 : ℕ) : ℝ) := by push_cast; linarith [hsq.2]
      exact_mod_cast hR
    have hm_lower : (m - 1) ^ 2 + 4 < 8 * n := by
      by_contra hle
      push Not at hle
      have hleR : (8 * (n : ℝ) - 4) ≤ ((m - 1 : ℕ) : ℝ) ^ 2 := by
        have h1' : ((8 * n : ℕ) : ℝ) ≤ (((m - 1) ^ 2 + 4 : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast at h1'
        linarith
      have hrt : Real.sqrt (8 * (n : ℝ) - 4) ≤ ((m - 1 : ℕ) : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hleR⟩
      have hceil_le : p ≤ m + 1 := by
        apply Nat.ceil_le.mpr
        have : ((m + 1 : ℕ) : ℝ) = 2 + ((m - 1 : ℕ) : ℝ) := by
          have : m + 1 = 2 + (m - 1) := by omega
          exact_mod_cast this
        linarith
      omega
    have hm_eq : p = m + 2 := by omega
    rw [hm_eq]
    set k := m / 4
    have hrem : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hrem with hr | hr | hr | hr
    · -- m = 4k, k >= 1
      have hk : 1 ≤ k := by omega
      have hmk : m = 4 * k := by omega
      have hk_le : k ≤ 2 * k ^ 2 := by nlinarith
      have hlo : 2 * k ^ 2 - k < n := by
        have h1' : (4 * k - 1) ^ 2 + 4 < 8 * n := by rwa [hmk] at hm_lower
        have h2' : 4 * k - 1 + 1 = 4 * k := by omega
        have h3' : 2 * k ^ 2 - k + k = 2 * k ^ 2 := Nat.sub_add_cancel hk_le
        nlinarith only [h1', h2', h3', hk]
      have hhi : n ≤ 2 * k ^ 2 := by
        have h1' : 8 * n ≤ (4 * k) ^ 2 + 4 := by rwa [hmk] at hm_upper
        nlinarith only [h1']
      set t := n - (2 * k ^ 2 - k)
      have ht1 : 1 ≤ t := by omega
      have htk : t ≤ k := by
        have h3' : 2 * k ^ 2 - k + k = 2 * k ^ 2 := Nat.sub_add_cancel hk_le
        omega
      set A := rect 0 0 k k
      set B := rect 0 0 k (k - 1) ∪ rect 0 (k - 1) t 1
      have hdisjB : Disjoint (rect 0 0 k (k - 1)) (rect 0 (k - 1) t 1) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [rect, mem_product, mem_Ico] at hp1 hp2; omega
      have hnbA : neighbors (-1) A = rect (-1) (-1) (k + 1) (k + 1) :=
        neighbors_neg_rect 0 0 k k hk hk
      have hB_sub : B ⊆ neighbors (-1) A := by
        rw [hnbA]; intro p hp
        simp only [B, rect, mem_union, mem_product, mem_Ico] at hp ⊢; omega
      have hnbB : neighbors 1 B = rect 0 0 (k + 1) k ∪ rect 0 (k - 1) (t + 1) 2 := by
        simp only [B, neighbors_union]
        by_cases hk1 : k = 1
        · have ht1' : t = 1 := by omega
          rw [hk1, ht1']
          ext ⟨x, y⟩
          simp only [neighbors, rect, mem_union, mem_biUnion, mem_product, mem_Ico,
            mem_insert, mem_singleton]
          constructor
          · rintro (⟨⟨u, v⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ | ⟨⟨u, v⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, hx | hx, hy | hy⟩) <;> omega
          · rintro (⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩)
            · exact Or.inr ⟨(0, 0), by omega, by omega, by omega⟩
            · exact Or.inr ⟨(0, 0), by omega, by omega, by omega⟩
        · rw [neighbors_pos_rect 0 0 k (k - 1) hk (by omega),
            neighbors_pos_rect 0 (k - 1) t 1 ht1 (by omega)]
          have : k - 1 + 1 = k := by omega
          rw [this]
      have hA_sub : A ⊆ neighbors 1 B := by
        rw [hnbB]; intro p hp
        simp only [A, rect, mem_union, mem_product, mem_Ico] at hp ⊢; omega
      have hcard_nbB : (neighbors 1 B).card = (k + 1) * k + (t + 1) := by
        rw [hnbB]
        have hdiff : rect 0 (k - 1) (t + 1) 2 \ rect 0 0 (k + 1) k = rect 0 k (t + 1) 1 := by
          ext ⟨x, y⟩; simp only [rect, mem_sdiff, mem_product, mem_Ico]; omega
        rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff,
          hdiff, card_rect, card_rect]; ring
      refine ⟨(A, B), ?_, ?_, ?_⟩
      · refine ⟨.inl (0, 0), by simp [Inside, A, rect]; omega, fun x hx => ?_⟩
        by_cases hk1 : k = 1
        · have ht1' : t = 1 := by omega
          have hreach := reach_rect_pair (S := (A, B)) (w1 := 1) (h1 := 1) (w2 := 1) (h2 := 1)
            (by intro p hp; simp only [A, hk1] at hp ⊢; exact hp)
            (by intro p hp; simp only [B, hk1, ht1', rect, mem_union, mem_product, mem_Ico] at hp ⊢; omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          apply hreach x
          cases x with
          | inl p => simpa [Inside, A, hk1] using hx
          | inr p => simp only [Inside, B, hk1, ht1', rect, mem_union, mem_product, mem_Ico] at hx ⊢; omega
        · have hreach := reach_rect_pair (S := (A, B)) (w1 := k) (h1 := k) (w2 := k) (h2 := k - 1)
            (Subset.refl _) Finset.subset_union_left
            ⟨hk, hk⟩ ⟨hk, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          cases x with
          | inl p => exact hreach (.inl p) hx
          | inr p =>
            rcases mem_union.mp hx with hp1 | hp2
            · exact hreach (.inr p) hp1
            · simp only [rect, mem_product, mem_Ico] at hp2
              have ha_mem : p ∈ A := by simp only [A, rect, mem_product, mem_Ico]; omega
              exact (hreach (.inl p) ha_mem).tail ⟨ha_mem, hx, by simp [Adjacent, Touch]⟩
      · unfold area
        dsimp only
        rw [Finset.card_union_of_disjoint hdisjB, card_rect, card_rect, card_rect]
        have hkk : k * (k - 1) + k = k * k := by rw [← Nat.mul_succ]; congr 1; omega
        have h2k : 2 * k ^ 2 - k = k * k + k * (k - 1) := by
          have : k * k = k ^ 2 := by ring
          omega
        omega
      · unfold perimeter
        dsimp only
        have hc1 : (neighbors (-1) A \ B).card + B.card = (neighbors (-1) A).card :=
          Finset.card_sdiff_add_card_eq_card hB_sub
        have hc2 : (neighbors 1 B \ A).card + A.card = (neighbors 1 B).card :=
          Finset.card_sdiff_add_card_eq_card hA_sub
        have hcardA : A.card = k * k := card_rect 0 0 k k
        have hcardB : B.card = k * (k - 1) + t := by
          rw [Finset.card_union_of_disjoint hdisjB, card_rect, card_rect]; ring
        have hcard_nbA : (neighbors (-1) A).card = (k + 1) * (k + 1) := by rw [hnbA, card_rect]
        rw [hcardB, hcard_nbA] at hc1
        rw [hcardA, hcard_nbB] at hc2
        have hkk : k * (k - 1) + k = k * k := by rw [← Nat.mul_succ]; congr 1; omega
        have hexp : (k + 1) * (k + 1) + ((k + 1) * k + (t + 1)) =
            k * k + (k * (k - 1) + t) + (4 * k + 2) := by
          have : (k + 1) * (k + 1) + (k + 1) * k + 1 = 2 * (k * k) + 3 * k + 2 := by ring
          omega
        omega
    · -- m = 4k + 1, k >= 1
      have hk : 1 ≤ k := by omega
      have hmk : m = 4 * k + 1 := by omega
      have hlo : 2 * k ^ 2 < n := by
        have h1' : (4 * k) ^ 2 + 4 < 8 * n := by
          have : m - 1 = 4 * k := by omega
          rwa [this] at hm_lower
        nlinarith only [h1']
      have hhi : n ≤ 2 * k ^ 2 + k := by
        have h1' : 8 * n ≤ (4 * k + 1) ^ 2 + 4 := by rwa [hmk] at hm_upper
        nlinarith only [h1']
      set t := n - 2 * k ^ 2
      have ht1 : 1 ≤ t := by omega
      have htk : t ≤ k := by omega
      set A := rect 0 0 k k ∪ rect k 0 1 t
      set B := rect 0 0 k k
      have hdisjA : Disjoint (rect 0 0 k k) (rect k 0 1 t) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [rect, mem_product, mem_Ico] at hp1 hp2; omega
      have hnbA : neighbors (-1) A = rect (-1) (-1) (k + 1) (k + 1) ∪ rect (k - 1) (-1) 2 (t + 1) := by
        simp only [A, neighbors_union, neighbors_neg_rect 0 0 k k hk hk,
          neighbors_neg_rect k 0 1 t (by omega) ht1]
        norm_num
      have hB_sub : B ⊆ neighbors (-1) A := by
        rw [hnbA]; intro p hp
        simp only [B, rect, mem_union, mem_product, mem_Ico] at hp ⊢; omega
      have hnbB : neighbors 1 B = rect 0 0 (k + 1) (k + 1) :=
        neighbors_pos_rect 0 0 k k hk hk
      have hA_sub : A ⊆ neighbors 1 B := by
        rw [hnbB]; intro p hp
        simp only [A, rect, mem_union, mem_product, mem_Ico] at hp ⊢; omega
      have hcard_nbA : (neighbors (-1) A).card = (k + 1) * (k + 1) + (t + 1) := by
        rw [hnbA]
        have hdiff : rect (k - 1) (-1) 2 (t + 1) \ rect (-1) (-1) (k + 1) (k + 1) = rect k (-1) 1 (t + 1) := by
          ext ⟨x, y⟩; simp only [rect, mem_sdiff, mem_product, mem_Ico]; omega
        rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff,
          hdiff, card_rect, card_rect]; ring
      refine ⟨(A, B), ?_, ?_, ?_⟩
      · refine ⟨.inl (0, 0), by simp [Inside, A, rect]; omega, fun x hx => ?_⟩
        have hreach := reach_rect_pair (S := (A, B)) (w1 := k) (h1 := k) (w2 := k) (h2 := k)
          Finset.subset_union_left (Subset.refl _)
          ⟨hk, hk⟩ ⟨hk, hk⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        cases x with
        | inr p => exact hreach (.inr p) hx
        | inl p =>
          rcases mem_union.mp hx with hp1 | hp2
          · exact hreach (.inl p) hp1
          · simp only [rect, mem_product, mem_Ico] at hp2
            have hb_mem : (p.1 - 1, p.2) ∈ B := by simp only [B, rect, mem_product, mem_Ico]; omega
            exact (hreach (.inr (p.1 - 1, p.2)) hb_mem).tail ⟨hb_mem, hx, by simp [Adjacent, Touch]⟩
      · unfold area
        dsimp only
        rw [Finset.card_union_of_disjoint hdisjA, card_rect, card_rect]
        have : k * k = k ^ 2 := by ring
        omega
      · unfold perimeter
        dsimp only
        have hc1 : (neighbors (-1) A \ B).card + B.card = (neighbors (-1) A).card :=
          Finset.card_sdiff_add_card_eq_card hB_sub
        have hc2 : (neighbors 1 B \ A).card + A.card = (neighbors 1 B).card :=
          Finset.card_sdiff_add_card_eq_card hA_sub
        have hcardA : A.card = k * k + t := by
          rw [Finset.card_union_of_disjoint hdisjA, card_rect, card_rect]; ring
        have hcardB : B.card = k * k := card_rect 0 0 k k
        have hcard_nbB : (neighbors 1 B).card = (k + 1) * (k + 1) := by rw [hnbB, card_rect]
        rw [hcardB, hcard_nbA] at hc1
        rw [hcardA, hcard_nbB] at hc2
        have hexp : ((k + 1) * (k + 1) + (t + 1)) + (k + 1) * (k + 1) =
            k * k + (k * k + t) + (4 * k + 3) := by ring
        omega
    · -- m = 4k + 2, k >= 0
      have hmk : m = 4 * k + 2 := by omega
      have hlo : 2 * k ^ 2 + k < n := by
        have h1' : (4 * k + 1) ^ 2 + 4 < 8 * n := by
          have : m - 1 = 4 * k + 1 := by omega
          rwa [this] at hm_lower
        nlinarith only [h1']
      have hhi : n ≤ 2 * k ^ 2 + 2 * k + 1 := by
        have h1' : 8 * n ≤ (4 * k + 2) ^ 2 + 4 := by rwa [hmk] at hm_upper
        nlinarith only [h1']
      set t := n - (2 * k ^ 2 + k)
      have ht1 : 1 ≤ t := by omega
      have htk : t ≤ k + 1 := by omega
      by_cases hk0 : k = 0
      · exfalso; rw [hk0] at hlo hhi; omega
      · have hk : 1 ≤ k := by omega
        set A := rect 0 0 (k + 1) k ∪ rect 0 k t 1
        set B := rect 0 0 k k
        have hdisjA : Disjoint (rect 0 0 (k + 1) k) (rect 0 k t 1) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          simp only [rect, mem_product, mem_Ico] at hp1 hp2; omega
        have hnbA : neighbors (-1) A = rect (-1) (-1) (k + 2) (k + 1) ∪ rect (-1) (k - 1) (t + 1) 2 := by
          simp only [A, neighbors_union, neighbors_neg_rect 0 0 (k + 1) k (by omega) hk,
            neighbors_neg_rect 0 k t 1 ht1 (by omega)]
          norm_num
        have hB_sub : B ⊆ neighbors (-1) A := by
          rw [hnbA]; intro p hp
          simp only [B, rect, mem_union, mem_product, mem_Ico] at hp ⊢; omega
        have hnbB : neighbors 1 B = rect 0 0 (k + 1) (k + 1) :=
          neighbors_pos_rect 0 0 k k hk hk
        have hA_sub : A ⊆ neighbors 1 B := by
          rw [hnbB]; intro p hp
          simp only [A, rect, mem_union, mem_product, mem_Ico] at hp ⊢; omega
        have hcard_nbA : (neighbors (-1) A).card = (k + 2) * (k + 1) + (t + 1) := by
          rw [hnbA]
          have hdiff : rect (-1) (k - 1) (t + 1) 2 \ rect (-1) (-1) (k + 2) (k + 1) = rect (-1) k (t + 1) 1 := by
            ext ⟨x, y⟩; simp only [rect, mem_sdiff, mem_product, mem_Ico]; omega
          rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff,
            hdiff, card_rect, card_rect]; ring
        refine ⟨(A, B), ?_, ?_, ?_⟩
        · refine ⟨.inl (0, 0), by simp [Inside, A, rect]; omega, fun x hx => ?_⟩
          have hreach := reach_rect_pair (S := (A, B)) (w1 := k + 1) (h1 := k) (w2 := k) (h2 := k)
            Finset.subset_union_left (Subset.refl _)
            ⟨by omega, hk⟩ ⟨hk, hk⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          cases x with
          | inr p => exact hreach (.inr p) hx
          | inl p =>
            rcases mem_union.mp hx with hp1 | hp2
            · exact hreach (.inl p) hp1
            · simp only [rect, mem_product, mem_Ico] at hp2
              let bx : ℤ := if p.1 < k then p.1 else k - 1
              have hb_mem : (bx, p.2 - 1) ∈ B := by
                simp only [B, rect, mem_product, mem_Ico, bx]; split_ifs <;> omega
              have hadj : Adjacent (.inr (bx, p.2 - 1)) (.inl p) := by
                simp only [Adjacent, Touch, bx]; split_ifs <;> omega
              exact (hreach (.inr (bx, p.2 - 1)) hb_mem).tail ⟨hb_mem, hx, hadj⟩
        · unfold area
          dsimp only
          rw [Finset.card_union_of_disjoint hdisjA, card_rect, card_rect, card_rect]
          have : (k + 1) * k + 1 * t + k * k = 2 * k ^ 2 + k + t := by ring
          omega
        · unfold perimeter
          dsimp only
          have hc1 : (neighbors (-1) A \ B).card + B.card = (neighbors (-1) A).card :=
            Finset.card_sdiff_add_card_eq_card hB_sub
          have hc2 : (neighbors 1 B \ A).card + A.card = (neighbors 1 B).card :=
            Finset.card_sdiff_add_card_eq_card hA_sub
          have hcardA : A.card = (k + 1) * k + t := by
            rw [Finset.card_union_of_disjoint hdisjA, card_rect, card_rect]; ring
          have hcardB : B.card = k * k := card_rect 0 0 k k
          have hcard_nbB : (neighbors 1 B).card = (k + 1) * (k + 1) := by rw [hnbB, card_rect]
          rw [hcardB, hcard_nbA] at hc1
          rw [hcardA, hcard_nbB] at hc2
          have hexp : ((k + 2) * (k + 1) + (t + 1)) + (k + 1) * (k + 1) =
              k * k + ((k + 1) * k + t) + (4 * k + 4) := by ring
          omega
    · -- m = 4k + 3, k >= 0
      have hmk : m = 4 * k + 3 := by omega
      have hlo : 2 * k ^ 2 + 2 * k + 1 < n := by
        have h1' : (4 * k + 2) ^ 2 + 4 < 8 * n := by
          have : m - 1 = 4 * k + 2 := by omega
          rwa [this] at hm_lower
        nlinarith only [h1']
      have hhi : n ≤ 2 * k ^ 2 + 3 * k + 1 := by
        have h1' : 8 * n ≤ (4 * k + 3) ^ 2 + 4 := by rwa [hmk] at hm_upper
        nlinarith only [h1']
      have hk : 1 ≤ k := by nlinarith only [hlo, hhi]
      set t := n - (2 * k ^ 2 + 2 * k + 1)
      have ht1 : 1 ≤ t := by omega
      have htk : t ≤ k := by omega
      set A := rect 0 0 (k + 1) (k + 1)
      set B := rect 0 0 k k ∪ rect k 0 1 t
      have hdisjB : Disjoint (rect 0 0 k k) (rect k 0 1 t) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [rect, mem_product, mem_Ico] at hp1 hp2; omega
      have hnbA : neighbors (-1) A = rect (-1) (-1) (k + 2) (k + 2) :=
        neighbors_neg_rect 0 0 (k + 1) (k + 1) (by omega) (by omega)
      have hB_sub : B ⊆ neighbors (-1) A := by
        rw [hnbA]; intro p hp
        simp only [B, rect, mem_union, mem_product, mem_Ico] at hp ⊢; omega
      have hnbB : neighbors 1 B = rect 0 0 (k + 1) (k + 1) ∪ rect k 0 2 (t + 1) := by
        simp only [B, neighbors_union, neighbors_pos_rect 0 0 k k hk hk,
          neighbors_pos_rect k 0 1 t (by omega) ht1]
      have hA_sub : A ⊆ neighbors 1 B := by
        rw [hnbB]; intro p hp
        simp only [A, rect, mem_union, mem_product, mem_Ico] at hp ⊢; omega
      have hcard_nbB : (neighbors 1 B).card = (k + 1) * (k + 1) + (t + 1) := by
        rw [hnbB]
        have hdiff : rect k 0 2 (t + 1) \ rect 0 0 (k + 1) (k + 1) = rect (k + 1) 0 1 (t + 1) := by
          ext ⟨x, y⟩; simp only [rect, mem_sdiff, mem_product, mem_Ico]; omega
        rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint disjoint_sdiff,
          hdiff, card_rect, card_rect]; ring
      refine ⟨(A, B), ?_, ?_, ?_⟩
      · refine ⟨.inl (0, 0), by simp [Inside, A, rect], fun x hx => ?_⟩
        have hreach := reach_rect_pair (S := (A, B)) (w1 := k + 1) (h1 := k + 1) (w2 := k) (h2 := k)
          (Subset.refl _) Finset.subset_union_left
          ⟨by omega, hk⟩ ⟨by omega, hk⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        cases x with
        | inl p => exact hreach (.inl p) hx
        | inr p =>
          rcases mem_union.mp hx with hp1 | hp2
          · exact hreach (.inr p) hp1
          · simp only [rect, mem_product, mem_Ico] at hp2
            have ha_mem : p ∈ A := by simp only [A, rect, mem_product, mem_Ico]; omega
            exact (hreach (.inl p) ha_mem).tail ⟨ha_mem, hx, by simp [Adjacent, Touch]⟩
      · unfold area
        dsimp only
        rw [Finset.card_union_of_disjoint hdisjB, card_rect, card_rect, card_rect]
        have : (k + 1) * (k + 1) + (k * k + 1 * t) = 2 * k ^ 2 + 2 * k + 1 + t := by ring
        omega
      · unfold perimeter
        dsimp only
        have hc1 : (neighbors (-1) A \ B).card + B.card = (neighbors (-1) A).card :=
          Finset.card_sdiff_add_card_eq_card hB_sub
        have hc2 : (neighbors 1 B \ A).card + A.card = (neighbors 1 B).card :=
          Finset.card_sdiff_add_card_eq_card hA_sub
        have hcardA : A.card = (k + 1) * (k + 1) := card_rect 0 0 (k + 1) (k + 1)
        have hcardB : B.card = k * k + t := by
          rw [Finset.card_union_of_disjoint hdisjB, card_rect, card_rect]; ring
        have hcard_nbA : (neighbors (-1) A).card = (k + 2) * (k + 2) := by rw [hnbA, card_rect]
        rw [hcardB, hcard_nbA] at hc1
        rw [hcardA, hcard_nbB] at hc2
        have hexp : (k + 2) * (k + 2) + ((k + 1) * (k + 1) + (t + 1)) =
            (k * k + t) + (k + 1) * (k + 1) + (4 * k + 5) := by ring
        omega

end OMA_a261491_c2_Proof

open OMA.S_oeis_a261491_c2 OMA_a261491_c2_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a261491_c2.main := by
  intro n hn
  exact ⟨exists_optimal_region n hn, fun T hP hA => perimeter_lower_bound hn hP hA⟩
