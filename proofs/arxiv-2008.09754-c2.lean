import OMAStatements.S_arxiv_2008_09754_c2

open OMA.S_arxiv_2008_09754_c2

namespace OMA.P_arxiv_2008_09754_c2

open scoped BigOperators

private lemma mem_edges {d : ℕ} {y : Fin d → ℕ} {e : Fin d × ℕ} :
    e ∈ edges y ↔ e.2 < y e.1 := by
  simp only [edges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, j, hj, h⟩; cases h; exact hj
  · intro h; exact ⟨e.1, e.2, h, Prod.eta e⟩

private lemma card_edges {d : ℕ} (y : Fin d → ℕ) : (edges y).card = size y := by
  unfold edges size
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
  · intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun e h1 h2 => by
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm

private lemma sum_ge_triangular : ∀ s : Finset ℕ, (∀ x ∈ s, 1 ≤ x) →
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  intro s
  induction hn : s.card generalizing s with
  | zero => intro _; simp
  | succ k ih =>
    intro hpos
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 1 m := fun x hx =>
      Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' s x hx⟩
    have hm_ge : k + 1 ≤ m := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    have hcard_erase : (s.erase m).card = k := by rw [Finset.card_erase_of_mem hm_mem, hn]; omega
    have hih := ih (s.erase m) hcard_erase (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
    have hsum : ∑ x ∈ s, x = m + ∑ x ∈ s.erase m, x := (Finset.add_sum_erase s id hm_mem).symm
    rw [hsum]; nlinarith

private lemma bijOn_of_mapsTo_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → β}
    (hmaps : Set.MapsTo f (s : Set α) (t : Set β))
    (hinj : Set.InjOn f (s : Set α))
    (hcard : t.card ≤ s.card) :
    Set.BijOn f (s : Set α) (t : Set β) := by
  refine ⟨hmaps, hinj, fun y hy => ?_⟩
  have hsub : s.image f ⊆ t := Finset.image_subset_iff.mpr (fun x hx => hmaps hx)
  have heq : s.image f = t :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj]; exact hcard)
  have hmem : y ∈ s.image f := heq.symm ▸ hy
  rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

private lemma pendant_labels_props {d : ℕ} {y : Fin d → ℕ} {f : Lab d}
    (hy : ∀ i, 1 ≤ y i) (hf : labeling y f) :
    let pend := Finset.univ.image fun i : Fin d => f (i, y i - 1)
    pend.card = d ∧ pend ⊆ colors y f ∧ ∀ c ∈ pend, 1 ≤ c ∧ c ≤ size y := by
  let pend := Finset.univ.image fun i : Fin d => f (i, y i - 1)
  have hmem : ∀ i : Fin d, (i, y i - 1) ∈ edges y := fun i => mem_edges.mpr (by dsimp only; have := hy i; omega)
  have hcard : pend.card = d := by
    rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin]
    intro i _ j _ heq
    have := hf.injOn (hmem i) (hmem j) heq
    exact (Prod.mk.inj this).1
  have hsub : pend ⊆ colors y f := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, y i - 1), hmem i, ?_⟩)
    have := hy i; simp [endpoint, show ¬ (y i - 1 + 1 < y i) by omega]
  have hbnd : ∀ c ∈ pend, 1 ≤ c ∧ c ≤ size y := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    exact Finset.mem_Icc.mp (hf.mapsTo (hmem i))
  exact ⟨hcard, hsub, hbnd⟩

private lemma center_gt_of_mem {d : ℕ} {y : Fin d → ℕ} {f : Lab d}
    (hd : 3 ≤ d) (hy : ∀ i, 1 ≤ y i) (hf : labeling y f)
    {i₀ : Fin d} (h : f (i₀, 0) = size y) : size y < center f := by
  have hmem : ∀ i : Fin d, (i, 0) ∈ edges y := fun i => mem_edges.mpr (by dsimp only; have := hy i; omega)
  let i₁ : Fin d := ⟨if i₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hne : i₁ ≠ i₀ := fun heq => by
    have := congrArg Fin.val heq; dsimp only [i₁] at this; split_ifs at this <;> omega
  have hf1 : 1 ≤ f (i₁, 0) := (Finset.mem_Icc.mp (hf.mapsTo (hmem i₁))).1
  have hsub : ({i₀, i₁} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun i : Fin d => f (i, 0)) hsub
  rw [Finset.sum_pair hne.symm, h] at hsum_le
  dsimp only [center]; omega

private lemma part1_lower {d : ℕ} {y : Fin d → ℕ} (hd : 3 ≤ d) (hy : ∀ i, 1 ≤ y i)
    {f : Lab d} (hf : admissible y f) : d + 1 ≤ (colors y f).card := by
  obtain ⟨hcard, hsub, hbnd⟩ := pendant_labels_props hy hf.1
  let pend := Finset.univ.image fun i : Fin d => f (i, y i - 1)
  have hq_mem : size y ∈ Finset.Icc 1 (size y) := by
    have : 0 < size y := by
      have : 1 ≤ ∑ i : Fin d, y i :=
        (hy ⟨0, by omega⟩).trans (Finset.single_le_sum (fun i _ => Nat.zero_le (y i)) (Finset.mem_univ _))
      exact this
    exact Finset.mem_Icc.mpr ⟨this, le_rfl⟩
  rcases hf.1.surjOn hq_mem with ⟨e₀, he₀, hfe₀⟩
  have he₀' : e₀.2 < y e₀.1 := mem_edges.mp he₀
  have hbig : ∃ c ∈ colors y f, size y < c := by
    by_cases h1 : e₀.2 + 1 < y e₀.1
    · refine ⟨endpoint y f e₀, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩), ?_⟩
      simp only [endpoint, h1, ↓reduceIte, hfe₀]
      have hne' : (e₀.1, e₀.2 + 1) ∈ edges y := mem_edges.mpr h1
      have := (Finset.mem_Icc.mp (hf.1.mapsTo hne')).1; omega
    · by_cases h2 : 0 < e₀.2
      · let e₁ : Fin d × ℕ := (e₀.1, e₀.2 - 1)
        have he₁ : e₁ ∈ edges y := mem_edges.mpr (by dsimp [e₁]; omega)
        refine ⟨endpoint y f e₁, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩), ?_⟩
        simp only [endpoint, show e₁.2 + 1 < y e₁.1 by dsimp [e₁]; omega, ↓reduceIte,
          show (e₁.1, e₁.2 + 1) = e₀ from Prod.ext rfl (by dsimp [e₁]; omega), hfe₀]
        have := (Finset.mem_Icc.mp (hf.1.mapsTo he₁)).1; omega
      · have he0 : e₀ = (e₀.1, 0) := Prod.ext rfl (by omega)
        exact ⟨center f, Finset.mem_insert_self _ _,
          center_gt_of_mem hd hy hf.1 (he0 ▸ hfe₀)⟩
  rcases hbig with ⟨c, hccol, hcgt⟩
  have hnot : c ∉ pend := fun hm => by have := (hbnd c hm).2; omega
  calc d + 1 = pend.card + 1 := by rw [hcard]
    _ = (insert c pend).card := (Finset.card_insert_of_notMem hnot).symm
    _ ≤ (colors y f).card := Finset.card_le_card (Finset.insert_subset hccol hsub)

private lemma part4_upper_legnum {d : ℕ} {y : Fin d → ℕ} (hd : 3 ≤ d) (hy : ∀ i, 2 ≤ y i)
    (hineq : 2 * (2 * size y - 1) < d * (d + 1))
    {f : Lab d} (hf : admissible y f) : d + 2 ≤ (colors y f).card := by
  have hy1 : ∀ i, 1 ≤ y i := fun i => by have := hy i; omega
  obtain ⟨hcard, hsub, hbnd⟩ := pendant_labels_props hy1 hf.1
  let pend := Finset.univ.image fun i : Fin d => f (i, y i - 1)
  have hq_pos : 1 ≤ size y := by
    have : 2 ≤ ∑ i : Fin d, y i :=
      (hy ⟨0, by omega⟩).trans (Finset.single_le_sum (fun i _ => Nat.zero_le (y i)) (Finset.mem_univ _))
    dsimp only [size]; omega
  rcases hf.1.surjOn (Finset.mem_Icc.mpr ⟨hq_pos, le_rfl⟩) with ⟨e₀, he₀, hfe₀⟩
  have he₀' : e₀.2 < y e₀.1 := mem_edges.mp he₀
  have hpair : ∃ c1 c2 : ℕ, c1 ∈ colors y f ∧ c2 ∈ colors y f ∧
      size y < c1 ∧ size y < c2 ∧ c1 ≠ c2 := by
    by_cases h1 : e₀.2 + 1 < y e₀.1
    · let c1 := endpoint y f e₀
      let c2 := if e₀.2 = 0 then center f else endpoint y f (e₀.1, e₀.2 - 1)
      have hc1_mem : c1 ∈ colors y f := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩)
      have hc1_gt : size y < c1 := by
        simp only [c1, endpoint, h1, ↓reduceIte, hfe₀]
        have := (Finset.mem_Icc.mp (hf.1.mapsTo (mem_edges.mpr h1 : (e₀.1, e₀.2 + 1) ∈ edges y))).1
        omega
      have hc2_mem : c2 ∈ colors y f := by
        dsimp only [c2]; split_ifs with hz
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(e₀.1, e₀.2 - 1), mem_edges.mpr (by dsimp; omega), rfl⟩)
      have hc2_gt : size y < c2 := by
        dsimp only [c2]; split_ifs with hz
        · exact center_gt_of_mem hd hy1 hf.1 ((Prod.ext rfl hz : e₀ = (e₀.1, 0)) ▸ hfe₀)
        · have he₁ : (e₀.1, e₀.2 - 1) ∈ edges y := mem_edges.mpr (by dsimp; omega)
          simp only [endpoint, show e₀.2 - 1 + 1 < y e₀.1 by omega, ↓reduceIte,
            show (e₀.1, e₀.2 - 1 + 1) = e₀ from Prod.ext rfl (by omega), hfe₀]
          have := (Finset.mem_Icc.mp (hf.1.mapsTo he₁)).1; omega
      exact ⟨c1, c2, hc1_mem, hc2_mem, hc1_gt, hc2_gt, hf.2 e₀ he₀⟩
    · have he₀_pos : 1 ≤ e₀.2 := by have := hy e₀.1; omega
      let e₁ : Fin d × ℕ := (e₀.1, e₀.2 - 1)
      have he₁ : e₁ ∈ edges y := mem_edges.mpr (by dsimp [e₁]; omega)
      let c1 := endpoint y f e₁
      have hc1_mem : c1 ∈ colors y f := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩)
      have hc1_eq : c1 = f e₁ + size y := by
        simp only [c1, endpoint, show e₁.2 + 1 < y e₁.1 by dsimp [e₁]; omega, ↓reduceIte,
          show (e₁.1, e₁.2 + 1) = e₀ from Prod.ext rfl (by dsimp [e₁]; omega), hfe₀]
      have hf1_bounds := Finset.mem_Icc.mp (hf.1.mapsTo he₁)
      have hf1_ne : f e₁ ≠ size y := fun heq => by
        have := hf.1.injOn he₁ he₀ (heq.trans hfe₀.symm)
        have := congrArg Prod.snd this; dsimp [e₁] at this; omega
      have hcore_lb : d * (d + 1) ≤ 2 * center f := by
        let coreLabels := Finset.univ.image fun i : Fin d => f (i, 0)
        have hinj_core : Set.InjOn (fun i : Fin d => f (i, 0)) ((Finset.univ : Finset (Fin d)) : Set (Fin d)) := by
          intro i _ j _ heq
          have hi : (i, 0) ∈ edges y := mem_edges.mpr (by dsimp only; have := hy i; omega)
          have hj : (j, 0) ∈ edges y := mem_edges.mpr (by dsimp only; have := hy j; omega)
          exact (Prod.mk.inj (hf.1.injOn hi hj heq)).1
        have hc_card : coreLabels.card = d := by
          rw [Finset.card_image_of_injOn hinj_core, Finset.card_univ, Fintype.card_fin]
        have hsum_eq : ∑ x ∈ coreLabels, x = center f := by
          rw [Finset.sum_image hinj_core]; rfl
        have hpos : ∀ x ∈ coreLabels, 1 ≤ x := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact (Finset.mem_Icc.mp (hf.1.mapsTo (mem_edges.mpr (by dsimp only; have := hy i; omega) : (i, 0) ∈ edges y))).1
        have htri := sum_ge_triangular coreLabels hpos
        rwa [hc_card, hsum_eq] at htri
      have hc2_gt : 2 * size y - 1 < center f := by omega
      exact ⟨c1, center f, hc1_mem, Finset.mem_insert_self _ _, by omega, by omega, by omega⟩
  rcases hpair with ⟨c1, c2, hc1m, hc2m, hc1g, hc2g, hne⟩
  have hn1 : c1 ∉ pend := fun hm => by have := (hbnd c1 hm).2; omega
  have hn2 : c2 ∉ pend := fun hm => by have := (hbnd c2 hm).2; omega
  have hn12 : c1 ∉ insert c2 pend := by simp [hne, hn1]
  calc d + 2 = (insert c1 (insert c2 pend)).card := by
          rw [Finset.card_insert_of_notMem hn12, Finset.card_insert_of_notMem hn2, hcard]
    _ ≤ (colors y f).card :=
          Finset.card_le_card (Finset.insert_subset hc1m (Finset.insert_subset hc2m hsub))

/-! ### Zig-zag bijection `zz M : range M → Icc 1 M` -/

private def zz (M k : ℕ) : ℕ := if k % 2 = 0 then M - k / 2 else k / 2 + 1

private lemma zz_mem {M k : ℕ} (hk : k < M) : zz M k ∈ Finset.Icc 1 M := by
  simp only [zz, Finset.mem_Icc]; split_ifs <;> omega

private lemma zz_inj {M : ℕ} : Set.InjOn (zz M) (Finset.range M : Set ℕ) := by
  intro a ha b hb heq
  have ha' : a < M := Finset.mem_range.mp ha
  have hb' : b < M := Finset.mem_range.mp hb
  simp only [zz] at heq
  split_ifs at heq <;> omega

private lemma zz_sum_succ {M k : ℕ} (hk : k + 1 < M) :
    zz M k + zz M (k + 1) = if k % 2 = 0 then M + 1 else M := by
  simp only [zz]; split_ifs <;> omega

private lemma zz_le_sub_one {M k : ℕ} (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hk2 : k < M) :
    zz M k ≤ M - 1 := by
  simp only [zz]; split_ifs <;> omega

private lemma prefixSum_lt {d : ℕ} (w : Fin d → ℕ) (i : Fin d) (j : ℕ) (hj : j < w i) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin d => t.1 < i.1), w t) + j < ∑ t : Fin d, w t := by
  have hsplit : ∑ t : Fin d, w t =
      (∑ t ∈ Finset.univ.filter (fun t : Fin d => t.1 < i.1), w t) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin d => ¬ t.1 < i.1), w t := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hi_mem : i ∈ Finset.univ.filter (fun t : Fin d => ¬ t.1 < i.1) := by simp
  have hle : w i ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin d => ¬ t.1 < i.1), w t :=
    Finset.single_le_sum (fun t _ => Nat.zero_le (w t)) hi_mem
  omega

private lemma prefixSum_disj {d : ℕ} (w : Fin d → ℕ) {i1 i2 : Fin d} (hlt : i1.1 < i2.1) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin d => t.1 < i1.1), w t) + w i1 ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin d => t.1 < i2.1), w t := by
  have hsub : insert i1 (Finset.univ.filter (fun t : Fin d => t.1 < i1.1)) ⊆
      Finset.univ.filter (fun t : Fin d => t.1 < i2.1) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · simpa using hlt
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; omega
  have hle := Finset.sum_le_sum_of_subset (f := w) hsub
  rw [Finset.sum_insert (by simp)] at hle
  omega

private lemma part3_leglen1 {d : ℕ} {y : Fin d → ℕ} (hd : 3 ≤ d) (hy : ∀ i, 1 ≤ y i)
    (h1 : ∃ i, y i = 1) : ∃ f, admissible y f ∧ (colors y f).card = d + 1 := by
  let L : Finset (Fin d) := Finset.univ.filter fun i => 2 ≤ y i
  let S : Finset (Fin d) := Finset.univ.filter fun i => y i = 1
  have hLS_disj : Disjoint L S := Finset.disjoint_left.mpr fun i hL hS => by
    have := (Finset.mem_filter.mp hL).2; have := (Finset.mem_filter.mp hS).2; omega
  have hLS_union : L ∪ S = Finset.univ := by
    ext i; simp only [Finset.mem_union, L, S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hy i; omega
  have hSne : 1 ≤ S.card := by
    rcases h1 with ⟨i, hi⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let r : ℕ := L.card
  let t : ℕ := S.card
  have hrt : r + t = d := by
    rw [← Finset.card_union_of_disjoint hLS_disj, hLS_union, Finset.card_univ, Fintype.card_fin]
  -- Enumerate L as 0..r-1 and S as r..d-1
  let eL : Fin r ≃ ↥L := L.equivFin.symm
  let eS : Fin t ≃ ↥S := S.equivFin.symm
  let σ : Fin d ≃ Fin d :=
    { toFun := fun k =>
        if hk : k.1 < r then (eL ⟨k.1, hk⟩).1
        else (eS ⟨k.1 - r, by omega⟩).1
      invFun := fun i =>
        if hi : i ∈ L then ⟨(eL.symm ⟨i, hi⟩).1, by have := (eL.symm ⟨i, hi⟩).2; omega⟩
        else
          have hiS : i ∈ S := by
            have : i ∈ L ∪ S := by rw [hLS_union]; exact Finset.mem_univ i
            exact (Finset.mem_union.mp this).resolve_left hi
          ⟨r + (eS.symm ⟨i, hiS⟩).1, by have := (eS.symm ⟨i, hiS⟩).2; omega⟩
      left_inv := fun k => by
        ext; dsimp only
        by_cases hk : k.1 < r
        · simp [hk, (eL ⟨k.1, hk⟩).2]
        · have hnotL : (eS ⟨k.1 - r, by omega⟩).1 ∉ L :=
            Finset.disjoint_right.mp hLS_disj (eS ⟨k.1 - r, by omega⟩).2
          simp only [hk, ↓reduceDIte, hnotL, Subtype.coe_eta, Equiv.symm_apply_apply]; omega
      right_inv := fun i => by
        dsimp only
        by_cases hi : i ∈ L
        · simp [hi, (eL.symm ⟨i, hi⟩).2]
        · rw [dif_neg hi]
          have hiS : i ∈ S :=
            (Finset.mem_union.mp (by rw [hLS_union]; exact Finset.mem_univ i)).resolve_left hi
          rw [dif_neg (show ¬ (r + (eS.symm ⟨i, hiS⟩).1 < r) by omega)]
          have hsub : (⟨r + (eS.symm ⟨i, hiS⟩).1 - r, by have := (eS.symm ⟨i, hiS⟩).2; omega⟩ : Fin t) =
              eS.symm ⟨i, hiS⟩ := Fin.ext (by dsimp only; omega)
          rw [hsub, Equiv.apply_symm_apply] }
  have hσ_L : ∀ k : Fin d, k.1 < r → 2 ≤ y (σ k) := fun k hk => by
    simp only [σ, Equiv.coe_fn_mk, hk, ↓reduceDIte]
    exact (Finset.mem_filter.mp (eL ⟨k.1, hk⟩).2).2
  have hσ_S : ∀ k : Fin d, r ≤ k.1 → y (σ k) = 1 := fun k hk => by
    simp only [σ, Equiv.coe_fn_mk, show ¬ k.1 < r by omega, ↓reduceDIte]
    exact (Finset.mem_filter.mp (eS ⟨k.1 - r, by omega⟩).2).2
  let w : Fin d → ℕ := fun k => if k.1 < r then y (σ k) else 0
  let P : Fin d → ℕ := fun k => ∑ s ∈ Finset.univ.filter (fun s : Fin d => s.1 < k.1), w s
  let M : ℕ := ∑ s : Fin d, w s
  have hMq : M + t = size y := by
    have hsum_σ : size y = ∑ k : Fin d, y (σ k) := by
      rw [size, ← σ.sum_comp y]
    rw [hsum_σ]
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun k : Fin d => k.1 < r) (f := fun k => y (σ k))).symm
    rw [hpart]
    congr 1
    · dsimp only [M, w]; rw [Finset.sum_filter]
    · have hS_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k.1 < r), y (σ k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k.1 < r), 1 :=
        Finset.sum_congr rfl fun k hk => hσ_S k (by have := (Finset.mem_filter.mp hk).2; omega)
      rw [hS_eq, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard_eq : (Finset.univ.filter fun k : Fin d => ¬ k.1 < r).card = t := by
        have hbij : (Finset.univ.filter fun k : Fin d => ¬ k.1 < r).card = S.card :=
          Finset.card_bij (fun k _ => σ k)
            (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_S k (by have := (Finset.mem_filter.mp hk).2; omega)⟩)
            (fun _ _ _ _ h => σ.injective h)
            (fun i hi => ⟨σ.symm i, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hlt
              have := hσ_L (σ.symm i) hlt; rw [Equiv.apply_symm_apply] at this
              have := (Finset.mem_filter.mp hi).2; omega, Equiv.apply_symm_apply σ i⟩)
        exact hbij
      exact hcard_eq.symm
  let idx : Fin d × ℕ → ℕ := fun e =>
    let k := σ.symm e.1
    if k.1 < r then P k + (y e.1 - 1 - e.2) else M + (k.1 - r)
  let f : Lab d := fun e =>
    let k := σ.symm e.1
    if k.1 < r then zz M (P k + (y e.1 - 1 - e.2)) else M + 1 + (k.1 - r)
  have hf_def : ∀ e : Fin d × ℕ, f e =
      if (σ.symm e.1).1 < r then zz M (P (σ.symm e.1) + (y e.1 - 1 - e.2))
      else M + 1 + ((σ.symm e.1).1 - r) := fun _ => rfl
  have hbij : labeling y f := by
    have hmaps : Set.MapsTo f (edges y : Set (Fin d × ℕ)) (Finset.Icc 1 (size y) : Set ℕ) := by
      intro e he
      have he' : e.2 < y e.1 := mem_edges.mp he
      rw [hf_def]
      set k := σ.symm e.1
      by_cases hk : k.1 < r
      · rw [if_pos hk]
        have hlt : P k + (y e.1 - 1 - e.2) < M :=
          prefixSum_lt w k (y e.1 - 1 - e.2) (by dsimp [w]; rw [if_pos hk, Equiv.apply_symm_apply]; omega)
        have hm := Finset.mem_Icc.mp (zz_mem hlt)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩)
      · rw [if_neg hk]
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hinj : Set.InjOn f (edges y : Set (Fin d × ℕ)) := by
      intro e1 he1 e2 he2 heq
      have h1' : e1.2 < y e1.1 := mem_edges.mp he1
      have h2' : e2.2 < y e2.1 := mem_edges.mp he2
      rw [hf_def, hf_def] at heq
      set k1 := σ.symm e1.1
      set k2 := σ.symm e2.1
      by_cases hk1 : k1.1 < r <;> by_cases hk2 : k2.1 < r
      · rw [if_pos hk1, if_pos hk2] at heq
        have hlt1 : P k1 + (y e1.1 - 1 - e1.2) < M :=
          prefixSum_lt w k1 _ (by dsimp [w]; rw [if_pos hk1, Equiv.apply_symm_apply]; omega)
        have hlt2 : P k2 + (y e2.1 - 1 - e2.2) < M :=
          prefixSum_lt w k2 _ (by dsimp [w]; rw [if_pos hk2, Equiv.apply_symm_apply]; omega)
        have hieq := zz_inj (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr hlt2) heq
        have hk_eq : k1 = k2 := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hd : P k1 + w k1 ≤ P k2 := prefixSum_disj w hlt
            have hw1 : w k1 = y e1.1 := by dsimp [w]; rw [if_pos hk1, Equiv.apply_symm_apply]
            omega
          · have hd : P k2 + w k2 ≤ P k1 := prefixSum_disj w hgt
            have hw2 : w k2 = y e2.1 := by dsimp [w]; rw [if_pos hk2, Equiv.apply_symm_apply]
            omega
        have he1_eq : e1.1 = e2.1 := σ.symm.injective hk_eq
        refine Prod.ext he1_eq ?_
        have hPk : P k1 = P k2 := congrArg P hk_eq
        rw [hPk, he1_eq] at hieq; rw [he1_eq] at h1'; omega
      · rw [if_pos hk1, if_neg hk2] at heq
        have hlt1 : P k1 + (y e1.1 - 1 - e1.2) < M :=
          prefixSum_lt w k1 _ (by dsimp [w]; rw [if_pos hk1, Equiv.apply_symm_apply]; omega)
        have := (Finset.mem_Icc.mp (zz_mem hlt1)).2; omega
      · rw [if_neg hk1, if_pos hk2] at heq
        have hlt2 : P k2 + (y e2.1 - 1 - e2.2) < M :=
          prefixSum_lt w k2 _ (by dsimp [w]; rw [if_pos hk2, Equiv.apply_symm_apply]; omega)
        have := (Finset.mem_Icc.mp (zz_mem hlt2)).2; omega
      · rw [if_neg hk1, if_neg hk2] at heq
        have hk_eq : k1 = k2 := Fin.ext (by omega)
        have he1_eq : e1.1 = e2.1 := σ.symm.injective hk_eq
        have hy1_eq : y e1.1 = 1 := by
          have := hσ_S k1 (by omega); rwa [Equiv.apply_symm_apply] at this
        have hy2_eq : y e2.1 = 1 := by
          have := hσ_S k2 (by omega); rwa [Equiv.apply_symm_apply] at this
        exact Prod.ext he1_eq (by omega)
    exact bijOn_of_mapsTo_injOn hmaps hinj (by rw [card_edges, Nat.card_Icc]; omega)
  have hcenter_gt : size y < center f := by
    let lastK : Fin d := ⟨d - 1, by omega⟩
    have hlast_ge : r ≤ lastK.1 := by dsimp [lastK]; omega
    have hlast_val : f (σ lastK, 0) = size y := by
      dsimp only [f]
      rw [Equiv.symm_apply_apply, if_neg (by omega : ¬ lastK.1 < r)]
      dsimp only [lastK]; omega
    exact center_gt_of_mem hd hy hbij hlast_val
  have hdeg2 : ∀ e ∈ edges y, e.2 + 1 < y e.1 →
      endpoint y f e = M ∨ endpoint y f e = M + 1 := by
    intro e he hlt
    set k := σ.symm e.1 with hk_def
    have hk : k.1 < r := by
      by_contra hge
      have := hσ_S k (by omega); rw [Equiv.apply_symm_apply] at this; omega
    simp only [endpoint, hlt, ↓reduceIte, hf_def, ← hk_def, if_pos hk]
    have hsum_k : (y e.1 - 1 - (e.2 + 1)) + 1 = y e.1 - 1 - e.2 := by omega
    have hidx_lt : P k + (y e.1 - 1 - (e.2 + 1)) + 1 < M := by
      rw [add_assoc, hsum_k]
      exact prefixSum_lt w k _ (by dsimp [w]; rw [if_pos hk, Equiv.apply_symm_apply]; omega)
    have hs := zz_sum_succ hidx_lt
    rw [add_assoc, hsum_k, add_comm] at hs
    rw [hs]; split_ifs <;> simp
  have hadm : admissible y f := by
    refine ⟨hbij, fun e he => ?_⟩
    have he' : e.2 < y e.1 := mem_edges.mp he
    by_cases hlt : e.2 + 1 < y e.1
    · have h1 := hdeg2 e he hlt
      by_cases hz : e.2 = 0
      · rw [if_pos hz]; rcases h1 with h1 | h1 <;> omega
      · rw [if_neg hz]
        set k := σ.symm e.1 with hk_def
        have hk : k.1 < r := by
          by_contra hge
          have := hσ_S k (by omega); rw [Equiv.apply_symm_apply] at this; omega
        have hlt1 : P k + (y e.1 - 1 - (e.2 + 1)) + 1 < M := by
          have : (y e.1 - 1 - (e.2 + 1)) + 1 = y e.1 - 1 - e.2 := by omega
          rw [add_assoc, this]
          exact prefixSum_lt w k _ (by dsimp [w]; rw [if_pos hk, Equiv.apply_symm_apply]; omega)
        have hlt2 : P k + (y e.1 - 1 - e.2) + 1 < M := by
          have : (y e.1 - 1 - e.2) + 1 = y e.1 - 1 - (e.2 - 1) := by omega
          rw [add_assoc, this]
          exact prefixSum_lt w k _ (by dsimp [w]; rw [if_pos hk, Equiv.apply_symm_apply]; omega)
        have hs1 := zz_sum_succ hlt1
        have hs2 := zz_sum_succ hlt2
        have hE1 : endpoint y f e = zz M (P k + (y e.1 - 1 - (e.2 + 1))) + zz M (P k + (y e.1 - 1 - (e.2 + 1)) + 1) := by
          simp only [endpoint, hlt, ↓reduceIte, hf_def, ← hk_def, if_pos hk]
          rw [add_assoc, show (y e.1 - 1 - (e.2 + 1)) + 1 = y e.1 - 1 - e.2 by omega, add_comm]
        have hE2 : endpoint y f (e.1, e.2 - 1) = zz M (P k + (y e.1 - 1 - e.2)) + zz M (P k + (y e.1 - 1 - e.2) + 1) := by
          simp only [endpoint, show e.2 - 1 + 1 < y e.1 by omega, ↓reduceIte, hf_def, ← hk_def, if_pos hk]
          rw [show e.2 - 1 + 1 = e.2 by omega, add_assoc,
            show (y e.1 - 1 - e.2) + 1 = y e.1 - 1 - (e.2 - 1) by omega, add_comm]
        rw [hE1, hE2, hs1, hs2]
        have hpar : (P k + (y e.1 - 1 - (e.2 + 1))) + 1 = P k + (y e.1 - 1 - e.2) := by omega
        split_ifs <;> omega
    · -- pendant edge
      have hend : endpoint y f e = f e := by simp [endpoint, hlt]
      rw [hend]
      set k := σ.symm e.1 with hk_def
      by_cases hk : k.1 < r
      · have hpos : 0 < e.2 := by have := hσ_L k hk; rw [Equiv.apply_symm_apply] at this; omega
        rw [if_neg (by omega)]
        have hprev_lt : e.2 - 1 + 1 < y e.1 := by omega
        have hprev_val := hdeg2 (e.1, e.2 - 1) (mem_edges.mpr (by dsimp only; omega)) hprev_lt
        have hPk_eq : y e.1 - 1 - e.2 = 0 := by omega
        have hf_eq : f e = zz M (P k) := by rw [hf_def, ← hk_def, if_pos hk, hPk_eq, add_zero]
        by_cases hk0 : k.1 = 0
        · have hP0 : P k = 0 := by
            dsimp only [P]; refine Finset.sum_eq_zero fun s hs => ?_
            have := (Finset.mem_filter.mp hs).2; omega
          have he_prev : endpoint y f (e.1, e.2 - 1) = M + 1 := by
            simp only [endpoint, hprev_lt, ↓reduceIte, hf_def, ← hk_def, if_pos hk,
              show e.2 - 1 + 1 = e.2 by omega, hPk_eq, add_zero, hP0,
              show y e.1 - 1 - (e.2 - 1) = 1 by omega]
            have hM2 : 2 ≤ M := by
              have := hσ_L k hk; rw [Equiv.apply_symm_apply] at this
              have := prefixSum_lt w k 1 (by dsimp [w]; rw [if_pos hk, Equiv.apply_symm_apply]; omega)
              omega
            have := zz_sum_succ (M := M) (k := 0) (by omega)
            rw [add_comm] at this; simpa [he'] using this
          rw [hf_eq, hP0, he_prev]; simp [zz]
        · have hM2 : 2 ≤ M := by
            have := hσ_L k hk; rw [Equiv.apply_symm_apply] at this
            have := prefixSum_lt w k 1 (by dsimp [w]; rw [if_pos hk, Equiv.apply_symm_apply]; omega)
            omega
          have hP_ge2 : 2 ≤ P k := by
            have h0lt : (⟨0, by omega⟩ : Fin d).1 < k.1 := by dsimp only; omega
            have hd0 : P ⟨0, by omega⟩ + w ⟨0, by omega⟩ ≤ P k := prefixSum_disj w h0lt
            have hw0 : 2 ≤ w ⟨0, by omega⟩ := by
              dsimp [w]; rw [if_pos (by omega : 0 < r)]; exact hσ_L ⟨0, by omega⟩ (by omega)
            omega
          have hP_lt : P k < M := prefixSum_lt w k 0 (by dsimp [w]; rw [if_pos hk, Equiv.apply_symm_apply]; omega)
          have hfle : f e ≤ M - 1 := hf_eq ▸ zz_le_sub_one hM2 (by omega) hP_lt
          rcases hprev_val with hp | hp <;> omega
      · have hy1_eq : y e.1 = 1 := by
          have := hσ_S k (by omega); rw [Equiv.apply_symm_apply] at this; exact this
        rw [if_pos (by omega)]
        have := (Finset.mem_Icc.mp (hbij.mapsTo he)).2
        omega
  -- Upper bound on colors: colors ⊆ insert (center f) pend (when r ≥ 1, or r = 0!)
  obtain ⟨hcard_p, _, _⟩ := pendant_labels_props hy hbij
  let pend := Finset.univ.image fun i : Fin d => f (i, y i - 1)
  have hcol_sub : colors y f ⊆ insert (center f) pend := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_image.mp hc' with ⟨e, he, rfl⟩
      by_cases hlt : e.2 + 1 < y e.1
      · have hM_in : M ∈ pend := by
          have hr_pos : 0 < r := by
            let k := σ.symm e.1
            by_contra h0; push Not at h0
            have := hσ_S k (by omega); rw [Equiv.apply_symm_apply] at this; omega
          let k0 : Fin d := ⟨0, by omega⟩
          have hk0 : k0.1 < r := hr_pos
          have hy0 : 2 ≤ y (σ k0) := hσ_L k0 hk0
          have hP0 : P k0 = 0 := by
            dsimp only [P]; refine Finset.sum_eq_zero fun s hs => ?_
            have := (Finset.mem_filter.mp hs).2; dsimp [k0] at this; omega
          refine Finset.mem_image.mpr ⟨σ k0, Finset.mem_univ _, ?_⟩
          simp [f, hk0, hP0, zz]
        have hM1_in : M + 1 ∈ pend := by
          let kr : Fin d := ⟨r, by
            by_contra hge
            have hS0 : t = 0 := by omega
            omega⟩
          refine Finset.mem_image.mpr ⟨σ kr, Finset.mem_univ _, ?_⟩
          simp [f, kr, show ¬ kr.1 < r by dsimp [kr]; omega]
        rcases hdeg2 e he hlt with h | h
        · exact Finset.mem_insert_of_mem (h ▸ hM_in)
        · exact Finset.mem_insert_of_mem (h ▸ hM1_in)
      · have he' : e.2 = y e.1 - 1 := by have := mem_edges.mp he; omega
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, ?_⟩)
        rw [show endpoint y f e = f e by simp [endpoint, hlt], show e = (e.1, y e.1 - 1) from Prod.ext rfl he']
  have hle : (colors y f).card ≤ d + 1 := by
    calc (colors y f).card ≤ (insert (center f) pend).card := Finset.card_le_card hcol_sub
      _ ≤ pend.card + 1 := Finset.card_insert_le _ _
      _ = d + 1 := by rw [hcard_p]
  exact ⟨f, hadm, le_antisymm hle (part1_lower hd hy hadm)⟩

private lemma part2_upper {d : ℕ} {y : Fin d → ℕ} (hd : 3 ≤ d) (hy : ∀ i, 1 ≤ y i) :
    ∃ f, admissible y f ∧ (colors y f).card ≤ d + 2 := by
  by_cases h1 : ∃ i, y i = 1
  · rcases part3_leglen1 hd hy h1 with ⟨f, hadm, hcard⟩
    exact ⟨f, hadm, by omega⟩
  push Not at h1
  have hy2 : ∀ i, 2 ≤ y i := fun i => by have := hy i; have := h1 i; omega
  -- Swap an odd-length leg into position 0 if any exists
  let σ : Fin d ≃ Fin d :=
    if hodd : ∃ i : Fin d, y i % 2 = 1 then
      Equiv.swap ⟨0, by omega⟩ hodd.choose
    else Equiv.refl (Fin d)
  have hσ_odd : ∀ i : Fin d, y (σ i) % 2 = 1 → y (σ ⟨0, by omega⟩) % 2 = 1 := by
    intro i hi
    by_cases hodd : ∃ j : Fin d, y j % 2 = 1
    · simp only [σ, hodd, ↓reduceDIte, Equiv.swap_apply_left]; exact hodd.choose_spec
    · push Not at hodd; exfalso; have := hodd (σ i); omega
  let w : Fin d → ℕ := fun k => y (σ k)
  let P : Fin d → ℕ := fun k => ∑ s ∈ Finset.univ.filter (fun s : Fin d => s.1 < k.1), w s
  let q : ℕ := size y
  have hq_eq : ∑ k : Fin d, w k = q := σ.sum_comp y
  have hq_ge6 : 6 ≤ q := by
    rw [← hq_eq]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun k _ => show 2 ≤ w k from hy2 (σ k))
    have hle : d * 2 ≤ ∑ k : Fin d, w k := by simpa [Finset.card_univ, Fintype.card_fin] using this
    omega
  let rev : Fin d → Bool := fun k => if k.1 = 0 then true else if P k % 2 = 0 then false else true
  let pos : Fin d × ℕ → ℕ := fun e =>
    let k := σ.symm e.1
    if rev k then P k + (y e.1 - 1 - e.2) else P k + e.2
  let f : Lab d := fun e => zz q (pos e)
  have hpos_lt : ∀ e ∈ edges y, pos e < q := by
    intro e he
    have he' : e.2 < y e.1 := mem_edges.mp he
    let k := σ.symm e.1
    dsimp only [pos]
    rw [← hq_eq]
    split_ifs <;> exact prefixSum_lt w k _ (by dsimp [w]; rw [Equiv.apply_symm_apply]; omega)
  have hbij : labeling y f := by
    have hmaps : Set.MapsTo f (edges y : Set (Fin d × ℕ)) (Finset.Icc 1 q : Set ℕ) :=
      fun e he => Finset.mem_coe.mpr (zz_mem (hpos_lt e he))
    have hinj : Set.InjOn f (edges y : Set (Fin d × ℕ)) := by
      intro e1 he1 e2 he2 heq
      have h1' : e1.2 < y e1.1 := mem_edges.mp he1
      have h2' : e2.2 < y e2.1 := mem_edges.mp he2
      have hpeq := zz_inj (Finset.mem_range.mpr (hpos_lt e1 he1)) (Finset.mem_range.mpr (hpos_lt e2 he2)) heq
      set k1 := σ.symm e1.1 with hk1_def
      set k2 := σ.symm e2.1 with hk2_def
      have hlo1 : P k1 ≤ pos e1 := by dsimp [pos]; rw [← hk1_def]; split_ifs <;> omega
      have hhi1 : pos e1 < P k1 + w k1 := by
        dsimp [pos, w]; rw [← hk1_def, Equiv.apply_symm_apply]; split_ifs <;> omega
      have hlo2 : P k2 ≤ pos e2 := by dsimp [pos]; rw [← hk2_def]; split_ifs <;> omega
      have hhi2 : pos e2 < P k2 + w k2 := by
        dsimp [pos, w]; rw [← hk2_def, Equiv.apply_symm_apply]; split_ifs <;> omega
      have hk_eq : k1 = k2 := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hd1 : P k1 + w k1 ≤ P k2 := prefixSum_disj w hlt; omega
        · have hd2 : P k2 + w k2 ≤ P k1 := prefixSum_disj w hgt; omega
      have he1_eq : e1.1 = e2.1 := σ.symm.injective hk_eq
      refine Prod.ext he1_eq ?_
      dsimp only [pos] at hpeq
      rw [← hk1_def, ← hk2_def, hk_eq, he1_eq] at hpeq; rw [he1_eq] at h1'
      split_ifs at hpeq <;> omega
    exact bijOn_of_mapsTo_injOn hmaps hinj (by rw [card_edges, Nat.card_Icc]; omega)
  -- Core label strictly exceeds q + 1
  have hcenter_gt : q + 1 < center f := by
    let k0 : Fin d := ⟨0, by omega⟩
    let k1 : Fin d := ⟨1, by omega⟩
    let k2 : Fin d := ⟨2, by omega⟩
    have hP0 : P k0 = 0 := by
      dsimp only [P]; refine Finset.sum_eq_zero fun s hs => ?_
      have := (Finset.mem_filter.mp hs).2; dsimp [k0] at this; omega
    have hP1 : P k1 = w k0 := by
      dsimp only [P]
      have hf : Finset.univ.filter (fun s : Fin d => s.1 < 1) = {k0} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, k0]; omega
      rw [hf, Finset.sum_singleton]
    have hP2 : P k2 = w k0 + w k1 := by
      dsimp only [P]
      have hf : Finset.univ.filter (fun s : Fin d => s.1 < 2) = {k0, k1} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, k0, k1]; omega
      rw [hf, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega)]
    have hw0 : 2 ≤ w k0 := hy2 (σ k0)
    have hw1 : 2 ≤ w k1 := hy2 (σ k1)
    have hw2 : 2 ≤ w k2 := hy2 (σ k2)
    have hP2_le : P k2 + w k2 ≤ q := by
      rw [← hq_eq]
      have hsub : Finset.univ.filter (fun s : Fin d => s.1 < 2) ∪ {k2} ⊆ Finset.univ := Finset.subset_univ _
      have hdisj : Disjoint (Finset.univ.filter (fun s : Fin d => s.1 < 2)) {k2} := by simp [k2]
      have := Finset.sum_le_sum_of_subset (f := w) hsub
      rw [Finset.sum_union hdisj, Finset.sum_singleton] at this; exact this
    have hpair_ge : ∀ a b : Fin d, a ≠ b →
        pos (σ a, 0) % 2 = 0 → pos (σ b, 0) % 2 = 0 →
        pos (σ a, 0) + pos (σ b, 0) + 6 ≤ 2 * q → q + 1 < center f := by
      intro a b hab ha hb hsum
      have h1 : f (σ a, 0) = q - pos (σ a, 0) / 2 := by simp [f, zz, ha]
      have h2 : f (σ b, 0) = q - pos (σ b, 0) / 2 := by simp [f, zz, hb]
      have hle : f (σ a, 0) + f (σ b, 0) ≤ center f := by
        have hsub : ({σ a, σ b} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset (f := fun i : Fin d => f (i, 0)) hsub
        rwa [Finset.sum_pair (fun h => hab (σ.injective h))] at this
      have ha_lt := hpos_lt (σ a, 0) (mem_edges.mpr (by dsimp only; have := hy (σ a); omega))
      have hb_lt := hpos_lt (σ b, 0) (mem_edges.mpr (by dsimp only; have := hy (σ b); omega))
      rw [h1, h2] at hle; omega
    by_cases hp0 : w k0 % 2 = 0
    · have hp1 : w k1 % 2 = 0 := by
        by_contra h; push Not at h
        have := hσ_odd k1 (by dsimp [w] at h; omega); dsimp [w, k0] at hp0; omega
      have hpos1 : pos (σ k1, 0) = P k1 := by
        simp [pos, rev, k1, show ¬ k1.1 = 0 by dsimp [k1]; omega, hP1, hp0]
      have hpos2 : pos (σ k2, 0) = P k2 := by
        simp [pos, rev, k2, show ¬ k2.1 = 0 by dsimp [k2]; omega, hP2, show (w k0 + w k1) % 2 = 0 by omega]
      exact hpair_ge k1 k2 (by intro h; have := congrArg Fin.val h; dsimp [k1, k2] at this; omega)
        (by rw [hpos1, hP1]; exact hp0)
        (by rw [hpos2, hP2]; omega)
        (by rw [hpos1, hpos2, hP1, hP2]; omega)
    · have hp0' : w k0 % 2 = 1 := by omega
      have hpos0 : pos (σ k0, 0) = w k0 - 1 := by simp [pos, rev, k0, hP0, w]
      by_cases hp1 : w k1 % 2 = 0
      · have hpos1 : pos (σ k1, 0) = P k1 + (w k1 - 1) := by
          simp [pos, rev, k1, show ¬ k1.1 = 0 by dsimp [k1]; omega, hP1, hp0', w]
        exact hpair_ge k0 k1 (by intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega)
          (by rw [hpos0]; omega)
          (by rw [hpos1, hP1]; omega)
          (by rw [hpos0, hpos1, hP1]; omega)
      · have hpos2 : pos (σ k2, 0) = P k2 := by
          simp [pos, rev, k2, show ¬ k2.1 = 0 by dsimp [k2]; omega, hP2, show (w k0 + w k1) % 2 = 0 by omega]
        exact hpair_ge k0 k2 (by intro h; have := congrArg Fin.val h; dsimp [k0, k2] at this; omega)
          (by rw [hpos0]; omega)
          (by rw [hpos2, hP2]; omega)
          (by rw [hpos0, hpos2, hP2]; omega)
  have hpos_step : ∀ (e : Fin d × ℕ), e.2 + 1 < y e.1 →
      (pos e + 1 = pos (e.1, e.2 + 1) ∧ ¬ rev (σ.symm e.1)) ∨
      (pos (e.1, e.2 + 1) + 1 = pos e ∧ rev (σ.symm e.1) = true) := by
    intro e hlt
    dsimp only [pos]
    cases hrev : rev (σ.symm e.1)
    · left; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, by simp⟩
    · right; simp only [↓reduceIte]; exact ⟨by omega, trivial⟩
  have hdeg2 : ∀ e ∈ edges y, e.2 + 1 < y e.1 → endpoint y f e = q ∨ endpoint y f e = q + 1 := by
    intro e he hlt
    have h1 := hpos_lt e he
    have h2 := hpos_lt (e.1, e.2 + 1) (mem_edges.mpr hlt)
    simp only [endpoint, hlt, ↓reduceIte, f]
    rcases hpos_step e hlt with ⟨hs, _⟩ | ⟨hs, _⟩
    · have := zz_sum_succ (M := q) (k := pos e) (by omega)
      rw [hs] at this; rw [this]; split_ifs <;> simp
    · have := zz_sum_succ (M := q) (k := pos (e.1, e.2 + 1)) (by omega)
      rw [hs, add_comm] at this; rw [this]; split_ifs <;> simp
  have hadm : admissible y f := by
    refine ⟨hbij, fun e he => ?_⟩
    have he' : e.2 < y e.1 := mem_edges.mp he
    by_cases hlt : e.2 + 1 < y e.1
    · have h1 := hdeg2 e he hlt
      by_cases hz : e.2 = 0
      · rw [if_pos hz]; rcases h1 with h1 | h1 <;> omega
      · rw [if_neg hz]
        have hprev_lt : e.2 - 1 + 1 < y e.1 := by omega
        have he_prev : (e.1, e.2 - 1) ∈ edges y := mem_edges.mpr (by dsimp; omega)
        have hlt1 := hpos_lt e he
        have hlt2 := hpos_lt (e.1, e.2 + 1) (mem_edges.mpr hlt)
        have hlt3 := hpos_lt (e.1, e.2 - 1) he_prev
        have hE1 : endpoint y f e = zz q (pos e) + zz q (pos (e.1, e.2 + 1)) := by
          simp [endpoint, hlt, he', f]
        have hE2 : endpoint y f (e.1, e.2 - 1) = zz q (pos (e.1, e.2 - 1)) + zz q (pos e) := by
          simp [endpoint, hprev_lt, f, show e.2 - 1 + 1 = e.2 by omega, he']
        rw [hE1, hE2]
        rcases hpos_step e hlt with ⟨hs1, hrv⟩ | ⟨hs1, hrv⟩
        · have hs2 : pos (e.1, e.2 - 1) + 1 = pos e := by
            dsimp [pos] at hrv ⊢; cases h : rev (σ.symm e.1) <;> simp_all <;> omega
          have hA := zz_sum_succ (M := q) (k := pos e) (by omega)
          have hB := zz_sum_succ (M := q) (k := pos (e.1, e.2 - 1)) (by omega)
          rw [hs1] at hA; rw [hs2] at hB
          rw [hA, hB]; split_ifs <;> omega
        · have hs2 : pos e + 1 = pos (e.1, e.2 - 1) := by
            dsimp [pos] at hrv ⊢; simp [hrv]; omega
          have hA := zz_sum_succ (M := q) (k := pos (e.1, e.2 + 1)) (by omega)
          have hB := zz_sum_succ (M := q) (k := pos e) (by omega)
          rw [hs1] at hA; rw [hs2] at hB
          rw [add_comm (zz q (pos e)) (zz q (pos (e.1, e.2 + 1))), hA,
            add_comm (zz q (pos (e.1, e.2 - 1))) (zz q (pos e)), hB]
          split_ifs <;> omega
    · rw [show endpoint y f e = f e by simp [endpoint, hlt]]
      have hpos_ge : 1 ≤ e.2 := by have := hy2 e.1; omega
      rw [if_neg (by omega)]
      have hprev_lt : e.2 - 1 + 1 < y e.1 := by omega
      have hprev_mem : (e.1, e.2 - 1) ∈ edges y := mem_edges.mpr (by dsimp; omega)
      have hprev_val := hdeg2 (e.1, e.2 - 1) hprev_mem hprev_lt
      by_cases h0 : pos e = 0
      · have hpos_next : pos (e.1, e.2 - 1) = 1 := by
          rcases hpos_step (e.1, e.2 - 1) hprev_lt with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
            simp [show e.2 - 1 + 1 = e.2 by omega] at hs <;> omega
        have he_prev : endpoint y f (e.1, e.2 - 1) = q + 1 := by
          simp only [endpoint, hprev_lt, ↓reduceIte, f, show e.2 - 1 + 1 = e.2 by omega, hpos_next, h0, he']
          have := zz_sum_succ (M := q) (k := 0) (by omega)
          rw [add_comm] at this; simpa using this
        dsimp only [f]; rw [h0, he_prev]; simp [zz]
      · have hfle : f e ≤ q - 1 := zz_le_sub_one (by omega) (by omega) (hpos_lt e he)
        rcases hprev_val with hp | hp <;> omega
  obtain ⟨hcard_p, _, _⟩ := pendant_labels_props hy hbij
  let pend := Finset.univ.image fun i : Fin d => f (i, y i - 1)
  have hq_in_pend : q ∈ pend := by
    let k0 : Fin d := ⟨0, by omega⟩
    have hP0 : P k0 = 0 := by
      dsimp only [P]; refine Finset.sum_eq_zero fun s hs => ?_
      have := (Finset.mem_filter.mp hs).2; dsimp [k0] at this; omega
    refine Finset.mem_image.mpr ⟨σ k0, Finset.mem_univ _, ?_⟩
    simp [f, pos, rev, k0, hP0, zz]
  have hcol_sub : colors y f ⊆ insert (center f) (insert (q + 1) pend) := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_image.mp hc' with ⟨e, he, rfl⟩
      by_cases hlt : e.2 + 1 < y e.1
      · rcases hdeg2 e he hlt with h | h
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h ▸ hq_in_pend))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _ |> fun hh => h ▸ hh)
      · have he' : e.2 = y e.1 - 1 := by have := mem_edges.mp he; omega
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, ?_⟩))
        rw [show endpoint y f e = f e by simp [endpoint, hlt], show e = (e.1, y e.1 - 1) from Prod.ext rfl he']
  refine ⟨f, hadm, ?_⟩
  calc (colors y f).card
      ≤ (insert (center f) (insert (q + 1) pend)).card := Finset.card_le_card hcol_sub
    _ ≤ (insert (q + 1) pend).card + 1 := Finset.card_insert_le _ _
    _ ≤ (pend.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ = d + 2 := by rw [hcard_p]

end OMA.P_arxiv_2008_09754_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_09754_c2.main :=
  fun _ _ hd hy =>
    ⟨fun _ hf => OMA.P_arxiv_2008_09754_c2.part1_lower hd hy hf,
     OMA.P_arxiv_2008_09754_c2.part2_upper hd hy,
     fun h1 => OMA.P_arxiv_2008_09754_c2.part3_leglen1 hd hy h1,
     fun hy2 hineq _ hf => OMA.P_arxiv_2008_09754_c2.part4_upper_legnum hd hy2 hineq hf⟩
