import OMAStatements.S_oeis_a072134_c2

namespace OMA.P_oeis_a072134_c2

open OMA.S_oeis_a072134_c2

/-! ### Part 1: Exact greedy subset-sum invariant -/

private def prefixSet : ℕ → Finset ℕ
  | 0 => {3, 5, 6, 7}
  | k + 1 => insert (18 * 3 ^ k + 1) (insert (18 * 3 ^ k - 1) (prefixSet k))

private def totalSum (k : ℕ) : ℕ := 18 * 3 ^ k + 3

private lemma prefixSet_lt (k x : ℕ) (hx : x ∈ prefixSet k) : x < totalSum k - 4 := by
  induction k with
  | zero =>
    simp only [prefixSet, totalSum, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    omega
  | succ k ih =>
    simp only [prefixSet, totalSum, Finset.mem_insert] at hx ⊢
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
    rcases hx with rfl | rfl | hx
    · have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    · have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    · have := ih hx
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      unfold totalSum at this
      omega

private lemma prefixSet_ge_three (k x : ℕ) (hx : x ∈ prefixSet k) : x = 3 ∨ 5 ≤ x := by
  induction k with
  | zero =>
    simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  | succ k ih =>
    simp only [prefixSet, Finset.mem_insert] at hx
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact ih hx

private lemma prefixSet_sum (k : ℕ) : (prefixSet k).sum id = totalSum k := by
  induction k with
  | zero => simp [prefixSet, totalSum]
  | succ k ih =>
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
    have h1_not : 18 * 3 ^ k - 1 ∉ prefixSet k := fun h => by
      have := prefixSet_lt k _ h; dsimp [totalSum] at this; omega
    have h2_not : 18 * 3 ^ k + 1 ∉ insert (18 * 3 ^ k - 1) (prefixSet k) := fun h => by
      simp only [Finset.mem_insert] at h
      rcases h with heq | hmem
      · omega
      · have := prefixSet_lt k _ hmem; dsimp [totalSum] at this; omega
    rw [prefixSet, Finset.sum_insert h2_not, Finset.sum_insert h1_not, ih]
    simp only [id_eq, totalSum]
    have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    omega

private lemma mem_subsetSums_iff {s : Finset ℕ} {x : ℕ} :
    x ∈ subsetSums s ↔ ∃ t ⊆ s, t.sum id = x := by
  unfold subsetSums
  simp only [Finset.mem_image, Finset.mem_powerset]

private lemma zero_mem_subsetSums (s : Finset ℕ) : 0 ∈ subsetSums s :=
  mem_subsetSums_iff.mpr ⟨∅, Finset.empty_subset _, by simp⟩

private lemma mem_subsetSums_of_mem {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    x ∈ subsetSums s :=
  mem_subsetSums_iff.mpr ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp⟩

private lemma mem_subsetSums_insert_add {s : Finset ℕ} {a y : ℕ} (ha : a ∉ s)
    (hy : y ∈ subsetSums s) : a + y ∈ subsetSums (insert a s) := by
  rcases mem_subsetSums_iff.mp hy with ⟨t, ht, hsum⟩
  refine mem_subsetSums_iff.mpr ⟨insert a t, Finset.insert_subset_insert a ht, ?_⟩
  rw [Finset.sum_insert (fun h => ha (ht h)), id_eq, hsum]

private lemma mem_subsetSums_insert_mono {s : Finset ℕ} {a y : ℕ}
    (hy : y ∈ subsetSums s) : y ∈ subsetSums (insert a s) := by
  rcases mem_subsetSums_iff.mp hy with ⟨t, ht, hsum⟩
  exact mem_subsetSums_iff.mpr ⟨t, ht.trans (Finset.subset_insert a s), hsum⟩

private lemma subsetSums_symm {s : Finset ℕ} {x : ℕ} (hx : x ≤ s.sum id) :
    x ∈ subsetSums s ↔ s.sum id - x ∈ subsetSums s := by
  have hdir : ∀ y, y ∈ subsetSums s → s.sum id - y ∈ subsetSums s := by
    intro y hy
    rcases mem_subsetSums_iff.mp hy with ⟨t, ht, hsum⟩
    refine mem_subsetSums_iff.mpr ⟨s \ t, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff ht (f := id)
    change (s \ t).sum id + t.sum id = s.sum id at this
    omega
  constructor
  · exact hdir x
  · intro h
    have := hdir (s.sum id - x) h
    rwa [Nat.sub_sub_self hx] at this

private lemma subsetSums_insert_iff {s : Finset ℕ} {a x : ℕ} (ha : a ∉ s) :
    x ∈ subsetSums (insert a s) ↔
      x ∈ subsetSums s ∨ (a ≤ x ∧ x - a ∈ subsetSums s) := by
  constructor
  · intro hx
    rcases mem_subsetSums_iff.mp hx with ⟨t, ht, hsum⟩
    by_cases hat : a ∈ t
    · right
      have hts : t.erase a ⊆ s := fun y hy => by
        rcases Finset.mem_erase.mp hy with ⟨hne, hyt⟩
        exact (Finset.mem_insert.mp (ht hyt)).resolve_left hne
      have hadd := Finset.add_sum_erase t id hat
      change a + (t.erase a).sum id = t.sum id at hadd
      refine ⟨by omega, mem_subsetSums_iff.mpr ⟨t.erase a, hts, by omega⟩⟩
    · left
      exact mem_subsetSums_iff.mpr ⟨t, fun y hy => (Finset.mem_insert.mp (ht hy)).resolve_left (fun h => hat (h ▸ hy)), hsum⟩
  · rintro (h | ⟨hle, hsub⟩)
    · exact mem_subsetSums_insert_mono h
    · have := mem_subsetSums_insert_add ha hsub
      rwa [Nat.add_sub_of_le hle] at this

private lemma not_mem_subsetSums_124 (k : ℕ) :
    1 ∉ subsetSums (prefixSet k) ∧ 2 ∉ subsetSums (prefixSet k) ∧ 4 ∉ subsetSums (prefixSet k) := by
  have hge : ∀ t ⊆ prefixSet k, t.Nonempty → t.sum id = 3 ∨ 5 ≤ t.sum id := by
    intro t ht ⟨a, ha⟩
    by_cases hcard : t.card = 1
    · rcases Finset.card_eq_one.mp hcard with ⟨b, rfl⟩
      simp only [Finset.sum_singleton, id_eq]
      exact prefixSet_ge_three k b (ht (Finset.mem_singleton_self b))
    · have h2 : 2 ≤ t.card := by
        have := Finset.one_le_card.mpr ⟨a, ha⟩; omega
      obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
      have hb' := prefixSet_ge_three k b (ht hb)
      have hc' := prefixSet_ge_three k c (ht hc)
      have hle : b + c ≤ t.sum id := by
        have hsub : {b, c} ⊆ t := Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)
        have hsum := Finset.sum_le_sum_of_subset hsub (f := id)
        rw [Finset.sum_pair hbc] at hsum
        exact hsum
      omega
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro h
    rcases mem_subsetSums_iff.mp h with ⟨t, ht, hs⟩
    by_cases he : t = ∅
    · subst he; simp at hs
    · have := hge t ht (Finset.nonempty_iff_ne_empty.mpr he); omega

private lemma subsetSums_step_helper {s : Finset ℕ} {T v1 v2 x : ℕ}
    (hT : 21 ≤ T) (hv1 : v1 = T - 4) (hv2 : v2 = T - 2)
    (h1_not : v1 ∉ s) (h2_not : v2 ∉ insert v1 s) (h3 : 3 ∈ s)
    (ih : ∀ y ≤ T, y ≠ 1 → y ≠ 2 → y ≠ 4 → y ≠ T - 4 → y ≠ T - 2 → y ≠ T - 1 → y ∈ subsetSums s)
    (hx : x ≤ 3 * T - 6) (h1 : x ≠ 1) (h2 : x ≠ 2) (h4 : x ≠ 4)
    (hT1 : x ≠ 3 * T - 10) (hT2 : x ≠ 3 * T - 8) (hT3 : x ≠ 3 * T - 7)
    (hnot_top : x ≠ 3 * T - 9) (hnot_max : x ≠ 3 * T - 6) :
    x ∈ subsetSums (insert v2 (insert v1 s)) := by
  have add_v1 : ∀ y, y ≤ T → y ≠ 1 → y ≠ 2 → y ≠ 4 → y ≠ T - 4 → y ≠ T - 2 → y ≠ T - 1 →
      v1 + y ∈ subsetSums (insert v2 (insert v1 s)) := fun y hy hy1 hy2 hy4 hyT1 hyT2 hyT3 =>
    mem_subsetSums_insert_mono (mem_subsetSums_insert_add h1_not (ih y hy hy1 hy2 hy4 hyT1 hyT2 hyT3))
  have add_v2 : ∀ y, y ≤ T → y ≠ 1 → y ≠ 2 → y ≠ 4 → y ≠ T - 4 → y ≠ T - 2 → y ≠ T - 1 →
      v2 + y ∈ subsetSums (insert v2 (insert v1 s)) := fun y hy hy1 hy2 hy4 hyT1 hyT2 hyT3 =>
    mem_subsetSums_insert_add h2_not (mem_subsetSums_insert_mono (ih y hy hy1 hy2 hy4 hyT1 hyT2 hyT3))
  have add_v12 : ∀ y, y ≤ T → y ≠ 1 → y ≠ 2 → y ≠ 4 → y ≠ T - 4 → y ≠ T - 2 → y ≠ T - 1 →
      v2 + (v1 + y) ∈ subsetSums (insert v2 (insert v1 s)) := fun y hy hy1 hy2 hy4 hyT1 hyT2 hyT3 =>
    mem_subsetSums_insert_add h2_not (mem_subsetSums_insert_add h1_not (ih y hy hy1 hy2 hy4 hyT1 hyT2 hyT3))
  by_cases hleT : x ≤ T
  · by_cases hxv1 : x = T - 4
    · rw [show x = v1 + 0 by omega]; exact add_v1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hxv2 : x = T - 2
      · rw [show x = v2 + 0 by omega]; exact add_v2 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hxv3 : x = T - 1
        · rw [show x = v1 + 3 by omega]
          exact mem_subsetSums_insert_mono (mem_subsetSums_insert_add h1_not (mem_subsetSums_of_mem h3))
        · exact mem_subsetSums_insert_mono (mem_subsetSums_insert_mono (ih x hleT h1 h2 h4 hxv1 hxv2 hxv3))
  · by_cases hle2T : x ≤ 2 * T - 9
    · rw [show x = v1 + (x - v1) by omega]
      exact add_v1 (x - v1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hcase : x = 2 * T - 8
      · rw [show x = v2 + (T - 6) by omega]
        exact add_v2 (T - 6) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hcase2 : x = 2 * T - 7
        · rw [show x = v1 + (T - 3) by omega]
          exact add_v1 (T - 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hcase3 : x = 2 * T - 6
          · rw [show x = v2 + (v1 + 0) by omega]
            exact add_v12 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hcase4 : x = 2 * T - 5
            · rw [show x = v2 + (T - 3) by omega]
              exact add_v2 (T - 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hcase5 : x = 2 * T - 4
              · rw [show x = v1 + T by omega]
                exact add_v1 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              · by_cases hcase6 : x = 2 * T - 2
                · rw [show x = v2 + T by omega]
                  exact add_v2 T (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                · rw [show x = v2 + (v1 + (x - (2 * T - 6))) by omega]
                  exact add_v12 (x - (2 * T - 6)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma subsetSums_prefixSet (k x : ℕ) (hx : x ≤ totalSum k) :
    x ∈ subsetSums (prefixSet k) ↔
      x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4 ∧
      x ≠ totalSum k - 4 ∧ x ≠ totalSum k - 2 ∧ x ≠ totalSum k - 1 := by
  induction k generalizing x with
  | zero =>
    unfold totalSum at hx ⊢
    unfold prefixSet
    norm_num at hx ⊢
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
        x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨
        x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨ x = 21 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [mem_subsetSums_iff]
      first
      | exact iff_of_true (by
          first
          | exact ⟨∅, by decide, by decide⟩
          | exact ⟨{3}, by decide, by decide⟩
          | exact ⟨{5}, by decide, by decide⟩
          | exact ⟨{6}, by decide, by decide⟩
          | exact ⟨{7}, by decide, by decide⟩
          | exact ⟨{3, 5}, by decide, by decide⟩
          | exact ⟨{3, 6}, by decide, by decide⟩
          | exact ⟨{3, 7}, by decide, by decide⟩
          | exact ⟨{5, 6}, by decide, by decide⟩
          | exact ⟨{5, 7}, by decide, by decide⟩
          | exact ⟨{6, 7}, by decide, by decide⟩
          | exact ⟨{3, 5, 6}, by decide, by decide⟩
          | exact ⟨{3, 5, 7}, by decide, by decide⟩
          | exact ⟨{3, 6, 7}, by decide, by decide⟩
          | exact ⟨{5, 6, 7}, by decide, by decide⟩
          | exact ⟨{3, 5, 6, 7}, by decide, by decide⟩) (by omega)
      | exact iff_of_false (by decide) (by decide)
  | succ k ih =>
    set T := totalSum k with hTdef
    set T' := totalSum (k + 1) with hT'def
    set v1 := 18 * 3 ^ k - 1 with hv1def
    set v2 := 18 * 3 ^ k + 1 with hv2def
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
    have hT_ge : 21 ≤ T := by dsimp [T, totalSum]; omega
    have hT'_eq : T' = 3 * T - 6 := by
      dsimp [T, T', totalSum]
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    have hv1_eq : v1 = T - 4 := by dsimp [v1, T, totalSum]; omega
    have hv2_eq : v2 = T - 2 := by dsimp [v2, T, totalSum]; omega
    have h1_not : v1 ∉ prefixSet k := fun h => by
      have := prefixSet_lt k _ h; omega
    have h2_not : v2 ∉ insert v1 (prefixSet k) := fun h => by
      simp only [Finset.mem_insert] at h
      rcases h with heq | hm
      · omega
      · have := prefixSet_lt k _ hm; omega
    have hS : prefixSet (k + 1) = insert v2 (insert v1 (prefixSet k)) := rfl
    have hsum' : (prefixSet (k + 1)).sum id = T' := prefixSet_sum (k + 1)
    have h3 : 3 ∈ prefixSet k := by
      clear ih hx T T' v1 v2 hTdef hT'def hv1def hv2def hp hT_ge hT'_eq hv1_eq hv2_eq h1_not h2_not hS hsum'
      induction k with
      | zero => simp [prefixSet]
      | succ m ihm => simp [prefixSet, ihm]
    have h124 := not_mem_subsetSums_124 (k + 1)
    constructor
    · intro hmem
      refine ⟨fun h => h124.1 (h ▸ hmem), fun h => h124.2.1 (h ▸ hmem), fun h => h124.2.2 (h ▸ hmem),
        ?_, ?_, ?_⟩
      · intro h; rw [h] at hmem
        have := (subsetSums_symm (by omega : T' - 4 ≤ (prefixSet (k + 1)).sum id)).mp hmem
        rw [hsum', show T' - (T' - 4) = 4 by omega] at this; exact h124.2.2 this
      · intro h; rw [h] at hmem
        have := (subsetSums_symm (by omega : T' - 2 ≤ (prefixSet (k + 1)).sum id)).mp hmem
        rw [hsum', show T' - (T' - 2) = 2 by omega] at this; exact h124.2.1 this
      · intro h; rw [h] at hmem
        have := (subsetSums_symm (by omega : T' - 1 ≤ (prefixSet (k + 1)).sum id)).mp hmem
        rw [hsum', show T' - (T' - 1) = 1 by omega] at this; exact h124.1 this
    · rintro ⟨h1, h2, h4, hT1, hT2, hT3⟩
      by_cases hxv_top : x = T' - 3
      · rw [subsetSums_symm (by omega : x ≤ (prefixSet (k + 1)).sum id), hsum',
          show T' - x = 3 by omega]
        exact mem_subsetSums_of_mem (by rw [hS]; simp [h3])
      by_cases hxv_max : x = T'
      · rw [subsetSums_symm (by omega : x ≤ (prefixSet (k + 1)).sum id), hsum',
          show T' - x = 0 by omega]
        exact zero_mem_subsetSums _
      rw [hS]
      exact subsetSums_step_helper hT_ge hv1_eq hv2_eq h1_not h2_not h3
        (fun y hy hy1 hy2 hy4 hyT1 hyT2 hyT3 => (ih y hy).mpr ⟨hy1, hy2, hy4, hyT1, hyT2, hyT3⟩)
        (by omega) h1 h2 h4 (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma not_pow2_of_odd_gt_one {m : ℕ} (hodd : m % 2 = 1) (hgt : 1 < m) :
    m ∉ (Finset.range (m + 1)).image (2 ^ ·) := by
  rw [Finset.mem_image]
  rintro ⟨j, _, hj⟩
  cases j with
  | zero => simp at hj; omega
  | succ j =>
    have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega

private lemma greedyPrefix_eq_prefixSet (k : ℕ) :
    greedyPrefix (totalSum k - 4) = prefixSet k := by
  induction k with
  | zero =>
    unfold totalSum prefixSet
    have hstep : ∀ m ≤ 17, greedyPrefix m = ({3, 5, 6, 7} : Finset ℕ).filter (· < m) := by
      intro m hm
      induction m with
      | zero => simp [greedyPrefix]
      | succ m ih =>
        have ihm := ih (by omega)
        rw [greedyPrefix, ihm]
        have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
            m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [if_pos (Or.inr (zero_mem_subsetSums _))]; decide
        · rw [if_pos (Or.inl (by decide))]; decide
        · rw [if_pos (Or.inl (by decide))]; decide
        · rw [if_neg (by
            rintro (hp2 | hm)
            · exact not_pow2_of_odd_gt_one (by omega) (by omega) hp2
            · exact (by decide : 3 ∉ subsetSums (({3, 5, 6, 7} : Finset ℕ).filter (· < 3))) hm)]
          decide
        · rw [if_pos (Or.inl (by decide))]; decide
        · rw [if_neg (by
            rintro (hp2 | hm)
            · exact not_pow2_of_odd_gt_one (by omega) (by omega) hp2
            · have : ∀ t ∈ (({3, 5, 6, 7} : Finset ℕ).filter (· < 5)).powerset, t.sum id ≠ 5 := by decide
              rcases mem_subsetSums_iff.mp hm with ⟨t, ht, hs⟩
              exact this t (Finset.mem_powerset.mpr ht) hs)]
          decide
        · rw [if_neg (by
            rintro (hp2 | hm)
            · exact (by decide : 6 ∉ (Finset.range 7).image (2 ^ ·)) hp2
            · have : ∀ t ∈ (({3, 5, 6, 7} : Finset ℕ).filter (· < 6)).powerset, t.sum id ≠ 6 := by decide
              rcases mem_subsetSums_iff.mp hm with ⟨t, ht, hs⟩
              exact this t (Finset.mem_powerset.mpr ht) hs)]
          decide
        · rw [if_neg (by
            rintro (hp2 | hm)
            · exact not_pow2_of_odd_gt_one (by omega) (by omega) hp2
            · have : ∀ t ∈ (({3, 5, 6, 7} : Finset ℕ).filter (· < 7)).powerset, t.sum id ≠ 7 := by decide
              rcases mem_subsetSums_iff.mp hm with ⟨t, ht, hs⟩
              exact this t (Finset.mem_powerset.mpr ht) hs)]
          decide
        · rw [if_pos (Or.inl (by decide))]; decide
        · rw [if_pos (Or.inr (mem_subsetSums_iff.mpr ⟨{3, 6}, by decide, by decide⟩))]; decide
        · rw [if_pos (Or.inr (mem_subsetSums_iff.mpr ⟨{3, 7}, by decide, by decide⟩))]; decide
        · rw [if_pos (Or.inr (mem_subsetSums_iff.mpr ⟨{5, 6}, by decide, by decide⟩))]; decide
        · rw [if_pos (Or.inr (mem_subsetSums_iff.mpr ⟨{5, 7}, by decide, by decide⟩))]; decide
        · rw [if_pos (Or.inr (mem_subsetSums_iff.mpr ⟨{6, 7}, by decide, by decide⟩))]; decide
        · rw [if_pos (Or.inr (mem_subsetSums_iff.mpr ⟨{3, 5, 6}, by decide, by decide⟩))]; decide
        · rw [if_pos (Or.inr (mem_subsetSums_iff.mpr ⟨{3, 5, 7}, by decide, by decide⟩))]; decide
        · rw [if_pos (Or.inl (by decide))]; decide
    rw [show 18 * 3 ^ 0 + 3 - 4 = 17 by omega, hstep 17 (le_refl 17)]
    decide
  | succ k ih =>
    set T := totalSum k
    set T' := totalSum (k + 1)
    set v1 := 18 * 3 ^ k - 1
    set v2 := 18 * 3 ^ k + 1
    have hp : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
    have hT_ge : 21 ≤ T := by dsimp [T, totalSum]; omega
    have hT'_eq : T' = 3 * T - 6 := by
      dsimp [T, T', totalSum]
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    have hv1_eq : v1 = T - 4 := by dsimp [v1, T, totalSum]; omega
    have hv2_eq : v2 = T - 2 := by dsimp [v2, T, totalSum]; omega
    have h1_not : v1 ∉ prefixSet k := fun h => by have := prefixSet_lt k _ h; omega
    have h2_not : v2 ∉ insert v1 (prefixSet k) := fun h => by
      simp only [Finset.mem_insert] at h
      rcases h with heq | hm
      · omega
      · have := prefixSet_lt k _ hm; omega
    have hgp_v1 : greedyPrefix (v1 + 1) = insert v1 (prefixSet k) := by
      rw [greedyPrefix, hv1_eq, ih, if_neg]
      rintro (hp2 | hmem)
      · exact not_pow2_of_odd_gt_one (by omega) (by omega) hp2
      · exact ((subsetSums_prefixSet k (T - 4) (by omega)).mp hmem).2.2.2.1 rfl
    have hgp_v2_pre : greedyPrefix v2 = insert v1 (prefixSet k) := by
      rw [show v2 = (v1 + 1) + 1 by omega, greedyPrefix, hgp_v1, if_pos]
      right
      apply mem_subsetSums_insert_mono
      exact (subsetSums_prefixSet k (v1 + 1) (by omega)).mpr ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hgp_v2 : greedyPrefix (v2 + 1) = prefixSet (k + 1) := by
      have hnot : ¬ (v2 ∈ (Finset.range (v2 + 1)).image (2 ^ ·) ∨
          v2 ∈ subsetSums (insert v1 (prefixSet k))) := by
        rintro (hp2 | hmem)
        · exact not_pow2_of_odd_gt_one (by omega) (by omega) hp2
        · rw [subsetSums_insert_iff h1_not] at hmem
          rcases hmem with h | ⟨_, hsub⟩
          · exact ((subsetSums_prefixSet k v2 (by omega)).mp h).2.2.2.2.1 hv2_eq
          · rw [show v2 - v1 = 2 by omega] at hsub
            exact (not_mem_subsetSums_124 k).2.1 hsub
      rw [greedyPrefix, hgp_v2_pre, if_neg hnot]
      rfl
    have hskip : ∀ m, v2 + 1 ≤ m → m ≤ T' - 4 → greedyPrefix m = prefixSet (k + 1) := by
      intro m hlo hhi
      induction m with
      | zero => omega
      | succ m ih' =>
        by_cases hbase : m + 1 = v2 + 1
        · rw [hbase]; exact hgp_v2
        · have ihm := ih' (by omega) (by omega)
          rw [greedyPrefix, ihm, if_pos]
          right
          exact (subsetSums_prefixSet (k + 1) m (by omega)).mpr
            ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    exact hskip (T' - 4) (by omega) (le_refl _)

private lemma greedyPrefix_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    greedyPrefix m₁ ⊆ greedyPrefix m₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    rw [greedyPrefix]; split_ifs
    · exact ih
    · exact ih.trans (Finset.subset_insert _ _)

private lemma inA072134_iff_exists_k (m : ℕ) :
    InA072134 m ↔ ∃ k : ℕ, m ∈ prefixSet k := by
  constructor
  · intro hm
    have hex : ∃ k : ℕ, m + 1 ≤ totalSum k - 4 := by
      refine ⟨m, ?_⟩
      dsimp [totalSum]
      have : m < 3 ^ m := Nat.lt_pow_self (n := m) (by omega : 1 < 3)
      omega
    rcases hex with ⟨k, hk⟩
    exact ⟨k, by rw [← greedyPrefix_eq_prefixSet k]; exact greedyPrefix_mono hk hm⟩
  · rintro ⟨k, hk⟩
    have hlt := prefixSet_lt k m hk
    have hmem : m ∈ greedyPrefix (totalSum k - 4) := by rwa [greedyPrefix_eq_prefixSet k]
    by_contra hnot
    -- prove greedyPrefix only inserts elements at step m+1
    have haux : ∀ r : ℕ, m ∈ greedyPrefix r → m ∈ greedyPrefix (m + 1) := by
      intro r hr
      induction r with
      | zero => simp [greedyPrefix] at hr
      | succ r ihr =>
        rw [greedyPrefix] at hr
        split_ifs at hr with hc
        · exact ihr hr
        · rcases Finset.mem_insert.mp hr with rfl | hr'
          · rw [greedyPrefix, if_neg hc]; exact Finset.mem_insert_self _ _
          · exact ihr hr'
    exact hnot (haux _ hmem)

private lemma v_eq (k : ℕ) : v k = 6 * 3 ^ k - 1 := by
  induction k with
  | zero => simp [v]
  | succ k ih =>
    unfold v; rw [ih]; ring

private lemma mem_prefixSet_iff_a (k m : ℕ) :
    m ∈ prefixSet k ↔
      m = 3 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ ((m : ℤ) = v j ∨ (m : ℤ) = v j + 2) := by
  induction k with
  | zero =>
    simp only [prefixSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> omega
    · rintro (rfl | rfl | rfl | rfl | ⟨j, h1, h2, _⟩) <;> omega
  | succ k ih =>
    simp only [prefixSet, Finset.mem_insert, ih]
    have hv1 : ((18 * 3 ^ k - 1 : ℕ) : ℤ) = v (k + 1) := by
      rw [v_eq]; have hp : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
      zify [show 1 ≤ 18 * 3 ^ k by omega]; ring
    have hv2 : ((18 * 3 ^ k + 1 : ℕ) : ℤ) = v (k + 1) + 2 := by
      rw [v_eq]; push_cast; ring
    constructor
    · rintro (rfl | rfl | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, le_refl _, Or.inr hv2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, le_refl _, Or.inl hv1⟩)))
      · rcases h with rfl | rfl | rfl | rfl | ⟨j, h1, h2, hjm⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h1, by omega, hjm⟩)))
    · rintro (rfl | rfl | rfl | rfl | ⟨j, h1, h2, hjm⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · by_cases hjk : j = k + 1
        · subst hjk
          rcases hjm with hm | hm
          · right; left; omega
          · left; omega
        · right; right; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h1, by omega, hjm⟩)))

private lemma a_pos (n : ℕ) : 0 < a n := by
  unfold a
  split_ifs
  all_goals try omega
  all_goals
    rw [v_eq]; have : (1 : ℤ) ≤ 3 ^ (n / 2 - 1) := one_le_pow₀ (by omega); omega

private lemma a_strictMono : StrictMono a := by
  have hstep : ∀ n : ℕ, a n < a (n + 1) := by
    intro n
    match n with
    | 0 | 1 | 2 => norm_num [a, v]
    | m + 3 =>
      unfold a
      simp only [show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega,
        show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega, ↓reduceIte,
        v_eq]
      by_cases hp : (m + 3) % 2 = 0
      · have hd : (m + 4) / 2 - 1 = (m + 3) / 2 - 1 := by omega
        have hp' : (m + 4) % 2 ≠ 0 := by omega
        simp only [hp, hp', hd, ↓reduceIte]; omega
      · have hd : (m + 4) / 2 - 1 = ((m + 3) / 2 - 1) + 1 := by omega
        have hp' : (m + 4) % 2 = 0 := by omega
        simp only [hp, hp', hd, ↓reduceIte]
        have : (1 : ℤ) ≤ 3 ^ ((m + 3) / 2 - 1) := one_le_pow₀ (by omega)
        have hpow : (3 : ℤ) ^ (((m + 3) / 2 - 1) + 1) = 3 * 3 ^ ((m + 3) / 2 - 1) := by ring
        omega
  exact strictMono_nat_of_lt_succ hstep

private lemma inA072134_iff_exists_a (m : ℕ) :
    InA072134 m ↔ ∃ n : ℕ, a n = (m : ℤ) := by
  rw [inA072134_iff_exists_k]
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_prefixSet_iff_a] at hk
    rcases hk with rfl | rfl | rfl | rfl | ⟨j, hj1, _, hjm⟩
    · exact ⟨0, by norm_num [a]⟩
    · exact ⟨1, by norm_num [a]⟩
    · exact ⟨2, by norm_num [a]⟩
    · exact ⟨3, by norm_num [a, v]⟩
    · rcases hjm with hm | hm
      · exact ⟨2 * j + 2, by
          unfold a
          simp only [show 2 * j + 2 ≠ 0 by omega, show 2 * j + 2 ≠ 1 by omega,
            show 2 * j + 2 ≠ 2 by omega, show (2 * j + 2) / 2 - 1 = j by omega,
            show (2 * j + 2) % 2 = 0 by omega, ↓reduceIte, add_zero, hm]⟩
      · exact ⟨2 * j + 3, by
          unfold a
          simp only [show 2 * j + 3 ≠ 0 by omega, show 2 * j + 3 ≠ 1 by omega,
            show 2 * j + 3 ≠ 2 by omega, show (2 * j + 3) / 2 - 1 = j by omega,
            show (2 * j + 3) % 2 ≠ 0 by omega, ↓reduceIte, hm]⟩
  · rintro ⟨n, hn⟩
    match n with
    | 0 => refine ⟨0, (mem_prefixSet_iff_a 0 m).mpr (Or.inl (by norm_num [a] at hn; omega))⟩
    | 1 => refine ⟨0, (mem_prefixSet_iff_a 0 m).mpr (Or.inr (Or.inl (by norm_num [a] at hn; omega)))⟩
    | 2 => refine ⟨0, (mem_prefixSet_iff_a 0 m).mpr (Or.inr (Or.inr (Or.inl (by norm_num [a] at hn; omega))))⟩
    | 3 => refine ⟨0, (mem_prefixSet_iff_a 0 m).mpr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num [a, v] at hn; omega)))))⟩
    | r + 4 =>
      refine ⟨(r + 4) / 2 - 1, (mem_prefixSet_iff_a ((r + 4) / 2 - 1) m).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨(r + 4) / 2 - 1, by omega, le_refl _, ?_⟩))))⟩
      unfold a at hn
      simp only [show r + 4 ≠ 0 by omega, show r + 4 ≠ 1 by omega, show r + 4 ≠ 2 by omega, ↓reduceIte] at hn
      split_ifs at hn
      · left; omega
      · right; omega

private lemma greedySeq_eq_a (n : ℕ) : greedySeq n = a n := by
  let f : ℕ → ℕ := fun i => (a i).toNat
  have hf_eq : ∀ i, (f i : ℤ) = a i := fun i => Int.toNat_of_nonneg (a_pos i).le
  have hf_mono : StrictMono f := fun i j hij => by
    have := a_strictMono hij
    have hi := hf_eq i; have hj := hf_eq j; omega
  have hmem : ∀ m, InA072134 m ↔ m ∈ Set.range f := fun m => by
    rw [inA072134_iff_exists_a]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, by have := hf_eq i; omega⟩, fun ⟨i, hi⟩ => ⟨i, by rw [← hi, hf_eq]⟩⟩
  have hnth : ∀ i, Nat.nth InA072134 i = f i := by
    have hinf : (Set.ofPred InA072134).Infinite := by
      have : Set.ofPred InA072134 = Set.range f := Set.ext hmem
      rw [this]; exact Set.infinite_range_of_injective hf_mono.injective
    have hg_mono : StrictMono (Nat.nth InA072134) := Nat.nth_strictMono hinf
    have hrg : Set.range (Nat.nth InA072134) = Set.range f := by
      rw [Nat.range_nth_of_infinite hinf]; exact Set.ext hmem
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hle1 : Nat.nth InA072134 i ≤ f i := by
        obtain ⟨j, hj⟩ : f i ∈ Set.range (Nat.nth InA072134) := hrg ▸ ⟨i, rfl⟩
        have hge : i ≤ j := by
          by_contra hlt; push Not at hlt
          have h1 := ih j hlt
          have h2 : f j = f i := h1.symm.trans hj
          exact absurd (hf_mono.injective h2) (by omega)
        calc Nat.nth InA072134 i ≤ Nat.nth InA072134 j := hg_mono.monotone hge
          _ = f i := hj
      have hle2 : f i ≤ Nat.nth InA072134 i := by
        obtain ⟨j, hj⟩ : Nat.nth InA072134 i ∈ Set.range f := hrg ▸ ⟨i, rfl⟩
        have hge : i ≤ j := by
          by_contra hlt; push Not at hlt
          have h1 := ih j hlt
          have h2 : Nat.nth InA072134 j = Nat.nth InA072134 i := h1.trans hj
          exact absurd (hg_mono.injective h2) (by omega)
        calc f i ≤ f j := hf_mono.monotone hge
          _ = Nat.nth InA072134 i := hj
      omega
  unfold greedySeq
  rw [hnth n, hf_eq n]

/-! ### Part 2: Barker's three identities -/

private lemma a_real_closed (n : ℕ) (hn : 2 < n) :
    (a n : ℝ) = -(-1 : ℝ) ^ n + (3 : ℝ) ^ (((n : ℝ) - 1) / 2) *
      (1 - (-1 : ℝ) ^ n + Real.sqrt 3 + (-1 : ℝ) ^ n * Real.sqrt 3) := by
  by_cases hp : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 4 := ⟨n / 2 - 2, by omega⟩
    have ha : (a (2 * k + 4) : ℝ) = 6 * (3 : ℝ) ^ (k + 1) - 1 := by
      unfold a
      simp only [show 2 * k + 4 ≠ 0 by omega, show 2 * k + 4 ≠ 1 by omega,
        show 2 * k + 4 ≠ 2 by omega, show (2 * k + 4) / 2 - 1 = k + 1 by omega,
        show (2 * k + 4) % 2 = 0 by omega, ↓reduceIte, v_eq]
      push_cast; ring
    have heven : (-1 : ℝ) ^ (2 * k + 4) = 1 := by rw [Even.neg_one_pow ⟨k + 2, by omega⟩]
    rw [ha, heven, show ((((2 * k + 4 : ℕ) : ℝ) - 1) / 2) = ((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination -2 * (3 : ℝ) ^ (k + 1) * hsq
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨n / 2 - 1, by omega⟩
    have ha : (a (2 * k + 3) : ℝ) = 6 * (3 : ℝ) ^ k + 1 := by
      unfold a
      simp only [show 2 * k + 3 ≠ 0 by omega, show 2 * k + 3 ≠ 1 by omega,
        show 2 * k + 3 ≠ 2 by omega, show (2 * k + 3) / 2 - 1 = k by omega,
        show (2 * k + 3) % 2 ≠ 0 by omega, ↓reduceIte, v_eq]
      push_cast; ring
    have hodd : (-1 : ℝ) ^ (2 * k + 3) = -1 := by rw [Odd.neg_one_pow ⟨k + 1, by omega⟩]
    rw [ha, hodd, show ((((2 * k + 3 : ℕ) : ℝ) - 1) / 2) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    ring

private lemma a_rec (n : ℕ) (hn : 5 < n) :
    a n = -a (n - 1) + 3 * a (n - 2) + 3 * a (n - 3) := by
  by_cases hp : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 6 := ⟨n / 2 - 3, by omega⟩
    unfold a
    simp only [show 2 * k + 6 ≠ 0 by omega, show 2 * k + 6 ≠ 1 by omega, show 2 * k + 6 ≠ 2 by omega,
      show 2 * k + 6 - 1 = 2 * k + 5 by omega, show 2 * k + 6 - 2 = 2 * k + 4 by omega,
      show 2 * k + 6 - 3 = 2 * k + 3 by omega,
      show 2 * k + 5 ≠ 0 by omega, show 2 * k + 5 ≠ 1 by omega, show 2 * k + 5 ≠ 2 by omega,
      show 2 * k + 4 ≠ 0 by omega, show 2 * k + 4 ≠ 1 by omega, show 2 * k + 4 ≠ 2 by omega,
      show 2 * k + 3 ≠ 0 by omega, show 2 * k + 3 ≠ 1 by omega, show 2 * k + 3 ≠ 2 by omega,
      show (2 * k + 6) / 2 - 1 = k + 2 by omega, show (2 * k + 5) / 2 - 1 = k + 1 by omega,
      show (2 * k + 4) / 2 - 1 = k + 1 by omega, show (2 * k + 3) / 2 - 1 = k by omega,
      show (2 * k + 6) % 2 = 0 by omega, show (2 * k + 5) % 2 ≠ 0 by omega,
      show (2 * k + 4) % 2 = 0 by omega, show (2 * k + 3) % 2 ≠ 0 by omega,
      ↓reduceIte, v_eq]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 7 := ⟨n / 2 - 3, by omega⟩
    unfold a
    simp only [show 2 * k + 7 ≠ 0 by omega, show 2 * k + 7 ≠ 1 by omega, show 2 * k + 7 ≠ 2 by omega,
      show 2 * k + 7 - 1 = 2 * k + 6 by omega, show 2 * k + 7 - 2 = 2 * k + 5 by omega,
      show 2 * k + 7 - 3 = 2 * k + 4 by omega,
      show 2 * k + 6 ≠ 0 by omega, show 2 * k + 6 ≠ 1 by omega, show 2 * k + 6 ≠ 2 by omega,
      show 2 * k + 5 ≠ 0 by omega, show 2 * k + 5 ≠ 1 by omega, show 2 * k + 5 ≠ 2 by omega,
      show 2 * k + 4 ≠ 0 by omega, show 2 * k + 4 ≠ 1 by omega, show 2 * k + 4 ≠ 2 by omega,
      show (2 * k + 7) / 2 - 1 = k + 2 by omega, show (2 * k + 6) / 2 - 1 = k + 2 by omega,
      show (2 * k + 5) / 2 - 1 = k + 1 by omega, show (2 * k + 4) / 2 - 1 = k + 1 by omega,
      show (2 * k + 7) % 2 ≠ 0 by omega, show (2 * k + 6) % 2 = 0 by omega,
      show (2 * k + 5) % 2 ≠ 0 by omega, show (2 * k + 4) % 2 = 0 by omega,
      ↓reduceIte, v_eq]
    ring

open PowerSeries in
private lemma a_gf :
    (1 + X) * (1 - 3 * X ^ 2) * mk a =
      (3 + 8 * X + 2 * X ^ 2 - 11 * X ^ 3 - 9 * X ^ 4 - 3 * X ^ 5 : PowerSeries ℤ) := by
  have hl : (1 + X) * (1 - 3 * X ^ 2) * mk a =
      mk a + X ^ 1 * mk a - 3 * (X ^ 2 * mk a) - 3 * (X ^ 3 * mk a) := by ring
  have hr : (3 + 8 * X + 2 * X ^ 2 - 11 * X ^ 3 - 9 * X ^ 4 - 3 * X ^ 5 : PowerSeries ℤ) =
      C 3 + 8 * X ^ 1 + 2 * X ^ 2 - 11 * X ^ 3 - 9 * X ^ 4 - 3 * X ^ 5 := by
    simp [map_ofNat]
  rw [hl, hr]
  ext n
  have hX : ∀ k, coeff n (X ^ k * mk a) = if k ≤ n then a (n - k) else 0 := fun k => by
    rw [coeff_X_pow_mul']; split_ifs <;> simp [coeff_mk]
  have hcm : ∀ (c : ℕ) [c.AtLeastTwo] (g : PowerSeries ℤ),
      coeff n ((OfNat.ofNat c : PowerSeries ℤ) * g) = (OfNat.ofNat c : ℤ) * coeff n g := fun c _ g => by
    rw [show (OfNat.ofNat c : PowerSeries ℤ) = C (OfNat.ofNat c : ℤ) from
      (map_ofNat (C : ℤ →+* PowerSeries ℤ) c).symm, coeff_C_mul]
  have h3 := hcm 3
  have h8 := hcm 8
  have h2 := hcm 2
  have h11 := hcm 11
  have h9 := hcm 9
  simp only [map_add, map_sub, h3, h8, h2, h11, h9, hX, coeff_mk, coeff_C, coeff_X_pow]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => norm_num [a, v]
  | m + 6 =>
    have hrec := a_rec (m + 6) (by omega)
    simp only [show 1 ≤ m + 6 by omega, show 2 ≤ m + 6 by omega, show 3 ≤ m + 6 by omega,
      show m + 6 ≠ 0 by omega, show m + 6 ≠ 1 by omega, show m + 6 ≠ 2 by omega,
      show m + 6 ≠ 3 by omega, show m + 6 ≠ 4 by omega, show m + 6 ≠ 5 by omega, ↓reduceIte]
    linarith

end OMA.P_oeis_a072134_c2

open OMA.S_oeis_a072134_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a072134_c2.main := by
  have hgs : mk greedySeq = mk a := congrArg mk (funext OMA.P_oeis_a072134_c2.greedySeq_eq_a)
  refine ⟨OMA.P_oeis_a072134_c2.a_gf, OMA.P_oeis_a072134_c2.a_real_closed,
    OMA.P_oeis_a072134_c2.a_rec, OMA.P_oeis_a072134_c2.inA072134_iff_exists_a,
    OMA.P_oeis_a072134_c2.greedySeq_eq_a, ?_, ?_, ?_⟩
  · rw [hgs]; exact OMA.P_oeis_a072134_c2.a_gf
  · intro n hn; rw [OMA.P_oeis_a072134_c2.greedySeq_eq_a]; exact OMA.P_oeis_a072134_c2.a_real_closed n hn
  · intro n hn; simp_rw [OMA.P_oeis_a072134_c2.greedySeq_eq_a]; exact OMA.P_oeis_a072134_c2.a_rec n hn
