import OMAStatements.S_oeis_a060774_c2

namespace OMA.P_oeis_a060774_c2

open OMA.S_oeis_a060774_c2 Finset
open scoped Classical

private def Before {n : ℕ} (i j : Fin 3) (w : Fin (3 * n) → Fin 3) : Prop :=
  ∀ a b : Fin (3 * n), w a = i → w b = j → a.1 < b.1

private def OutStar {n : ℕ} (i : Fin 3) (w : Fin (3 * n) → Fin 3) : Prop :=
  ∀ j : Fin 3, j ≠ i → Before i j w

private def InStar {n : ℕ} (k : Fin 3) (w : Fin (3 * n) → Fin 3) : Prop :=
  ∀ i : Fin 3, i ≠ k → Before i k w

private lemma card_lt_fin {N m : ℕ} (hm : m ≤ N) :
    (univ.filter (fun r : Fin N => r.1 < m)).card = m := by
  have hsub : univ.filter (fun r : Fin N => r.1 < m) =
      (Finset.range m).attach.image (fun x => ⟨x.1, Nat.lt_of_lt_of_le (mem_range.mp x.2) hm⟩) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
      mem_range, Fin.ext_iff]
    exact ⟨fun hr => ⟨r.1, hr, rfl⟩, fun ⟨_, hx, hrx⟩ => hrx ▸ hx⟩
  rw [hsub, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    card_attach, card_range]

private lemma exists_pos_of_cubePath {n : ℕ} (hn : 1 ≤ n) {w : Fin (3 * n) → Fin 3}
    (hw : IsCubePath n w) (d : Fin 3) : ∃ t : Fin (3 * n), w t = d := by
  have hcard : 0 < (univ.filter (fun t : Fin (3 * n) => w t = d)).card := by
    rw [hw d]; omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard
  exact ⟨t, (mem_filter.mp ht).2⟩

private lemma before_irrefl {n : ℕ} (hn : 1 ≤ n) {w : Fin (3 * n) → Fin 3}
    (hw : IsCubePath n w) (i : Fin 3) : ¬ Before i i w := by
  intro h
  obtain ⟨t, ht⟩ := exists_pos_of_cubePath hn hw i
  exact Nat.lt_irrefl t.1 (h t t ht ht)

private lemma before_trans {n : ℕ} (hn : 1 ≤ n) {w : Fin (3 * n) → Fin 3}
    (hw : IsCubePath n w) {i j k : Fin 3} (h1 : Before i j w) (h2 : Before j k w) :
    Before i k w := by
  intro a c ha hc
  obtain ⟨b, hb⟩ := exists_pos_of_cubePath hn hw j
  exact Nat.lt_trans (h1 a b ha hb) (h2 b c hb hc)

private lemma coord_zero {n : ℕ} (w : Fin (3 * n) → Fin 3) (d : Fin 3) :
    coord w 0 d = 0 := by
  simp [coord]

private lemma coord_top {n : ℕ} {w : Fin (3 * n) → Fin 3} (hw : IsCubePath n w) (d : Fin 3) :
    coord w (3 * n) d = n := by
  have : univ.filter (fun t : Fin (3 * n) => t.1 < 3 * n ∧ w t = d) =
      univ.filter (fun t : Fin (3 * n) => w t = d) := by
    ext t; simp [t.2]
  rw [coord, this, hw d]

private lemma coord_succ {n : ℕ} (w : Fin (3 * n) → Fin 3) {k : ℕ} (hk : k < 3 * n) (d : Fin 3) :
    coord w (k + 1) d = coord w k d + if w ⟨k, hk⟩ = d then 1 else 0 := by
  unfold coord
  by_cases hwd : w ⟨k, hk⟩ = d
  · rw [if_pos hwd]
    have hset : univ.filter (fun t : Fin (3 * n) => t.1 < k + 1 ∧ w t = d) =
        insert ⟨k, hk⟩ (univ.filter (fun t : Fin (3 * n) => t.1 < k ∧ w t = d)) := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hwt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨h, hwt⟩
        · exact Or.inl h
      · rintro (h | ⟨hlt, hwt⟩)
        · exact ⟨by omega, by rw [show t = ⟨k, hk⟩ from Fin.ext h, hwd]⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hwt⟩
    rw [hset, card_insert_of_notMem]
    simp
  · rw [if_neg hwd, add_zero]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hwt⟩
      refine ⟨?_, hwt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact h
      · exfalso; exact hwd (by rw [← show t = ⟨k, hk⟩ from Fin.ext h]; exact hwt)
    · rintro ⟨hlt, hwt⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hwt⟩

private lemma onSurface_iff_exists_before {n : ℕ} (hn : 1 ≤ n) {w : Fin (3 * n) → Fin 3}
    (hw : IsCubePath n w) :
    OnSurface n w ↔ ∃ i j : Fin 3, i ≠ j ∧ Before i j w := by
  constructor
  · intro hsurf
    have hex : ∃ k : ℕ, k ≤ 3 * n ∧ ∃ i : Fin 3, coord w k i = n :=
      ⟨3 * n, le_rfl, 0, coord_top hw 0⟩
    set k₁ := Nat.find hex
    have hk₁_spec : k₁ ≤ 3 * n ∧ ∃ i : Fin 3, coord w k₁ i = n := Nat.find_spec hex
    have hk₁_le : k₁ ≤ 3 * n := hk₁_spec.1
    obtain ⟨i, hi⟩ := hk₁_spec.2
    have hk₁_pos : 0 < k₁ := by
      by_contra h0
      have hk0 : k₁ = 0 := by omega
      rw [hk0, coord_zero] at hi
      omega
    have hprev_lt : ∀ d : Fin 3, coord w (k₁ - 1) d ≠ n := fun d hd =>
      Nat.find_min hex (show k₁ - 1 < k₁ by omega) ⟨by omega, d, hd⟩
    have hstep : w ⟨k₁ - 1, by omega⟩ = i := by
      have hc := coord_succ w (show k₁ - 1 < 3 * n by omega) i
      rw [Nat.sub_add_cancel hk₁_pos] at hc
      by_contra hne_i
      rw [if_neg hne_i, add_zero] at hc
      exact hprev_lt i (hc.symm.trans hi)
    obtain ⟨j, hj⟩ := hsurf (k₁ - 1) (by omega)
    have hj0 : coord w (k₁ - 1) j = 0 := hj.resolve_right (hprev_lt j)
    have hex_j : ∃ j' : Fin 3, j' ≠ i ∧ coord w k₁ j' = 0 := by
      by_cases hji : j = i
      · subst hji
        have hc := coord_succ w (show k₁ - 1 < 3 * n by omega) j
        rw [Nat.sub_add_cancel hk₁_pos, hj0, if_pos hstep] at hc
        have hn1 : n = 1 := by omega
        have hk1 : k₁ = 1 := by
          by_contra hk1_ne
          have htot : ∀ m ≤ 3 * n, ∑ d : Fin 3, coord w m d = m := by
            intro m hm
            induction m with
            | zero => simp [coord_zero]
            | succ m ih =>
              have hm' : m < 3 * n := by omega
              simp only [coord_succ w hm', sum_add_distrib, ih (by omega)]
              simp
          have hsum := htot (k₁ - 1) (by omega)
          have hsome : ∃ d : Fin 3, 1 ≤ coord w (k₁ - 1) d := by
            by_contra hall
            push Not at hall
            have : ∑ d : Fin 3, coord w (k₁ - 1) d = 0 :=
              Finset.sum_eq_zero fun d _ => by have := hall d; omega
            omega
          obtain ⟨d, hd⟩ := hsome
          have hle : coord w (k₁ - 1) d ≤ n := by
            calc coord w (k₁ - 1) d
              _ ≤ (univ.filter (fun t : Fin (3 * n) => w t = d)).card :=
                  card_le_card (fun t ht => by simp at ht ⊢; exact ht.2)
              _ = n := hw d
          exact hprev_lt d (by omega)
        obtain ⟨j', hj'⟩ : ∃ j' : Fin 3, j' ≠ j := by
          fin_cases j <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
        refine ⟨j', hj', ?_⟩
        have hc' := coord_succ w (show 0 < 3 * n by omega) j'
        rw [coord_zero, zero_add] at hc'
        rw [hk1, hc', if_neg]
        intro heq
        have : w ⟨0, by omega⟩ = j := by convert hstep; omega
        exact hj' (heq.symm.trans this)
      · refine ⟨j, hji, ?_⟩
        have hc := coord_succ w (show k₁ - 1 < 3 * n by omega) j
        rw [Nat.sub_add_cancel hk₁_pos, hj0, zero_add, if_neg (by rw [hstep]; exact Ne.symm hji)] at hc
        exact hc
    obtain ⟨j', hj'ne, hj'0⟩ := hex_j
    refine ⟨i, j', hj'ne.symm, fun a b ha hb => ?_⟩
    have ha_lt : a.1 < k₁ := by
      have hsub : univ.filter (fun t : Fin (3 * n) => t.1 < k₁ ∧ w t = i) ⊆
          univ.filter (fun t : Fin (3 * n) => w t = i) :=
        fun t ht => by simp at ht ⊢; exact ht.2
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hw i]; exact hi.ge)
      have ha_mem : a ∈ univ.filter (fun t : Fin (3 * n) => t.1 < k₁ ∧ w t = i) := by
        rw [heq]; simp [ha]
      exact (mem_filter.mp ha_mem).2.1
    have hb_ge : k₁ ≤ b.1 := by
      by_contra hlt
      have hb_mem : b ∈ univ.filter (fun t : Fin (3 * n) => t.1 < k₁ ∧ w t = j') := by
        simp [hb]; omega
      have hpos : 0 < coord w k₁ j' := card_pos.mpr ⟨b, hb_mem⟩
      omega
    omega
  · rintro ⟨i, j, _, hbij⟩ k hk
    by_cases hj0 : coord w k j = 0
    · exact ⟨j, Or.inl hj0⟩
    · refine ⟨i, Or.inr ?_⟩
      obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hj0)
      simp only [mem_filter, mem_univ, true_and] at hb
      have heq : univ.filter (fun t : Fin (3 * n) => t.1 < k ∧ w t = i) =
          univ.filter (fun t : Fin (3 * n) => w t = i) := by
        ext a
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun ha => ⟨Nat.lt_trans (hbij a b ha hb.2) hb.1, ha⟩⟩
      rw [coord, heq, hw i]

private lemma forall_fin3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩

private lemma exists_fin3 (P : Fin 3 → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨i, hi⟩ => by fin_cases i <;> [exact Or.inl hi; exact Or.inr (Or.inl hi); exact Or.inr (Or.inr hi)],
   fun h => by rcases h with h | h | h <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]⟩

private lemma pointwise_ie {n : ℕ} (hn : 1 ≤ n) {w : Fin (3 * n) → Fin 3}
    (hw : IsCubePath n w) :
    (if OnSurface n w then (1 : ℕ) else 0) +
      (∑ i : Fin 3, if OutStar i w then 1 else 0) +
      (∑ k : Fin 3, if InStar k w then 1 else 0) =
    ∑ p : Fin 3 × Fin 3, if p.1 ≠ p.2 ∧ Before p.1 p.2 w then 1 else 0 := by
  have hsurf := onSurface_iff_exists_before hn hw
  have hirr : ∀ i : Fin 3, ¬ Before i i w := before_irrefl hn hw
  have htr : ∀ i j k : Fin 3, Before i j w → Before j k w → Before i k w :=
    fun i j k => before_trans hn hw
  have h01_10 : ¬ (Before 0 1 w ∧ Before 1 0 w) := fun ⟨h1, h2⟩ => hirr 0 (htr 0 1 0 h1 h2)
  have h02_20 : ¬ (Before 0 2 w ∧ Before 2 0 w) := fun ⟨h1, h2⟩ => hirr 0 (htr 0 2 0 h1 h2)
  have h12_21 : ¬ (Before 1 2 w ∧ Before 2 1 w) := fun ⟨h1, h2⟩ => hirr 1 (htr 1 2 1 h1 h2)
  have h012 : Before 0 1 w → Before 1 2 w → Before 0 2 w := htr 0 1 2
  have h021 : Before 0 2 w → Before 2 1 w → Before 0 1 w := htr 0 2 1
  have h102 : Before 1 0 w → Before 0 2 w → Before 1 2 w := htr 1 0 2
  have h120 : Before 1 2 w → Before 2 0 w → Before 1 0 w := htr 1 2 0
  have h201 : Before 2 0 w → Before 0 1 w → Before 2 1 w := htr 2 0 1
  have h210 : Before 2 1 w → Before 1 0 w → Before 2 0 w := htr 2 1 0
  rw [hsurf]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, OutStar, InStar,
    forall_fin3, exists_fin3]
  by_cases b01 : Before 0 1 w <;> by_cases b10 : Before 1 0 w <;>
    by_cases b02 : Before 0 2 w <;> by_cases b20 : Before 2 0 w <;>
    by_cases b12 : Before 1 2 w <;> by_cases b21 : Before 2 1 w <;>
    simp_all

private lemma card_before {n : ℕ} (i j : Fin 3) (hij : i ≠ j) :
    ((univ : Finset (Fin (3 * n) → Fin 3)).filter (fun w => IsCubePath n w ∧ Before i j w)).card =
      Nat.choose (3 * n) n := by
  obtain ⟨k, hki, hkj, htot⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ d : Fin 3, d = i ∨ d = j ∨ d = k := by
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨2, by decide, by decide, fun d => by fin_cases d <;> simp⟩
    · exact ⟨1, by decide, by decide, fun d => by fin_cases d <;> simp⟩
    · exact ⟨2, by decide, by decide, fun d => by fin_cases d <;> simp⟩
    · exact ⟨0, by decide, by decide, fun d => by fin_cases d <;> simp⟩
    · exact ⟨1, by decide, by decide, fun d => by fin_cases d <;> simp⟩
    · exact ⟨0, by decide, by decide, fun d => by fin_cases d <;> simp⟩
  let S := (univ : Finset (Fin (3 * n) → Fin 3)).filter (fun w => IsCubePath n w ∧ Before i j w)
  let T := (univ : Finset (Fin (3 * n))).powersetCard n
  have hTcard : T.card = Nat.choose (3 * n) n := by simp [T, card_powersetCard]
  rw [← hTcard]
  refine Finset.card_bij (fun w _ => univ.filter (fun t : Fin (3 * n) => w t = k)) ?_ ?_ ?_
  · intro w hw
    simp only [S, mem_filter, mem_univ, true_and] at hw
    simp only [T, mem_powersetCard, subset_univ, true_and]
    exact hw.1 k
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [S, mem_filter, mem_univ, true_and] at hw₁ hw₂
    have hk_eq : ∀ t, w₁ t = k ↔ w₂ t = k := fun t => by
      have := Finset.ext_iff.mp heq t; simpa using this
    let R := univ.filter (fun t : Fin (3 * n) => w₁ t ≠ k)
    have hR_i : ∀ w, IsCubePath n w → Before i j w →
        (∀ t, w t = k ↔ w₁ t = k) →
        ∀ t ∈ R, w t = i ↔ (R.filter (fun s => s < t)).card < n := by
      intro w hw hbij hwk t ht
      have htk : w t ≠ k := fun h => (mem_filter.mp ht).2 ((hwk t).mp h)
      have htij : w t = i ∨ w t = j := by
        rcases htot (w t) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h htk
      have hcard_i : (R.filter (fun s => w s = i)).card = n := by
        have : R.filter (fun s => w s = i) = univ.filter (fun s => w s = i) := by
          ext s; simp [R]; intro hsi; rw [← hwk, hsi]; exact hki.symm
        rw [this, hw i]
      constructor
      · intro hti
        have hsub : R.filter (fun s => s < t) ⊂ R.filter (fun s => w s = i) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun s hs => ?_, fun heq' => ?_⟩
          · simp only [mem_filter] at hs ⊢
            refine ⟨hs.1, ?_⟩
            rcases htot (w s) with h | h | h
            · exact h
            · exact absurd (hbij t s hti h) (not_lt.mpr hs.2.le)
            · exact absurd ((hwk s).mp h) (mem_filter.mp hs.1).2
          · have : t ∈ R.filter (fun s => w s = i) := mem_filter.mpr ⟨ht, hti⟩
            rw [← heq'] at this
            exact lt_irrefl t (mem_filter.mp this).2
        exact lt_of_lt_of_eq (card_lt_card hsub) hcard_i
      · intro hlt
        rcases htij with hti | htj
        · exact hti
        · exfalso
          have hsub : R.filter (fun s => w s = i) ⊆ R.filter (fun s => s < t) := fun s hs => by
            simp only [mem_filter] at hs ⊢
            exact ⟨hs.1, hbij s t hs.2 htj⟩
          have := card_le_card hsub
          omega
    funext t
    by_cases htk : w₁ t = k
    · rw [htk, (hk_eq t).mp htk]
    · have htR : t ∈ R := mem_filter.mpr ⟨mem_univ t, htk⟩
      have h12i : w₁ t = i ↔ w₂ t = i :=
        (hR_i w₁ hw₁.1 hw₁.2 (fun _ => Iff.rfl) t htR).trans
          (hR_i w₂ hw₂.1 hw₂.2 (fun s => (hk_eq s).symm) t htR).symm
      by_cases hti : w₁ t = i
      · rw [hti, h12i.mp hti]
      · have ht1j : w₁ t = j := by
          rcases htot (w₁ t) with h | h | h
          · exact absurd h hti
          · exact h
          · exact absurd h htk
        have ht2j : w₂ t = j := by
          rcases htot (w₂ t) with h | h | h
          · exact absurd (h12i.mpr h) hti
          · exact h
          · exact absurd ((hk_eq t).mpr h) htk
        rw [ht1j, ht2j]
  · intro A hA
    simp only [T, mem_powersetCard, subset_univ, true_and] at hA
    let R := univ \ A
    have hRcard : R.card = 2 * n := by
      rw [card_sdiff, inter_univ, card_fin, hA]; omega
    let w : Fin (3 * n) → Fin 3 := fun t =>
      if t ∈ A then k else if (R.filter (fun s => s < t)).card < n then i else j
    have hw_k : univ.filter (fun t => w t = k) = A := by
      ext t
      simp only [mem_filter, mem_univ, true_and, w]
      by_cases ht : t ∈ A
      · simp [ht]
      · simp only [ht, if_false]; split_ifs <;> simp [hki.symm, hkj.symm]
    let e := R.orderIsoOfFin hRcard
    have hrank : ∀ r : Fin (2 * n), (R.filter (fun s => s < (e r).1)).card = r.1 := fun r => by
      have hset : R.filter (fun s => s < (e r).1) =
          (univ.filter (fun q : Fin (2 * n) => q.1 < r.1)).image (fun q => (e q).1) := by
        ext s
        simp only [mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨hsR, hslt⟩
          refine ⟨e.symm ⟨s, hsR⟩, e.lt_iff_lt.mp ?_, by simp⟩
          change (e (e.symm ⟨s, hsR⟩)).1 < (e r).1
          simpa using hslt
        · rintro ⟨q, hq, rfl⟩
          exact ⟨(e q).2, e.lt_iff_lt.mpr hq⟩
      rw [hset, card_image_of_injective _ (fun r₁ r₂ h => e.injective (Subtype.ext h)),
        card_lt_fin r.2.le]
    have hw_i : (univ.filter (fun t => w t = i)).card = n := by
      have hset : univ.filter (fun t => w t = i) =
          (univ.filter (fun r : Fin (2 * n) => r.1 < n)).image (fun r => (e r).1) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_image, w]
        constructor
        · intro hti
          have htA : t ∉ A := fun h => by simp [h, hki] at hti
          have htR : t ∈ R := mem_sdiff.mpr ⟨mem_univ t, htA⟩
          simp only [htA, if_false] at hti
          split_ifs at hti with hlt
          · refine ⟨e.symm ⟨t, htR⟩, ?_, by simp⟩
            have h1 := hrank (e.symm ⟨t, htR⟩)
            rw [e.apply_symm_apply] at h1
            exact h1 ▸ hlt
          · exact absurd hti hij.symm
        · rintro ⟨r, hr, rfl⟩
          have htA : (e r).1 ∉ A := (mem_sdiff.mp (e r).2).2
          simp [htA, hrank r, hr]
      rw [hset, card_image_of_injective _ (fun r₁ r₂ h => e.injective (Subtype.ext h)),
        card_lt_fin (by omega)]
    have hw_j : (univ.filter (fun t => w t = j)).card = n := by
      have h3 : (∑ d : Fin 3, (univ.filter (fun t : Fin (3 * n) => w t = d)).card) = 3 * n := by
        rw [← card_biUnion]
        · have : (univ : Finset (Fin 3)).biUnion (fun d => univ.filter (fun t => w t = d)) = univ := by
            ext t; simp
          rw [this, card_fin]
        · intro d₁ _ d₂ _ hne
          exact Finset.disjoint_filter.mpr fun t _ h1 h2 => hne (h1.symm.trans h2)
      have h3' : (∑ d : Fin 3, (univ.filter (fun t : Fin (3 * n) => w t = d)).card) =
          (univ.filter (fun t => w t = i)).card +
          (univ.filter (fun t => w t = j)).card +
          (univ.filter (fun t => w t = k)).card := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [Fin.sum_univ_three] at hij hki hkj ⊢ <;> omega
      rw [hw_i, hw_k, hA] at h3'; omega
    refine ⟨w, ?_, hw_k⟩
    simp only [S, mem_filter, mem_univ, true_and]
    refine ⟨fun d => ?_, fun a b ha hb => ?_⟩
    · rcases htot d with rfl | rfl | rfl
      · exact hw_i
      · exact hw_j
      · rw [hw_k]; exact hA
    · have ha' : (R.filter (fun s => s < a)).card < n := by
        simp only [w] at ha
        by_cases hA_a : a ∈ A
        · simp [hA_a, hki] at ha
        · simp only [hA_a, if_false] at ha
          split_ifs at ha with hlt
          · exact hlt
          · exact absurd ha hij.symm
      have hb' : ¬ (R.filter (fun s => s < b)).card < n := by
        simp only [w] at hb
        by_cases hA_b : b ∈ A
        · simp [hA_b, hkj] at hb
        · simp only [hA_b, if_false] at hb
          split_ifs at hb with hlt
          · exact absurd hb hij
          · exact hlt
      by_contra hle
      have hsub : R.filter (fun s => s < b) ⊆ R.filter (fun s => s < a) := fun s hs => by
        simp only [mem_filter] at hs ⊢
        exact ⟨hs.1, lt_of_lt_of_le hs.2 (not_lt.mp hle)⟩
      have := card_le_card hsub
      omega

private lemma card_outStar {n : ℕ} (i : Fin 3) :
    ((univ : Finset (Fin (3 * n) → Fin 3)).filter (fun w => IsCubePath n w ∧ OutStar i w)).card =
      Nat.choose (2 * n) n := by
  obtain ⟨j, k, hij, hik, hjk, htot⟩ :
      ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ d : Fin 3, d = i ∨ d = j ∨ d = k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide, fun d => by fin_cases d <;> simp⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun d => by fin_cases d <;> simp⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun d => by fin_cases d <;> simp⟩
  let S := (univ : Finset (Fin (3 * n) → Fin 3)).filter (fun w => IsCubePath n w ∧ OutStar i w)
  let T := (univ : Finset (Fin (2 * n))).powersetCard n
  have hTcard : T.card = Nat.choose (2 * n) n := by simp [T, card_powersetCard]
  rw [← hTcard]
  have hout_iff : ∀ w : Fin (3 * n) → Fin 3, IsCubePath n w →
      (OutStar i w ↔ ∀ t : Fin (3 * n), t.1 < n → w t = i) := by
    intro w hw
    constructor
    · intro hout t ht
      by_contra hne
      have hsub : univ.filter (fun s : Fin (3 * n) => w s = i) ⊆
          univ.filter (fun s : Fin (3 * n) => s.1 < t.1) := fun s hs => by
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        exact hout (w t) hne s t hs rfl
      have := card_le_card hsub
      rw [hw i, card_lt_fin t.2.le] at this; omega
    · intro hfirst d hd a b ha hb
      have hset : univ.filter (fun s : Fin (3 * n) => s.1 < n) =
          univ.filter (fun s : Fin (3 * n) => w s = i) :=
        Finset.eq_of_subset_of_card_le
          (fun s hs => by simp at hs ⊢; exact hfirst s hs)
          (by rw [hw i, card_lt_fin (by omega)])
      have ha_lt : a.1 < n := by
        have : a ∈ univ.filter (fun s : Fin (3 * n) => s.1 < n) := by rw [hset]; simp [ha]
        exact (mem_filter.mp this).2
      have hb_ge : n ≤ b.1 := by
        by_contra hlt; exact hd (hb.symm.trans (hfirst b (not_le.mp hlt)))
      omega
  refine Finset.card_bij
    (fun w _ => univ.filter (fun t : Fin (2 * n) => w ⟨n + t.1, by omega⟩ = j)) ?_ ?_ ?_
  · intro w hw
    simp only [S, mem_filter, mem_univ, true_and] at hw
    have hfirst := (hout_iff w hw.1).mp hw.2
    simp only [T, mem_powersetCard, subset_univ, true_and]
    refine Eq.trans ?_ (hw.1 j)
    refine Finset.card_bij (fun t _ => (⟨n + t.1, by omega⟩ : Fin (3 * n))) ?_ ?_ ?_
    · intro t ht; simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact ht
    · intro t₁ _ t₂ _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      have hs_ge : n ≤ s.1 := by
        by_contra hlt; exact hij ((hfirst s (not_le.mp hlt)).symm.trans hs)
      refine ⟨⟨s.1 - n, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [mem_filter, mem_univ, true_and]
      convert hs using 2; ext; dsimp; omega
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [S, mem_filter, mem_univ, true_and] at hw₁ hw₂
    have hf1 := (hout_iff w₁ hw₁.1).mp hw₁.2
    have hf2 := (hout_iff w₂ hw₂.1).mp hw₂.2
    funext s
    by_cases hs : s.1 < n
    · rw [hf1 s hs, hf2 s hs]
    · have hs_ge : n ≤ s.1 := not_lt.mp hs
      have hne_i : ∀ w, IsCubePath n w → OutStar i w → w s ≠ i := fun w hw hout hwi => by
        have hsub : univ.filter (fun t : Fin (3 * n) => t.1 < n) ⊂
            univ.filter (fun t : Fin (3 * n) => w t = i) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun t ht => by simp at ht ⊢; exact (hout_iff w hw).mp hout t ht, fun h => ?_⟩
          have : s ∈ univ.filter (fun t : Fin (3 * n) => t.1 < n) := by rw [h]; simp [hwi]
          exact hs (mem_filter.mp this).2
        have := card_lt_card hsub
        rw [hw i, card_lt_fin (by omega)] at this; omega
      let t : Fin (2 * n) := ⟨s.1 - n, by omega⟩
      have hst : (⟨n + t.1, by omega⟩ : Fin (3 * n)) = s := by ext; dsimp [t]; omega
      have hj_iff : w₁ s = j ↔ w₂ s = j := by
        have := Finset.ext_iff.mp heq t
        simp only [mem_filter, mem_univ, true_and, hst] at this; exact this
      rcases htot (w₁ s) with h1 | h1 | h1
      · exact absurd h1 (hne_i w₁ hw₁.1 hw₁.2)
      · rw [h1, hj_iff.mp h1]
      · rcases htot (w₂ s) with h2 | h2 | h2
        · exact absurd h2 (hne_i w₂ hw₂.1 hw₂.2)
        · exact absurd (hj_iff.mpr h2) (by rw [h1]; exact hjk.symm)
        · rw [h1, h2]
  · intro A hA
    simp only [T, mem_powersetCard, subset_univ, true_and] at hA
    let w : Fin (3 * n) → Fin 3 := fun s =>
      if h : s.1 < n then i else if ⟨s.1 - n, by omega⟩ ∈ A then j else k
    have hw_j_set : univ.filter (fun t : Fin (2 * n) => w ⟨n + t.1, by omega⟩ = j) = A := by
      ext t
      simp only [mem_filter, mem_univ, true_and, w]
      have hnot : ¬ (n + t.1 < n) := by omega
      simp only [hnot, dite_false, Nat.add_sub_cancel_left]
      split_ifs with ht <;> simp [ht, hjk.symm]
    refine ⟨w, ?_, hw_j_set⟩
    simp only [S, mem_filter, mem_univ, true_and]
    have hw_i : (univ.filter (fun s : Fin (3 * n) => w s = i)).card = n := by
      have hset : univ.filter (fun s : Fin (3 * n) => w s = i) =
          univ.filter (fun s : Fin (3 * n) => s.1 < n) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, w]
        by_cases hs : s.1 < n
        · simp [hs]
        · simp only [hs, dite_false]; split_ifs <;> simp [hij.symm, hik.symm, hs]
      rw [hset, card_lt_fin (by omega)]
    have hw_j : (univ.filter (fun s : Fin (3 * n) => w s = j)).card = n := by
      refine Eq.trans ?_ hA
      refine Finset.card_bij (fun s _ => (⟨s.1 - n, by omega⟩ : Fin (2 * n))) ?_ ?_ ?_
      · intro s hs
        simp only [mem_filter, mem_univ, true_and, w] at hs
        by_cases hlt : s.1 < n
        · simp [hlt, hij] at hs
        · simp only [hlt, dite_false] at hs
          split_ifs at hs with hmem
          · exact hmem
          · exact absurd hs hjk.symm
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [mem_filter, mem_univ, true_and, w] at hs₁ hs₂
        have h1 : ¬ s₁.1 < n := fun h => by simp [h, hij] at hs₁
        have h2 : ¬ s₂.1 < n := fun h => by simp [h, hij] at hs₂
        have := congrArg Fin.val heq; dsimp at this; ext; omega
      · intro t ht
        refine ⟨⟨n + t.1, by omega⟩, ?_, by ext; dsimp; omega⟩
        simp only [mem_filter, mem_univ, true_and, w]
        have hnot : ¬ (n + t.1 < n) := by omega
        simp [hnot, ht]
    have hw_k : (univ.filter (fun s : Fin (3 * n) => w s = k)).card = n := by
      have h3 : (∑ d : Fin 3, (univ.filter (fun t : Fin (3 * n) => w t = d)).card) = 3 * n := by
        rw [← card_biUnion]
        · have : (univ : Finset (Fin 3)).biUnion (fun d => univ.filter (fun t => w t = d)) = univ := by
            ext t; simp
          rw [this, card_fin]
        · intro d₁ _ d₂ _ hne
          exact Finset.disjoint_filter.mpr fun t _ h1 h2 => hne (h1.symm.trans h2)
      have h3' : (∑ d : Fin 3, (univ.filter (fun t : Fin (3 * n) => w t = d)).card) =
          (univ.filter (fun t => w t = i)).card +
          (univ.filter (fun t => w t = j)).card +
          (univ.filter (fun t => w t = k)).card := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp [Fin.sum_univ_three] at hij hik hjk ⊢ <;> omega
      omega
    have hcube : IsCubePath n w := fun d => by
      rcases htot d with rfl | rfl | rfl
      · exact hw_i
      · exact hw_j
      · exact hw_k
    exact ⟨hcube, (hout_iff w hcube).mpr fun s hs => by simp [w, hs]⟩

private lemma card_inStar {n : ℕ} (k : Fin 3) :
    ((univ : Finset (Fin (3 * n) → Fin 3)).filter (fun w => IsCubePath n w ∧ InStar k w)).card =
      Nat.choose (2 * n) n := by
  let rev : (Fin (3 * n) → Fin 3) → (Fin (3 * n) → Fin 3) :=
    fun w t => w ⟨3 * n - 1 - t.1, by omega⟩
  have hrev_inv : ∀ w, rev (rev w) = w := fun w => by
    funext t; simp only [rev]; congr 1; ext; dsimp; omega
  have hrev_cube : ∀ w, IsCubePath n w → IsCubePath n (rev w) := fun w hw d => by
    have hcard : (univ.filter (fun t : Fin (3 * n) => rev w t = d)).card =
        (univ.filter (fun t : Fin (3 * n) => w t = d)).card := by
      refine Finset.card_bij (fun t _ => (⟨3 * n - 1 - t.1, by omega⟩ : Fin (3 * n))) ?_ ?_ ?_
      · intro t ht; simp only [mem_filter, mem_univ, true_and, rev] at ht ⊢; exact ht
      · intro t₁ _ t₂ _ heq; ext; have := congrArg Fin.val heq; dsimp at this; omega
      · intro s hs
        refine ⟨⟨3 * n - 1 - s.1, by omega⟩, ?_, by ext; dsimp; omega⟩
        simp only [mem_filter, mem_univ, true_and, rev] at hs ⊢
        convert hs using 2; ext; dsimp; omega
    exact hcard.trans (hw d)
  rw [← card_outStar k]
  refine Finset.card_bij (fun w _ => rev w) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    refine ⟨hrev_cube w hw.1, fun j hj a b ha hb => ?_⟩
    have := hw.2 j hj ⟨3 * n - 1 - b.1, by omega⟩ ⟨3 * n - 1 - a.1, by omega⟩ hb ha
    dsimp at this; omega
  · intro w₁ _ w₂ _ heq
    rw [← hrev_inv w₁, ← hrev_inv w₂, heq]
  · intro w hw
    refine ⟨rev w, ?_, hrev_inv w⟩
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    refine ⟨hrev_cube w hw.1, fun i hi a b ha hb => ?_⟩
    have := hw.2 i hi ⟨3 * n - 1 - b.1, by omega⟩ ⟨3 * n - 1 - a.1, by omega⟩ hb ha
    dsimp at this; omega

private lemma closed_form (n : ℕ) (hn : 1 ≤ n) :
    surfacePathCount n = 6 * Nat.choose (3 * n) n - 6 * Nat.choose (2 * n) n := by
  let P := (univ : Finset (Fin (3 * n) → Fin 3)).filter (IsCubePath n)
  have hsum :
      (∑ w ∈ P, if OnSurface n w then (1 : ℕ) else 0) +
      (∑ w ∈ P, ∑ i : Fin 3, if OutStar i w then 1 else 0) +
      (∑ w ∈ P, ∑ k : Fin 3, if InStar k w then 1 else 0) =
      ∑ w ∈ P, ∑ p : Fin 3 × Fin 3, if p.1 ≠ p.2 ∧ Before p.1 p.2 w then 1 else 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w hw => pointwise_ie hn (mem_filter.mp hw).2
  have h1 : (∑ w ∈ P, if OnSurface n w then (1 : ℕ) else 0) = surfacePathCount n := by
    simp only [surfacePathCount, sum_boole, Nat.cast_id, P, filter_filter]
  have h2 : (∑ w ∈ P, ∑ i : Fin 3, if OutStar i w then 1 else 0) = 3 * Nat.choose (2 * n) n := by
    rw [sum_comm]
    have : ∀ i : Fin 3, (∑ w ∈ P, if OutStar i w then 1 else 0) = Nat.choose (2 * n) n := fun i => by
      simp only [sum_boole, Nat.cast_id, P, filter_filter]
      exact card_outStar i
    simp [this]
  have h3 : (∑ w ∈ P, ∑ k : Fin 3, if InStar k w then 1 else 0) = 3 * Nat.choose (2 * n) n := by
    rw [sum_comm]
    have : ∀ k : Fin 3, (∑ w ∈ P, if InStar k w then 1 else 0) = Nat.choose (2 * n) n := fun k => by
      simp only [sum_boole, Nat.cast_id, P, filter_filter]
      exact card_inStar k
    simp [this]
  have h4 : (∑ w ∈ P, ∑ p : Fin 3 × Fin 3, if p.1 ≠ p.2 ∧ Before p.1 p.2 w then 1 else 0) =
      6 * Nat.choose (3 * n) n := by
    rw [sum_comm]
    have hterm : ∀ p : Fin 3 × Fin 3,
        (∑ w ∈ P, if p.1 ≠ p.2 ∧ Before p.1 p.2 w then 1 else 0) =
          if p.1 ≠ p.2 then Nat.choose (3 * n) n else 0 := fun p => by
      by_cases hp : p.1 ≠ p.2
      · rw [if_pos hp]
        have hstep : ∀ w : Fin (3 * n) → Fin 3,
            (if p.1 ≠ p.2 ∧ Before p.1 p.2 w then (1 : ℕ) else 0) =
            if Before p.1 p.2 w then 1 else 0 := fun w => by simp [hp]
        simp only [hstep, sum_boole, Nat.cast_id, P, filter_filter]
        exact card_before p.1 p.2 hp
      · simp [hp]
    simp only [hterm, Fintype.sum_prod_type, Fin.sum_univ_three]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [ne_eq, not_true_eq_false, if_false, h01, h02, h10, h12, h20, h21,
      not_false_eq_true, if_true]
    omega
  rw [h1, h2, h3, h4] at hsum
  omega

private lemma choose_3n_succ (m : ℕ) :
    ((Nat.choose (3 * (m + 1)) (m + 1) : ℚ)) =
      (3 * (3 * (m : ℚ) + 2) * (3 * (m : ℚ) + 1) / ((2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1))) *
        (Nat.choose (3 * m) m : ℚ) := by
  have h5 : Nat.choose (3 * (m + 1)) (m + 1) * (m + 1) * (2 * m + 2) * (2 * m + 1) =
      (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * Nat.choose (3 * m) m := by
    have ha : 3 * (m + 1) = 3 * m + 3 := by omega
    rw [ha]
    have hb : Nat.choose (3 * m + 3) (m + 1) * (m + 1) = (3 * m + 3) * Nat.choose (3 * m + 2) m := by
      have := Nat.add_one_mul_choose_eq (3 * m + 2) m; linarith
    have hc : Nat.choose (3 * m + 2) m * (2 * m + 2) = (3 * m + 2) * Nat.choose (3 * m + 1) m := by
      have h := Nat.choose_mul_succ_eq (3 * m + 1) m
      have hsub : 3 * m + 1 + 1 - m = 2 * m + 2 := by omega
      rw [hsub] at h; linarith
    have hd : Nat.choose (3 * m + 1) m * (2 * m + 1) = (3 * m + 1) * Nat.choose (3 * m) m := by
      have h := Nat.choose_mul_succ_eq (3 * m) m
      have hsub : 3 * m + 1 - m = 2 * m + 1 := by omega
      rw [hsub] at h; linarith
    calc Nat.choose (3 * m + 3) (m + 1) * (m + 1) * (2 * m + 2) * (2 * m + 1)
      _ = (3 * m + 3) * (Nat.choose (3 * m + 2) m * (2 * m + 2)) * (2 * m + 1) := by
          rw [hb]; ring
      _ = (3 * m + 3) * (3 * m + 2) * (Nat.choose (3 * m + 1) m * (2 * m + 1)) := by
          rw [hc]; ring
      _ = (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * Nat.choose (3 * m) m := by
          rw [hd]; ring
  have h5q : ((Nat.choose (3 * (m + 1)) (m + 1) : ℚ)) * ((m : ℚ) + 1) * (2 * m + 2) * (2 * m + 1) =
      (3 * (m : ℚ) + 3) * (3 * m + 2) * (3 * m + 1) * (Nat.choose (3 * m) m : ℚ) := by
    exact_mod_cast h5
  have hd1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
  have hd3 : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  nlinarith

private lemma choose_2n_succ (m : ℕ) :
    ((Nat.choose (2 * (m + 1)) (m + 1) : ℚ)) =
      (2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1)) * (Nat.choose (2 * m) m : ℚ) := by
  have h : Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) =
      2 * (2 * m + 1) * Nat.choose (2 * m) m := by
    have ha : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [ha]
    have hb : Nat.choose (2 * m + 2) (m + 1) * (m + 1) = (2 * m + 2) * Nat.choose (2 * m + 1) m := by
      have := Nat.add_one_mul_choose_eq (2 * m + 1) m; linarith
    have hc : Nat.choose (2 * m + 1) m * (m + 1) = (2 * m + 1) * Nat.choose (2 * m) m := by
      have h' := Nat.choose_mul_succ_eq (2 * m) m
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub] at h'; linarith
    have hmul : (Nat.choose (2 * m + 2) (m + 1) * (m + 1)) * (m + 1) =
        (2 * (2 * m + 1) * Nat.choose (2 * m) m) * (m + 1) := by
      calc (Nat.choose (2 * m + 2) (m + 1) * (m + 1)) * (m + 1)
        _ = (2 * m + 2) * (Nat.choose (2 * m + 1) m * (m + 1)) := by rw [hb]; ring
        _ = (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [hc]
        _ = (2 * (2 * m + 1) * Nat.choose (2 * m) m) * (m + 1) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hmul
  have hq : ((Nat.choose (2 * (m + 1)) (m + 1) : ℚ)) * ((m : ℚ) + 1) =
      2 * (2 * (m : ℚ) + 1) * (Nat.choose (2 * m) m : ℚ) := by
    exact_mod_cast h
  have hd : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  linarith

private lemma surfacePathCount_cast (n : ℕ) (hn : 1 ≤ n) :
    (surfacePathCount n : ℚ) =
      6 * (Nat.choose (3 * n) n : ℚ) - 6 * (Nat.choose (2 * n) n : ℚ) := by
  rw [closed_form n hn]
  have hle : 6 * Nat.choose (2 * n) n ≤ 6 * Nat.choose (3 * n) n := by
    apply Nat.mul_le_mul_left
    exact Nat.choose_le_choose n (by omega)
  rw [Nat.cast_sub hle]
  push_cast
  ring

theorem main_proof : type_of% @OMA.S_oeis_a060774_c2.main := by
  refine ⟨closed_form, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    suffices hq :
        ((2 * ((m + 5 : ℕ) : ℚ) * (2 * (m + 5 : ℕ) - 1) * ((m + 5 : ℕ) - 1)) *
          (surfacePathCount (m + 5) : ℚ) +
        (((m + 5 : ℕ) - 1) * (13 * (m + 5 : ℕ) ^ 2 - 209 * (m + 5 : ℕ) + 258)) *
          (surfacePathCount (m + 4) : ℚ) +
        (2 * (-259 * (m + 5 : ℕ) ^ 3 + 1785 * (m + 5 : ℕ) ^ 2 - 3728 * (m + 5 : ℕ) + 2460)) *
          (surfacePathCount (m + 3) : ℚ) +
        (6 * (295 * (m + 5 : ℕ) ^ 3 - 2068 * (m + 5 : ℕ) ^ 2 + 4833 * (m + 5 : ℕ) - 3780)) *
          (surfacePathCount (m + 2) : ℚ) -
        (36 * (3 * (m + 5 : ℕ) - 10) * (2 * (m + 5 : ℕ) - 7) * (3 * (m + 5 : ℕ) - 11)) *
          (surfacePathCount (m + 1) : ℚ)) = 0 by
      have hsub : m + 5 - 1 = m + 4 ∧ m + 5 - 2 = m + 3 ∧ m + 5 - 3 = m + 2 ∧ m + 5 - 4 = m + 1 := by
        omega
      rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2]
      exact_mod_cast hq
    rw [surfacePathCount_cast (m + 5) (by omega), surfacePathCount_cast (m + 4) (by omega),
        surfacePathCount_cast (m + 3) (by omega), surfacePathCount_cast (m + 2) (by omega),
        surfacePathCount_cast (m + 1) (by omega)]
    rw [choose_3n_succ (m + 4), choose_3n_succ (m + 3), choose_3n_succ (m + 2), choose_3n_succ (m + 1)]
    rw [choose_2n_succ (m + 4), choose_2n_succ (m + 3), choose_2n_succ (m + 2), choose_2n_succ (m + 1)]
    push_cast
    field_simp
    ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    suffices hq :
        ((2 * ((m + 3 : ℕ) : ℚ) * ((m + 3 : ℕ) - 1) * (2 * (m + 3 : ℕ) - 1) *
          (11 * (m + 3 : ℕ) ^ 2 - 33 * (m + 3 : ℕ) + 24)) *
          (surfacePathCount (m + 3) : ℚ) -
        (((m + 3 : ℕ) - 1) * (473 * (m + 3 : ℕ) ^ 4 - 1892 * (m + 3 : ℕ) ^ 3 +
          2561 * (m + 3 : ℕ) ^ 2 - 1338 * (m + 3 : ℕ) + 216)) *
          (surfacePathCount (m + 2) : ℚ) +
        (6 * (3 * (m + 3 : ℕ) - 5) * (3 * (m + 3 : ℕ) - 4) * (2 * (m + 3 : ℕ) - 3) *
          (11 * (m + 3 : ℕ) ^ 2 - 11 * (m + 3 : ℕ) + 2)) *
          (surfacePathCount (m + 1) : ℚ)) = 0 by
      have hsub : m + 3 - 1 = m + 2 ∧ m + 3 - 2 = m + 1 := by omega
      rw [hsub.1, hsub.2]
      exact_mod_cast hq
    rw [surfacePathCount_cast (m + 3) (by omega), surfacePathCount_cast (m + 2) (by omega),
        surfacePathCount_cast (m + 1) (by omega)]
    rw [choose_3n_succ (m + 2), choose_3n_succ (m + 1)]
    rw [choose_2n_succ (m + 2), choose_2n_succ (m + 1)]
    push_cast
    field_simp
    ring

end OMA.P_oeis_a060774_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a060774_c2.main :=
  OMA.P_oeis_a060774_c2.main_proof
