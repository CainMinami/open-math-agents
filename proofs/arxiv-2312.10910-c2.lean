import OMAStatements.S_arxiv_2312_10910_c2

/-!
# Proof for `arxiv-2312.10910-c2`

Self-contained proof of all results in `OMA.S_arxiv_2312_10910_c2.main`:
- combinatorial lower bounds via `boundedVecs` (`(n + d).choose d`),
- explicit greedy forbidden bound and shift-invariant interval containment,
- mex characterization `greedyBh h (k + 1) = mex (forbiddenSet h k)`,
- exact formulas for `γ_0..γ_4` and `γ_5(h) ≥ h⁴/8 + h³/2` via nested interval-cover induction,
- Section 6 upper-bound recurrence for all `k ≥ 4` and exponential decay `2^k α_k ≤ M`.
-/

namespace OMA.P_arxiv_2312_10910_c2

open OMA.S_arxiv_2312_10910_c2 Finset BigOperators

/-! ## Section 1: Basic `IsBhSet` and `greedyBh` properties -/

lemma isBhSet_mono {h : ℕ} {A B : Set ℕ} (hAB : A ⊆ B) (hB : IsBhSet h B) : IsBhSet h A :=
  fun s t hs ht hAs hAt hsum =>
    hB s t hs ht (fun x hx => hAB (hAs x hx)) (fun x hx => hAB (hAt x hx)) hsum

lemma isBhSet_empty (h : ℕ) : IsBhSet h ∅ := by
  intro s t hs ht hAs hAt _
  have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => hAs x hx)
  have ht0 : t = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => hAt x hx)
  rw [hs0, ht0]

lemma isBhSet_singleton (h a : ℕ) : IsBhSet h {a} := by
  intro s t hs ht hAs hAt _
  have hs' : s = Multiset.replicate h a := by
    rw [← hs]
    exact Multiset.eq_replicate_card.mpr (fun x hx => Set.mem_singleton_iff.mp (hAs x hx))
  have ht' : t = Multiset.replicate h a := by
    rw [← ht]
    exact Multiset.eq_replicate_card.mpr (fun x hx => Set.mem_singleton_iff.mp (hAt x hx))
  rw [hs', ht']

lemma multiset_split_count (s : Multiset ℕ) (x : ℕ) :
    s = Multiset.replicate (s.count x) x + s.filter (· ≠ x) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      by_cases ha : a = x
      · subst ha
        simp only [Multiset.count_cons_self, Multiset.replicate_succ, Multiset.filter_cons,
          ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Multiset.cons_add]
        exact congrArg (Multiset.cons a) ih
      · simp only [Multiset.count_cons_of_ne (Ne.symm ha), Multiset.filter_cons, ne_eq, ha,
          not_false_eq_true, ↓reduceIte]
        simpa [Multiset.singleton_add, add_left_comm, add_comm] using congrArg (Multiset.cons a) ih

lemma isBhSet_insert_cancel_same {h x : ℕ} {S : Set ℕ} (hS : IsBhSet h S)
    {s t : Multiset ℕ} (hs : s.card = h) (ht : t.card = h)
    (hxs : ∀ y ∈ s, y ∈ insert x S) (hxt : ∀ y ∈ t, y ∈ insert x S)
    (hsum : s.sum = t.sum) (hcnt : s.count x = t.count x) : s = t := by
  set c := s.count x
  set s' := s.filter (· ≠ x)
  set t' := t.filter (· ≠ x)
  have hs_split : s = Multiset.replicate c x + s' := multiset_split_count s x
  have ht_split : t = Multiset.replicate c x + t' := by
    rw [show c = t.count x from hcnt]; exact multiset_split_count t x
  have hcard_s' : s'.card = h - c := by
    have := congrArg Multiset.card hs_split
    simp only [hs, Multiset.card_add, Multiset.card_replicate] at this
    omega
  have hcard_t' : t'.card = h - c := by
    have := congrArg Multiset.card ht_split
    simp only [ht, Multiset.card_add, Multiset.card_replicate] at this
    omega
  have hsum' : s'.sum = t'.sum := by
    have hs1 := congrArg Multiset.sum hs_split
    have ht1 := congrArg Multiset.sum ht_split
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs1 ht1
    omega
  have hs'S : ∀ y ∈ s', y ∈ S := by
    intro y hy
    have hmem := (Multiset.mem_filter.mp hy)
    rcases hxs y hmem.1 with rfl | hS'
    · exact absurd rfl hmem.2
    · exact hS'
  have ht'S : ∀ y ∈ t', y ∈ S := by
    intro y hy
    have hmem := (Multiset.mem_filter.mp hy)
    rcases hxt y hmem.1 with rfl | hS'
    · exact absurd rfl hmem.2
    · exact hS'
  by_cases hSempty : S = ∅
  · subst hSempty
    have hs0 : s' = 0 := Multiset.eq_zero_of_forall_notMem (fun y hy => hs'S y hy)
    have ht0 : t' = 0 := Multiset.eq_zero_of_forall_notMem (fun y hy => ht'S y hy)
    rw [hs_split, ht_split, hs0, ht0]
  · obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hSempty
    have hc_le : c ≤ h := by
      have := congrArg Multiset.card hs_split
      simp only [hs, Multiset.card_add, Multiset.card_replicate] at this
      omega
    have heq := hS (s' + Multiset.replicate c y₀) (t' + Multiset.replicate c y₀)
      (by simp [hcard_s']; omega) (by simp [hcard_t']; omega)
      (by
        intro y hy
        rcases Multiset.mem_add.mp hy with h1 | h2
        · exact hs'S y h1
        · rw [Multiset.eq_of_mem_replicate h2]; exact hy₀)
      (by
        intro y hy
        rcases Multiset.mem_add.mp hy with h1 | h2
        · exact ht'S y h1
        · rw [Multiset.eq_of_mem_replicate h2]; exact hy₀)
      (by simp [hsum'])
    have hs'eq : s' = t' := add_right_cancel heq
    rw [hs_split, ht_split, hs'eq]

lemma multiset_sum_le_card_mul {s : Multiset ℕ} {m : ℕ} (hm : ∀ y ∈ s, y ≤ m) :
    s.sum ≤ s.card * m := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.sum_cons, Multiset.card_cons]
      have ha : a ≤ m := hm a (Multiset.mem_cons_self a s)
      have hs : s.sum ≤ s.card * m := ih (fun y hy => hm y (Multiset.mem_cons_of_mem hy))
      nlinarith

lemma isBhSet_insert_large {h m : ℕ} {S : Set ℕ} (_hh : 1 ≤ h) (hS : IsBhSet h S)
    (hm : ∀ y ∈ S, y ≤ m) : IsBhSet h (insert (h * m + 1) S) := by
  set x := h * m + 1
  intro s t hs ht hxs hxt hsum
  by_cases hcnt : s.count x = t.count x
  · exact isBhSet_insert_cancel_same hS hs ht hxs hxt hsum hcnt
  · exfalso
    have aux : ∀ u v : Multiset ℕ, u.card = h → v.card = h →
        (∀ y ∈ u, y ∈ insert x S) → (∀ y ∈ v, y ∈ insert x S) →
        u.sum = v.sum → v.count x < u.count x → False := by
      intro u v hu hv hxu hxv huv hlt
      set cu := u.count x
      set cv := v.count x
      set u' := u.filter (· ≠ x)
      set v' := v.filter (· ≠ x)
      have hu_sp : u = Multiset.replicate cu x + u' := multiset_split_count u x
      have hv_sp : v = Multiset.replicate cv x + v' := multiset_split_count v x
      have hsum_eq : cu * x + u'.sum = cv * x + v'.sum := by
        have h1 := congrArg Multiset.sum hu_sp
        have h2 := congrArg Multiset.sum hv_sp
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h1 h2
        omega
      have hv'_le : v'.sum ≤ v'.card * m := multiset_sum_le_card_mul (fun y hy => by
        have hm' := Multiset.mem_filter.mp hy
        rcases hxv y hm'.1 with rfl | hyS
        · exact absurd rfl hm'.2
        · exact hm y hyS)
      have hv'_card : v'.card ≤ h := by
        have := congrArg Multiset.card hv_sp
        simp only [hv, Multiset.card_add, Multiset.card_replicate] at this
        omega
      have hle1 : (cu - cv) * x ≤ v'.sum := by
        have : (cu - cv) * x + cv * x = cu * x := by
          rw [← add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
        omega
      have hx_le : x ≤ (cu - cv) * x := Nat.le_mul_of_pos_left x (by omega)
      have hv'_hm : v'.sum ≤ h * m := le_trans hv'_le (Nat.mul_le_mul_right m hv'_card)
      omega
    rcases lt_or_gt_of_ne hcnt with hlt | hgt
    · exact aux t s ht hs hxt hxs hsum.symm hlt
    · exact aux s t hs ht hxs hxt hsum hgt

lemma greedyBh_zero (h : ℕ) : greedyBh h 0 = 0 := rfl

lemma greedyBhPair_snd (h k : ℕ) :
    (greedyBhPair h k).2 = {y | ∃ i ≤ k, y = greedyBh h i} := by
  induction k with
  | zero =>
      ext y; simp [greedyBhPair, greedyBh]
  | succ k ih =>
      ext y
      have hfst : nextBh h (greedyBhPair h k).1 (greedyBhPair h k).2 = greedyBh h (k + 1) := rfl
      change (y = nextBh h (greedyBhPair h k).1 (greedyBhPair h k).2 ∨ y ∈ (greedyBhPair h k).2) ↔
        ∃ i ≤ k + 1, y = greedyBh h i
      rw [hfst, ih]
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨k + 1, le_rfl, rfl⟩
        · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases eq_or_lt_of_le hi with rfl | hlt
        · left; rfl
        · right; exact ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩

lemma greedyBh_succ_eq (h k : ℕ) :
    greedyBh h (k + 1) = nextBh h (greedyBh h k) {y | ∃ i ≤ k, y = greedyBh h i} := by
  simp [greedyBh, greedyBhPair, greedyBhPair_snd]

lemma greedyBh_spec {h : ℕ} (hh : 1 ≤ h) :
    ∀ k : ℕ,
      (∀ i < k, greedyBh h i < greedyBh h (i + 1)) ∧
      IsBhSet h {y | ∃ i ≤ k, y = greedyBh h i} := by
  intro k
  induction k with
  | zero =>
      refine ⟨fun i hi => by omega, ?_⟩
      convert isBhSet_singleton h 0 using 1
      ext y
      simp [greedyBh, greedyBhPair]
  | succ k ih =>
      obtain ⟨hmono, hbh⟩ := ih
      have hbound : ∀ y ∈ ({y | ∃ i ≤ k, y = greedyBh h i} : Set ℕ), y ≤ greedyBh h k := by
        rintro y ⟨i, hi, rfl⟩
        clear hbh
        induction k with
        | zero =>
            have : i = 0 := by omega
            subst this; exact le_rfl
        | succ k' ihk =>
            rcases eq_or_lt_of_le hi with rfl | hlt
            · exact le_rfl
            · exact le_trans (ihk (fun j hj => hmono j (by omega)) (by omega))
                (le_of_lt (hmono k' (by omega)))
      have hex : ∃ x : ℕ, greedyBh h k < x ∧
          IsBhSet h (insert x {y | ∃ i ≤ k, y = greedyBh h i}) :=
        ⟨h * greedyBh h k + 1, by nlinarith, isBhSet_insert_large hh hbh hbound⟩
      open scoped Classical in
      have hspec : greedyBh h k < greedyBh h (k + 1) ∧
          IsBhSet h (insert (greedyBh h (k + 1)) {y | ∃ i ≤ k, y = greedyBh h i}) := by
        rw [greedyBh_succ_eq]
        unfold nextBh
        rw [dif_pos hex]
        exact Nat.find_spec hex
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
        · exact hspec.1
        · exact hmono i hlt
      · convert hspec.2 using 1
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rcases eq_or_lt_of_le hi with rfl | hlt
          · left; rfl
          · right; exact ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨k + 1, le_rfl, rfl⟩
          · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩

lemma greedyBh_strictMono {h : ℕ} (hh : 1 ≤ h) : StrictMono (greedyBh h) :=
  strictMono_nat_of_lt_succ (fun k => (greedyBh_spec hh (k + 1)).1 k (Nat.lt_succ_self k))

lemma greedyBh_isBhSet {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    IsBhSet h {y | ∃ i ≤ k, y = greedyBh h i} :=
  (greedyBh_spec hh k).2

lemma greedyBh_min {h k x : ℕ} (hh : 1 ≤ h)
    (h1 : greedyBh h k < x) (h2 : x < greedyBh h (k + 1)) :
    ¬ IsBhSet h (insert x {y | ∃ i ≤ k, y = greedyBh h i}) := by
  have hbh := greedyBh_isBhSet hh k
  have hbound : ∀ y ∈ ({y | ∃ i ≤ k, y = greedyBh h i} : Set ℕ), y ≤ greedyBh h k := by
    rintro y ⟨i, hi, rfl⟩
    exact (greedyBh_strictMono hh).monotone hi
  have hex : ∃ z : ℕ, greedyBh h k < z ∧
      IsBhSet h (insert z {y | ∃ i ≤ k, y = greedyBh h i}) :=
    ⟨h * greedyBh h k + 1, by nlinarith, isBhSet_insert_large hh hbh hbound⟩
  open scoped Classical in
  intro hx
  rw [greedyBh_succ_eq] at h2
  unfold nextBh at h2
  rw [dif_pos hex] at h2
  exact Nat.find_min hex h2 ⟨h1, hx⟩

lemma greedyBh_succ_le_mul_add_one {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    greedyBh h (k + 1) ≤ h * greedyBh h k + 1 := by
  have hbh := greedyBh_isBhSet hh k
  have hbound : ∀ y ∈ ({y | ∃ i ≤ k, y = greedyBh h i} : Set ℕ), y ≤ greedyBh h k := by
    rintro y ⟨i, hi, rfl⟩
    exact (greedyBh_strictMono hh).monotone hi
  have hex : ∃ z : ℕ, greedyBh h k < z ∧
      IsBhSet h (insert z {y | ∃ i ≤ k, y = greedyBh h i}) :=
    ⟨h * greedyBh h k + 1, by nlinarith, isBhSet_insert_large hh hbh hbound⟩
  open scoped Classical in
  rw [greedyBh_succ_eq]
  unfold nextBh
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨by nlinarith, isBhSet_insert_large hh hbh hbound⟩

lemma greedyBh_one {h : ℕ} (hh : 1 ≤ h) : greedyBh h 1 = 1 := by
  have hpos : 0 < greedyBh h 1 := by
    have := (greedyBh_strictMono hh) (show 0 < 1 by omega)
    simpa [greedyBh_zero] using this
  by_contra hne
  have hgt : 1 < greedyBh h 1 := by omega
  have hnot := greedyBh_min (h := h) (k := 0) (x := 1) hh (by simp [greedyBh_zero]) hgt
  apply hnot
  intro s t hs ht hxs hxt hsum
  have h01 : ∀ u : Multiset ℕ, (∀ y ∈ u, y ∈ insert 1 {y | ∃ i ≤ 0, y = greedyBh h i}) →
      u = Multiset.replicate (u.count 0) 0 + Multiset.replicate (u.count 1) 1 := by
    intro u hu
    ext y
    by_cases hy0 : y = 0
    · subst hy0; simp [Multiset.count_replicate]
    · by_cases hy1 : y = 1
      · subst hy1; simp [Multiset.count_replicate]
      · simp only [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hy0),
          if_neg (Ne.symm hy1), add_zero]
        exact Multiset.count_eq_zero.mpr fun hmem => by
          rcases hu y hmem with h1 | ⟨i, hi, hi'⟩
          · exact hy1 h1
          · have : i = 0 := by omega
            subst this; exact hy0 (by simpa [greedyBh_zero] using hi')
  have hs' := h01 s hxs
  have ht' := h01 t hxt
  have hc1 : s.count 1 = t.count 1 := by
    have h1 := congrArg Multiset.sum hs'
    have h2 := congrArg Multiset.sum ht'
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_zero, zero_add,
      mul_one] at h1 h2
    omega
  have hc0 : s.count 0 = t.count 0 := by
    have h1 := congrArg Multiset.card hs'
    have h2 := congrArg Multiset.card ht'
    simp only [hs, ht, Multiset.card_add, Multiset.card_replicate] at h1 h2
    omega
  rw [hs', ht', hc0, hc1]

/-! ## Section 2: `boundedVecs` and combinatorial lower bounds -/

/-- The finite set of `d`-tuples in `ℕ` whose sum is at most `n`. -/
def boundedVecs (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (n + 1)).filter fun f => (∑ i, f i) ≤ n

lemma mem_boundedVecs {d n : ℕ} {f : Fin d → ℕ} :
    f ∈ boundedVecs d n ↔ (∑ i, f i) ≤ n := by
  simp only [boundedVecs, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro hsum i
  have hi : f i ≤ ∑ j, f j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma sum_range_add_choose_eq (n d : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (m + d).choose d = (n + d + 1).choose (d + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : n + 1 + d + 1 = (n + d + 1) + 1 := by omega
      have h2 : n + 1 + d = n + d + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ (n + d + 1) d, add_comm]

lemma card_boundedVecs (d n : ℕ) : (boundedVecs d n).card = (n + d).choose d := by
  induction d generalizing n with
  | zero =>
      have : boundedVecs 0 n = {Fin.elim0} := by
        ext f
        simp only [mem_boundedVecs, mem_singleton]
        exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => by simp⟩
      simp [this]
  | succ d ih =>
      have hbij : (boundedVecs (d + 1) n).card =
          ∑ a ∈ Finset.range (n + 1), (boundedVecs d (n - a)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun f _ => ⟨f 0, fun i => f i.succ⟩) ?_ ?_ ?_
        · intro f hf
          rw [mem_boundedVecs, Fin.sum_univ_succ] at hf
          simp only [mem_sigma, mem_range, mem_boundedVecs]
          exact ⟨by omega, by omega⟩
        · intro f₁ _ f₂ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          funext i
          refine Fin.cases heq.1 (fun j => congrFun heq.2 j) i
        · rintro ⟨a, g⟩ hmem
          simp only [mem_sigma, mem_range, mem_boundedVecs] at hmem
          refine ⟨Fin.cons a g, ?_, ?_⟩
          · rw [mem_boundedVecs, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
          · simp [Fin.cons_zero, Fin.cons_succ]
      rw [hbij]
      have hsub : ∑ a ∈ Finset.range (n + 1), (boundedVecs d (n - a)).card =
          ∑ a ∈ Finset.range (n + 1), (n - a + d).choose d :=
        Finset.sum_congr rfl fun a _ => ih (n - a)
      rw [hsub]
      have hrev : ∑ a ∈ Finset.range (n + 1), (n - a + d).choose d =
          ∑ m ∈ Finset.range (n + 1), (m + d).choose d := by
        refine Finset.sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
        · intro a ha; simp only [mem_range] at ha ⊢; omega
        · intro a₁ ha₁ a₂ ha₂ heq; simp only [mem_range] at ha₁ ha₂; omega
        · intro m hm; simp only [mem_range] at hm
          exact ⟨n - m, by simp only [mem_range]; omega, by omega⟩
        · intro _ _; rfl
      rw [hrev, sum_range_add_choose_eq, Nat.add_assoc]

/-- Convert a bounded count vector `f : Fin k → ℕ` (with `∑ f ≤ h`) to a multiset of size `h`
supported on `{a 0, …, a k}`. -/
def vecToMultiset (h k : ℕ) (a : ℕ → ℕ) (f : Fin k → ℕ) : Multiset ℕ :=
  Multiset.replicate (h - ∑ i, f i) (a 0) +
    ∑ i : Fin k, Multiset.replicate (f i) (a (i.val + 1))

lemma vecToMultiset_card {h k : ℕ} {a : ℕ → ℕ} {f : Fin k → ℕ} (hf : ∑ i, f i ≤ h) :
    (vecToMultiset h k a f).card = h := by
  simp only [vecToMultiset, Multiset.card_add, Multiset.card_replicate]
  have hsum : (∑ i : Fin k, Multiset.replicate (f i) (a (i.val + 1))).card = ∑ i, f i := by
    rw [Multiset.card_sum]
    simp [Multiset.card_replicate]
  rw [hsum]; omega

lemma vecToMultiset_mem {h k : ℕ} {a : ℕ → ℕ} {A : Set ℕ}
    (haA : ∀ i ≤ k, a i ∈ A) (f : Fin k → ℕ) :
    ∀ x ∈ vecToMultiset h k a f, x ∈ A := by
  intro x hx
  simp only [vecToMultiset, Multiset.mem_add] at hx
  rcases hx with h0 | h1
  · rw [Multiset.eq_of_mem_replicate h0]
    exact haA 0 (Nat.zero_le k)
  · rw [Multiset.mem_sum] at h1
    obtain ⟨i, _, hi⟩ := h1
    rw [Multiset.eq_of_mem_replicate hi]
    exact haA (i.val + 1) i.isLt

lemma vecToMultiset_sum {h k : ℕ} {a : ℕ → ℕ} {f : Fin k → ℕ} :
    (vecToMultiset h k a f).sum =
      (h - ∑ i, f i) * a 0 + ∑ i : Fin k, f i * a (i.val + 1) := by
  simp only [vecToMultiset, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
    Multiset.sum_sum]

lemma vecToMultiset_count_succ {h k : ℕ} {a : ℕ → ℕ} (ha : StrictMono a)
    (f : Fin k → ℕ) (j : Fin k) :
    (vecToMultiset h k a f).count (a (j.val + 1)) = f j := by
  have h0 : a (j.val + 1) ≠ a 0 := fun heq => by
    have := ha.injective heq; omega
  simp only [vecToMultiset, Multiset.count_add, Multiset.count_replicate, if_neg h0.symm, zero_add]
  rw [Multiset.count_sum']
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : a (i.val + 1) ≠ a (j.val + 1) := fun heq =>
      hij (Fin.ext (by have := ha.injective heq; omega))
    simp [Multiset.count_replicate, hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma lem_combinatorics_lower (h k : ℕ) (_hh : 1 ≤ h) (A : Set ℕ) (hA : IsBhSet h A)
    (a : ℕ → ℕ) (ha : StrictMono a) (haA : ∀ i ≤ k, a i ∈ A) :
    (k + h).choose k - 1 ≤ h * (a k - a 0) := by
  have hcard_le : (boundedVecs k h).card ≤ (Finset.Icc (h * a 0) (h * a k)).card := by
    refine Finset.card_le_card_of_injOn (fun f => (vecToMultiset h k a f).sum) ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, mem_boundedVecs] at hf
      simp only [Finset.mem_coe, Finset.mem_Icc]
      rw [vecToMultiset_sum]
      constructor
      · calc h * a 0 = (h - ∑ i, f i) * a 0 + (∑ i, f i) * a 0 := by
              rw [← add_mul, Nat.sub_add_cancel hf]
          _ = (h - ∑ i, f i) * a 0 + ∑ i : Fin k, f i * a 0 := by rw [Finset.sum_mul]
          _ ≤ (h - ∑ i, f i) * a 0 + ∑ i : Fin k, f i * a (i.val + 1) :=
              Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
                Nat.mul_le_mul_left _ (ha.monotone (Nat.zero_le _))) _
      · calc (h - ∑ i, f i) * a 0 + ∑ i : Fin k, f i * a (i.val + 1)
            ≤ (h - ∑ i, f i) * a k + ∑ i : Fin k, f i * a k :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (ha.monotone (Nat.zero_le k)))
                (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (ha.monotone i.isLt))
          _ = (h - ∑ i, f i) * a k + (∑ i, f i) * a k := by rw [Finset.sum_mul]
          _ = h * a k := by rw [← add_mul, Nat.sub_add_cancel hf]
    · intro f₁ hf₁ f₂ hf₂ hsum
      rw [Finset.mem_coe, mem_boundedVecs] at hf₁ hf₂
      have hm := hA (vecToMultiset h k a f₁) (vecToMultiset h k a f₂)
        (vecToMultiset_card hf₁) (vecToMultiset_card hf₂)
        (vecToMultiset_mem haA f₁) (vecToMultiset_mem haA f₂) hsum
      ext j
      have hc := congrArg (Multiset.count (a (j.val + 1))) hm
      simpa [vecToMultiset_count_succ ha] using hc
  rw [card_boundedVecs, Nat.card_Icc] at hcard_le
  have hcho : (h + k).choose k = (k + h).choose k := by rw [add_comm]
  have ha0k : h * a 0 ≤ h * a k := Nat.mul_le_mul_left h (ha.monotone (Nat.zero_le k))
  rw [hcho] at hcard_le
  rw [Nat.mul_sub]
  omega

lemma lem_combinatorics (h k : ℕ) (hh : 1 ≤ h) :
    (k + h).choose k - 1 ≤ h * greedyBh h k := by
  have := lem_combinatorics_lower h k hh {y | ∃ i ≤ k, y = greedyBh h i}
    (greedyBh_isBhSet hh k) (greedyBh h) (greedyBh_strictMono hh) (fun i hi => ⟨i, hi, rfl⟩)
  simpa [greedyBh_zero] using this

lemma ascFactorial_ge_pow_and_fact {h k : ℕ} (hh : 1 ≤ h) :
    h ^ k ≤ (h + 1).ascFactorial k ∧ (k + 1).factorial ≤ (h + 1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.ascFactorial_succ, pow_succ]
      constructor
      · have h1 : h ≤ h + 1 + k := by omega
        calc h ^ k * h ≤ (h + 1).ascFactorial k * (h + 1 + k) := Nat.mul_le_mul ih.1 h1
          _ = (h + 1 + k) * (h + 1).ascFactorial k := mul_comm _ _
      · rw [Nat.factorial_succ]
        have h2 : k + 2 ≤ h + 1 + k := by omega
        exact Nat.mul_le_mul h2 ih.2

lemma parent_stmt (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) (A : Set ℕ) (hA : IsBhSet h A)
    (a : ℕ → ℕ) (ha : StrictMono a) (ha0 : a 0 = 0) (haA : ∀ i ≤ k, a i ∈ A) :
    h ^ (k - 1) ≤ k.factorial * a k := by
  have hcl := lem_combinatorics_lower h k hh A hA a ha haA
  rw [ha0, Nat.sub_zero] at hcl
  have hmul : k.factorial * ((k + h).choose k - 1) ≤ k.factorial * (h * a k) :=
    Nat.mul_le_mul_left _ hcl
  have hchoose_pos : 1 ≤ (k + h).choose k := Nat.choose_pos (by omega)
  have hchoose_fact : (k + h).choose k * k.factorial = (h + 1).ascFactorial k := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose']
    have : h + 1 + k - 1 = k + h := by omega
    rw [this, mul_comm]
  have hstep : h * h ^ (k - 1) + k.factorial ≤ (h + 1).ascFactorial k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one, Nat.ascFactorial_succ]
    obtain ⟨hpow, hfact⟩ := ascFactorial_ge_pow_and_fact (h := h) (k := m) hh
    have hsplit : (h + 1 + m) * (h + 1).ascFactorial m =
        h * (h + 1).ascFactorial m + (m + 1) * (h + 1).ascFactorial m := by ring
    rw [hsplit]
    have h1 : h * h ^ m ≤ h * (h + 1).ascFactorial m := Nat.mul_le_mul_left h hpow
    have h2 : (m + 1).factorial ≤ (m + 1) * (h + 1).ascFactorial m := by
      exact le_trans hfact (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.add_le_add h1 h2
  have hfinal : h * h ^ (k - 1) ≤ h * (k.factorial * a k) := by
    have hlhs : k.factorial * ((k + h).choose k - 1) + k.factorial = (h + 1).ascFactorial k := by
      rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by
        calc k.factorial = k.factorial * 1 := (mul_one _).symm
          _ ≤ k.factorial * (k + h).choose k := Nat.mul_le_mul_left _ hchoose_pos),
        mul_comm, hchoose_fact]
    have hrhs : k.factorial * (h * a k) = h * (k.factorial * a k) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hfinal (by omega)

/-! ## Section 3: Lemma `greedy forbiddens` -/

lemma card_pos_on_support_bounded {k : ℕ} (A : Finset (Fin k)) (M N : ℕ) (hA : A.card = M) :
    ((boundedVecs k N).filter fun f => (∀ i, f i ≠ 0 ↔ i ∈ A)).card =
      if M ≤ N then N.choose M else 0 := by
  by_cases hMN : M ≤ N
  · rw [if_pos hMN]
    have he : ∃ e : Fin M ≃ {i : Fin k // i ∈ A}, True := by
      refine ⟨(Fintype.equivFinOfCardEq (by simp [hA])).symm, trivial⟩
    obtain ⟨e, _⟩ := he
    have hbij : ((boundedVecs k N).filter fun f => (∀ i, f i ≠ 0 ↔ i ∈ A)).card =
        (boundedVecs M (N - M)).card := by
      refine Finset.card_bij (fun f _ j => f (e j).1 - 1) ?_ ?_ ?_
      · intro f hf
        simp only [mem_filter, mem_boundedVecs] at hf ⊢
        have hpos : ∀ j : Fin M, 1 ≤ f (e j).1 := fun j =>
          Nat.pos_of_ne_zero ((hf.2 (e j).1).mpr (e j).2)
        have hsumA : ∑ j : Fin M, f (e j).1 = ∑ i : Fin k, f i := by
          have h1 : ∑ j : Fin M, f (e j).1 = ∑ i : {i : Fin k // i ∈ A}, f i.1 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
          rw [h1, Finset.sum_coe_sort]
          exact Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => by
            by_contra hne; exact hi ((hf.2 i).mp hne))
        have hsub : ∑ j : Fin M, (f (e j).1 - 1) + M = ∑ j : Fin M, f (e j).1 := by
          have := Finset.sum_add_distrib (s := Finset.univ)
            (f := fun j : Fin M => f (e j).1 - 1) (g := fun _ : Fin M => 1)
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at this
          rw [← this]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hpos j)
        omega
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [mem_filter, mem_boundedVecs] at hf₁ hf₂
        ext i
        by_cases hi : i ∈ A
        · set j := e.symm ⟨i, hi⟩
          have hj : (e j).1 = i := by simp [j]
          have h1 := congrFun heq j
          rw [hj] at h1
          have hp1 : 1 ≤ f₁ i := Nat.pos_of_ne_zero ((hf₁.2 i).mpr hi)
          have hp2 : 1 ≤ f₂ i := Nat.pos_of_ne_zero ((hf₂.2 i).mpr hi)
          omega
        · have hz1 : f₁ i = 0 := not_not.mp fun h => hi ((hf₁.2 i).mp h)
          have hz2 : f₂ i = 0 := not_not.mp fun h => hi ((hf₂.2 i).mp h)
          rw [hz1, hz2]
      · intro g hg
        rw [mem_boundedVecs] at hg
        let f : Fin k → ℕ := fun i =>
          if hi : i ∈ A then g (e.symm ⟨i, hi⟩) + 1 else 0
        refine ⟨f, ?_, ?_⟩
        · simp only [mem_filter, mem_boundedVecs]
          refine ⟨?_, ?_⟩
          · have hsum_f : ∑ i : Fin k, f i = ∑ i ∈ A, f i := by
              symm
              exact Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => by simp [f, hi])
            rw [hsum_f, ← Finset.sum_coe_sort]
            have h1 : ∑ i : {i : Fin k // i ∈ A}, f i.1 = ∑ j : Fin M, (g j + 1) := by
              rw [← Fintype.sum_equiv e (fun j => g j + 1) (fun i => f i.1) (fun j => by
                simp [f, (e j).2])]
            rw [h1, Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
            omega
          · intro i
            by_cases hi : i ∈ A
            · simp [f, hi]
            · simp [f, hi]
        · ext j
          simp [f, (e j).2]
    rw [hbij, card_boundedVecs]
    congr 1; omega
  · rw [if_neg hMN, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf hsupp
    rw [mem_boundedVecs] at hf
    have hge : M ≤ ∑ i : Fin k, f i := by
      calc M = A.card := hA.symm
        _ = ∑ _i ∈ A, 1 := by simp
        _ ≤ ∑ i ∈ A, f i := Finset.sum_le_sum fun i hi =>
            Nat.pos_of_ne_zero ((hsupp i).mpr hi)
        _ ≤ ∑ i : Fin k, f i :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ A)
    omega

lemma card_support_subset_bounded {k : ℕ} (B : Finset (Fin k)) (N : ℕ) :
    ((boundedVecs k N).filter fun f => ∀ i, f i ≠ 0 → i ∈ B).card =
      (B.card + N).choose N := by
  have he : ∃ e : Fin B.card ≃ {i : Fin k // i ∈ B}, True :=
    ⟨(Fintype.equivFinOfCardEq (by simp)).symm, trivial⟩
  obtain ⟨e, _⟩ := he
  have hbij : ((boundedVecs k N).filter fun f => ∀ i, f i ≠ 0 → i ∈ B).card =
      (boundedVecs B.card N).card := by
    refine Finset.card_bij (fun f _ j => f (e j).1) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_boundedVecs] at hf ⊢
      calc ∑ j : Fin B.card, f (e j).1
          = ∑ i : {i : Fin k // i ∈ B}, f i.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ i ∈ B, f i := Finset.sum_coe_sort B f
        _ ≤ ∑ i : Fin k, f i := Finset.sum_le_sum_of_subset (Finset.subset_univ B)
        _ ≤ N := hf.1
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [mem_filter, mem_boundedVecs] at hf₁ hf₂
      ext i
      by_cases hi : i ∈ B
      · have h1 := congrFun heq (e.symm ⟨i, hi⟩)
        simpa using h1
      · have hz1 : f₁ i = 0 := not_not.mp fun h => hi (hf₁.2 i h)
        have hz2 : f₂ i = 0 := not_not.mp fun h => hi (hf₂.2 i h)
        rw [hz1, hz2]
    · intro g hg
      rw [mem_boundedVecs] at hg
      let f : Fin k → ℕ := fun i => if hi : i ∈ B then g (e.symm ⟨i, hi⟩) else 0
      refine ⟨f, ?_, ?_⟩
      · simp only [mem_filter, mem_boundedVecs]
        refine ⟨?_, fun i hi => by by_contra hB; simp [f, hB] at hi⟩
        have hsum_f : ∑ i : Fin k, f i = ∑ i ∈ B, f i :=
          (Finset.sum_subset (Finset.subset_univ B) (fun i _ hi => by simp [f, hi])).symm
        rw [hsum_f, ← Finset.sum_coe_sort, ← Fintype.sum_equiv e g (fun i => f i.1) (fun j => by
          simp [f, (e j).2])]
        exact hg
      · ext j; simp [f, (e j).2]
  rw [hbij, card_boundedVecs, add_comm B.card N, Nat.choose_symm_add]

lemma card_disjoint_pairs_fixed (k h r M : ℕ) (hr : r ≤ h) :
    ((boundedVecs k h ×ˢ boundedVecs k (h - r)).filter fun p =>
      (Finset.univ.filter fun i => p.1 i ≠ 0).card = M ∧
      r < (∑ i, p.1 i) ∧
      (∀ i, p.1 i = 0 ∨ p.2 i = 0)).card =
    k.choose M * (k - M + h - r).choose (h - r) * (h.choose M - r.choose M) := by
  let suppSet := Finset.univ.powersetCard M (α := Fin k)
  let S (A : Finset (Fin k)) :=
    ((boundedVecs k h).filter fun m => (∀ i, m i ≠ 0 ↔ i ∈ A) ∧ r < ∑ i, m i) ×ˢ
    ((boundedVecs k (h - r)).filter fun n => ∀ i, n i ≠ 0 → i ∈ Aᶜ)
  have hpart : ((boundedVecs k h ×ˢ boundedVecs k (h - r)).filter fun p =>
      (Finset.univ.filter fun i => p.1 i ≠ 0).card = M ∧
      r < (∑ i, p.1 i) ∧
      (∀ i, p.1 i = 0 ∨ p.2 i = 0)) = suppSet.biUnion S := by
    ext ⟨m, n⟩
    simp only [mem_filter, mem_product, mem_biUnion, suppSet, mem_powersetCard,
      Finset.subset_univ, true_and, S, mem_compl]
    constructor
    · rintro ⟨⟨hm, hn⟩, hcard, hgt, hdisj⟩
      refine ⟨Finset.univ.filter fun i => m i ≠ 0, hcard, ⟨hm, fun i => by simp, hgt⟩,
        ⟨hn, fun i hni hmi => by
          simp only [mem_filter, mem_univ, true_and] at hmi
          rcases hdisj i with h1 | h2
          · exact hmi h1
          · exact hni h2⟩⟩
    · rintro ⟨A, hA, ⟨hm, hsupp, hgt⟩, ⟨hn, hnsupp⟩⟩
      have hfilt : (Finset.univ.filter fun i => m i ≠ 0) = A := by
        ext i; simp [hsupp i]
      refine ⟨⟨hm, hn⟩, by rw [hfilt, hA], hgt, fun i => ?_⟩
      by_cases hmi : m i = 0
      · left; exact hmi
      · right; by_contra hni; exact hnsupp i hni ((hsupp i).mp hmi)
  have hdisjS : Set.PairwiseDisjoint (suppSet : Set (Finset (Fin k))) S := by
    intro A _ B _ hAB
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨m, n⟩ h1 h2
    simp only [S, mem_product, mem_filter] at h1 h2
    apply hAB
    ext i
    rw [← h1.1.2.1 i, h2.1.2.1 i]
  rw [hpart, Finset.card_biUnion hdisjS]
  have hterm : ∀ A ∈ suppSet, (S A).card =
      (k - M + h - r).choose (h - r) * (h.choose M - r.choose M) := by
    intro A hA
    simp only [suppSet, mem_powersetCard, Finset.subset_univ, true_and] at hA
    rw [Finset.card_product]
    have hcard_n := card_support_subset_bounded (k := k) Aᶜ (h - r)
    have hAc : Aᶜ.card = k - M := by rw [Finset.card_compl, Fintype.card_fin, hA]
    have hcard_m : ((boundedVecs k h).filter fun m =>
        (∀ i, m i ≠ 0 ↔ i ∈ A) ∧ r < ∑ i, m i).card = h.choose M - r.choose M := by
      have hbig := card_pos_on_support_bounded A M h hA
      have hsub := card_pos_on_support_bounded A M r hA
      have hsplit : ((boundedVecs k h).filter fun m => ∀ i, m i ≠ 0 ↔ i ∈ A) =
          ((boundedVecs k h).filter fun m => (∀ i, m i ≠ 0 ↔ i ∈ A) ∧ r < ∑ i, m i) ∪
          ((boundedVecs k r).filter fun m => ∀ i, m i ≠ 0 ↔ i ∈ A) := by
        ext m
        simp only [mem_union, mem_filter, mem_boundedVecs]
        constructor
        · intro ⟨hm, hsupp⟩
          by_cases hlt : r < ∑ i, m i
          · left; exact ⟨hm, hsupp, hlt⟩
          · right; exact ⟨by omega, hsupp⟩
        · rintro (⟨hm, hsupp, _⟩ | ⟨hm, hsupp⟩)
          · exact ⟨hm, hsupp⟩
          · exact ⟨le_trans hm hr, hsupp⟩
      have hd : Disjoint
          ((boundedVecs k h).filter fun m => (∀ i, m i ≠ 0 ↔ i ∈ A) ∧ r < ∑ i, m i)
          ((boundedVecs k r).filter fun m => ∀ i, m i ≠ 0 ↔ i ∈ A) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [mem_filter, mem_boundedVecs] at h1 h2
        omega
      have hcu := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint hd, hbig, hsub] at hcu
      by_cases hM_r : M ≤ r
      · rw [if_pos (le_trans hM_r hr), if_pos hM_r] at hcu
        omega
      · rw [if_neg hM_r] at hcu
        have hrc : r.choose M = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hrc, Nat.sub_zero]
        by_cases hM_h : M ≤ h
        · rw [if_pos hM_h] at hcu; omega
        · rw [if_neg hM_h] at hcu
          have hhc : h.choose M = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hhc]; omega
    rw [hcard_m, hcard_n, hAc, show k - M + (h - r) = k - M + h - r by omega, mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsc : suppSet.card = k.choose M := by
    simp [suppSet, Finset.card_powersetCard, Fintype.card_fin]
  rw [hsc, mul_assoc]

lemma extract_forbidden_relation {h k f : ℕ} {a : ℕ → ℕ}
    (hh : 1 ≤ h) (ha : StrictMono a)
    (hbh : IsBhSet h {y | ∃ i ≤ k, y = a i})
    (hfk : a k < f)
    (hnot : ¬ IsBhSet h (insert f {y | ∃ i ≤ k, y = a i})) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ h - 1 ∧
      ∃ m n : Fin k → ℕ,
        (∑ i, m i) ≤ h ∧ (∑ i, n i) ≤ h - r ∧
        (∀ i, m i = 0 ∨ n i = 0) ∧
        r < ∑ i, m i ∧
        r * (f - a 0) + ∑ i, n i * (a (i.val + 1) - a 0) =
          ∑ i, m i * (a (i.val + 1) - a 0) := by
  unfold IsBhSet at hnot
  push Not at hnot
  obtain ⟨s, t, hs, ht, hxs, hxt, hsum, hne⟩ := hnot
  have hcnt_ne : s.count f ≠ t.count f := fun hcnt =>
    hne (isBhSet_insert_cancel_same hbh hs ht hxs hxt hsum hcnt)
  have aux : ∀ u v : Multiset ℕ, u.card = h → v.card = h →
      (∀ y ∈ u, y ∈ insert f {y | ∃ i ≤ k, y = a i}) →
      (∀ y ∈ v, y ∈ insert f {y | ∃ i ≤ k, y = a i}) →
      u.sum = v.sum → v.count f < u.count f →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ h - 1 ∧
        ∃ m n : Fin k → ℕ,
          (∑ i, m i) ≤ h ∧ (∑ i, n i) ≤ h - r ∧
          (∀ i, m i = 0 ∨ n i = 0) ∧
          r < ∑ i, m i ∧
          r * (f - a 0) + ∑ i, n i * (a (i.val + 1) - a 0) =
            ∑ i, m i * (a (i.val + 1) - a 0) := by
    intro u v hu hv hxu hxv huv hlt
    set cu := u.count f
    set cv := v.count f
    set r := cu - cv
    set u' := u.filter (· ≠ f)
    set v' := v.filter (· ≠ f)
    have hu_sp : u = Multiset.replicate cu f + u' := multiset_split_count u f
    have hv_sp : v = Multiset.replicate cv f + v' := multiset_split_count v f
    have hu'_card : u'.card = h - cu := by
      have := congrArg Multiset.card hu_sp
      simp only [hu, Multiset.card_add, Multiset.card_replicate] at this; omega
    have hv'_card : v'.card = h - cv := by
      have := congrArg Multiset.card hv_sp
      simp only [hv, Multiset.card_add, Multiset.card_replicate] at this; omega
    have hu'_mem : ∀ y ∈ u', ∃ i ≤ k, y = a i := fun y hy => by
      have hm := Multiset.mem_filter.mp hy
      rcases hxu y hm.1 with rfl | hy'
      · exact absurd rfl hm.2
      · exact hy'
    have hv'_mem : ∀ y ∈ v', ∃ i ≤ k, y = a i := fun y hy => by
      have hm := Multiset.mem_filter.mp hy
      rcases hxv y hm.1 with rfl | hy'
      · exact absurd rfl hm.2
      · exact hy'
    have hsum_raw : r * f + u'.sum = v'.sum := by
      have h1 := congrArg Multiset.sum hu_sp
      have h2 := congrArg Multiset.sum hv_sp
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h1 h2
      have : r * f + cv * f = cu * f := by rw [← add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
      omega
    have hdecomp : ∀ w : Multiset ℕ, (∀ y ∈ w, ∃ i ≤ k, y = a i) →
        w.card = ∑ j : Fin (k + 1), w.count (a j.val) ∧
        w.sum = ∑ j : Fin (k + 1), w.count (a j.val) * a j.val := by
      intro w hw
      have hweq : w = ∑ j : Fin (k + 1), Multiset.replicate (w.count (a j.val)) (a j.val) := by
        ext y
        rw [Multiset.count_sum']
        by_cases hy : ∃ i ≤ k, y = a i
        · obtain ⟨i, hi, rfl⟩ := hy
          rw [Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi⟩]
          · simp
          · intro j _ hji
            have hne : a j.val ≠ a i := fun heq => hji (Fin.ext (ha.injective heq))
            simp [Multiset.count_replicate, hne]
          · intro hj; exact absurd (Finset.mem_univ _) hj
        · rw [Finset.sum_eq_zero]
          · exact Multiset.count_eq_zero.mpr (fun hm => hy (hw y hm))
          · intro j _
            have hne : a j.val ≠ y := fun heq => hy ⟨j.val, Nat.lt_succ_iff.mp j.isLt, heq.symm⟩
            simp [Multiset.count_replicate, hne]
      constructor
      · conv_lhs => rw [hweq]
        rw [Multiset.card_sum]
        simp [Multiset.card_replicate]
      · conv_lhs => rw [hweq]
        simp [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
    obtain ⟨hv'_c, hv'_s⟩ := hdecomp v' hv'_mem
    obtain ⟨hu'_c, hu'_s⟩ := hdecomp u' hu'_mem
    let m₀ : Fin k → ℕ := fun i => v'.count (a (i.val + 1))
    let n₀ : Fin k → ℕ := fun i => u'.count (a (i.val + 1))
    have hm₀_sum : ∑ i, m₀ i ≤ v'.card := by
      rw [hv'_c, Fin.sum_univ_succ]; simp [m₀]
    have hn₀_sum : ∑ i, n₀ i ≤ u'.card := by
      rw [hu'_c, Fin.sum_univ_succ]; simp [n₀]
    have hshift : ∀ (w : Multiset ℕ), (∀ y ∈ w, ∃ i ≤ k, y = a i) →
        w.sum = w.card * a 0 + ∑ i : Fin k, w.count (a (i.val + 1)) * (a (i.val + 1) - a 0) := by
      intro w hw
      obtain ⟨hwc, hws⟩ := hdecomp w hw
      rw [hws, hwc, Fin.sum_univ_succ, Fin.sum_univ_succ, add_mul, Fin.val_zero]
      have hterm : ∀ i : Fin k,
          w.count (a i.succ.val) * a i.succ.val =
            w.count (a i.succ.val) * a 0 + w.count (a i.succ.val) * (a (i.val + 1) - a 0) := by
        intro i
        have hle : a 0 ≤ a (i.val + 1) := ha.monotone (Nat.zero_le _)
        simp only [Fin.val_succ]
        rw [← mul_add, Nat.add_sub_cancel' hle]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Fin.val_succ]
      ring
    have hv'_sh := hshift v' hv'_mem
    have hu'_sh := hshift u' hu'_mem
    have ha0f : a 0 ≤ f := le_of_lt (lt_of_le_of_lt (ha.monotone (Nat.zero_le k)) hfk)
    have hcv_le_cu : cu ≤ h := by
      have := congrArg Multiset.card hu_sp
      simp only [hu, Multiset.card_add, Multiset.card_replicate] at this; omega
    have hcard_diff : v'.card = u'.card + r := by omega
    have hrel₀ : r * (f - a 0) + ∑ i, n₀ i * (a (i.val + 1) - a 0) =
        ∑ i, m₀ i * (a (i.val + 1) - a 0) := by
      have hrf : r * f = r * a 0 + r * (f - a 0) := by
        rw [← mul_add, Nat.add_sub_cancel' ha0f]
      have : r * a 0 + u'.card * a 0 = v'.card * a 0 := by rw [← add_mul, hcard_diff]; ring
      change r * (f - a 0) + ∑ i : Fin k, u'.count (a (i.val + 1)) * (a (i.val + 1) - a 0) =
        ∑ i : Fin k, v'.count (a (i.val + 1)) * (a (i.val + 1) - a 0)
      rw [hu'_sh, hv'_sh, hrf] at hsum_raw
      linarith only [hsum_raw, this]
    let m : Fin k → ℕ := fun i => m₀ i - n₀ i
    let n : Fin k → ℕ := fun i => n₀ i - m₀ i
    have hm_le : ∑ i, m i ≤ h := by
      calc ∑ i, m i ≤ ∑ i, m₀ i := Finset.sum_le_sum fun i _ => Nat.sub_le _ _
        _ ≤ v'.card := hm₀_sum
        _ ≤ h := by omega
    have hn_le : ∑ i, n i ≤ h - r := by
      calc ∑ i, n i ≤ ∑ i, n₀ i := Finset.sum_le_sum fun i _ => Nat.sub_le _ _
        _ ≤ u'.card := hn₀_sum
        _ ≤ h - r := by omega
    have hrel : r * (f - a 0) + ∑ i, n i * (a (i.val + 1) - a 0) =
        ∑ i, m i * (a (i.val + 1) - a 0) := by
      have hZ : (r * (f - a 0) : ℤ) + ∑ i, (n₀ i : ℤ) * (a (i.val + 1) - a 0 : ℕ) =
          ∑ i, (m₀ i : ℤ) * (a (i.val + 1) - a 0 : ℕ) := by exact_mod_cast hrel₀
      have hmnZ : ∀ i : Fin k, (m i : ℤ) - (n i : ℤ) = (m₀ i : ℤ) - (n₀ i : ℤ) := by
        intro i; dsimp [m, n]; omega
      have hsumZ : (∑ i, (m i : ℤ) * (a (i.val + 1) - a 0 : ℕ)) -
          (∑ i, (n i : ℤ) * (a (i.val + 1) - a 0 : ℕ)) =
          (∑ i, (m₀ i : ℤ) * (a (i.val + 1) - a 0 : ℕ)) -
          (∑ i, (n₀ i : ℤ) * (a (i.val + 1) - a 0 : ℕ)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_mul, ← sub_mul, hmnZ i]
      have : (r * (f - a 0) : ℤ) + ∑ i, (n i : ℤ) * (a (i.val + 1) - a 0 : ℕ) =
          ∑ i, (m i : ℤ) * (a (i.val + 1) - a 0 : ℕ) := by linarith only [hZ, hsumZ]
      exact_mod_cast this
    have hr_lt_m : r < ∑ i, m i := by
      have hup : ∑ i, m i * (a (i.val + 1) - a 0) ≤ (∑ i, m i) * (a k - a 0) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _
          (Nat.sub_le_sub_right (ha.monotone i.isLt) _)
      have hlt_mul : r * (a k - a 0) < (∑ i, m i) * (a k - a 0) := by
        have ha0k : a 0 ≤ a k := ha.monotone (Nat.zero_le k)
        have h1 : r * (a k - a 0) < r * (f - a 0) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (Nat.sub_pos_of_lt hlt)
        exact lt_of_lt_of_le h1 (le_trans (Nat.le_add_right _ _) (by rw [hrel]; exact hup))
      exact Nat.lt_of_mul_lt_mul_right hlt_mul
    have hr_lt_h : r < h := lt_of_lt_of_le hr_lt_m hm_le
    have hr_pos : 1 ≤ r := Nat.sub_pos_of_lt hlt
    have hr_le : r ≤ h - 1 := by omega
    refine ⟨r, hr_pos, hr_le, m, n, hm_le, hn_le, fun i => by dsimp [m, n]; omega, hr_lt_m, hrel⟩
  rcases lt_or_gt_of_ne hcnt_ne with hlt | hgt
  · exact aux t s ht hs hxt hxs hsum.symm hlt
  · exact aux s t hs ht hxs hxt hsum hgt

lemma lem_greedy_forbiddens (h k : ℕ) (hh : 1 ≤ h) (A : Set ℕ) (hA : IsBhSet h A)
    (a : ℕ → ℕ) (ha : StrictMono a) (haA : ∀ i ≤ k, a i ∈ A) :
    let S := {f : ℕ | a k < f ∧ ¬ IsBhSet h (insert f {y | ∃ i ≤ k, y = a i})}
    (∀ f ∈ S, a 0 ≤ f ∧ f + (h - 1) * a 0 ≤ h * a k) ∧
      S.Finite ∧ S.ncard ≤ greedyForbiddenBound h k := by
  intro S
  have hbh : IsBhSet h {y | ∃ i ≤ k, y = a i} :=
    isBhSet_mono (by rintro y ⟨i, hi, rfl⟩; exact haA i hi) hA
  have hbound : ∀ f ∈ S, a 0 ≤ f ∧ f + (h - 1) * a 0 ≤ h * a k := by
    intro f ⟨hfk, hnot⟩
    have ha0k : a 0 ≤ a k := ha.monotone (Nat.zero_le k)
    obtain ⟨r, hr1, _, m, n, hm, _, _, _, hrel⟩ :=
      extract_forbidden_relation hh ha hbh hfk hnot
    have hup : ∑ i, m i * (a (i.val + 1) - a 0) ≤ h * (a k - a 0) := by
      calc ∑ i, m i * (a (i.val + 1) - a 0)
          ≤ ∑ i, m i * (a k - a 0) := Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (ha.monotone i.isLt) _)
        _ = (∑ i, m i) * (a k - a 0) := (Finset.sum_mul _ _ _).symm
        _ ≤ h * (a k - a 0) := Nat.mul_le_mul_right _ hm
    have hf_sub : f - a 0 ≤ h * (a k - a 0) := by
      have : f - a 0 ≤ r * (f - a 0) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hmul_sub : h * (a k - a 0) = h * a k - h * a 0 := Nat.mul_sub h (a k) (a 0)
    have hha : (h - 1) * a 0 + a 0 = h * a 0 := by
      have := Nat.sub_add_cancel hh
      calc (h - 1) * a 0 + a 0 = (h - 1 + 1) * a 0 := by ring
        _ = h * a 0 := by rw [this]
    have ha0_le_ak : h * a 0 ≤ h * a k := Nat.mul_le_mul_left h ha0k
    exact ⟨le_of_lt (lt_of_le_of_lt ha0k hfk), by omega⟩
  have hfin : S.Finite :=
    (Set.finite_Icc 0 (h * a k)).subset (fun f hf => ⟨Nat.zero_le _, by have := (hbound f hf).2; omega⟩)
  let validT : Finset (ℕ × (Fin k → ℕ) × (Fin k → ℕ)) :=
    (Finset.Icc 1 (h - 1)).biUnion fun r =>
      ((boundedVecs k h ×ˢ boundedVecs k (h - r)).filter fun p =>
        r < (∑ i, p.1 i) ∧ (∀ i, p.1 i = 0 ∨ p.2 i = 0)).image fun p => (r, p.1, p.2)
  have hcard_valid : validT.card ≤ greedyForbiddenBound h k := by
    calc validT.card
        ≤ ∑ r ∈ Finset.Icc 1 (h - 1),
            (((boundedVecs k h ×ˢ boundedVecs k (h - r)).filter fun p =>
              r < (∑ i, p.1 i) ∧ (∀ i, p.1 i = 0 ∨ p.2 i = 0)).image fun p => (r, p.1, p.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Finset.Icc 1 (h - 1),
            ((boundedVecs k h ×ˢ boundedVecs k (h - r)).filter fun p =>
              r < (∑ i, p.1 i) ∧ (∀ i, p.1 i = 0 ∨ p.2 i = 0)).card :=
          Finset.sum_le_sum fun r _ => Finset.card_image_le
      _ = greedyForbiddenBound h k := by
          unfold greedyForbiddenBound
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrh : r ≤ h := by simp only [mem_Icc] at hr; omega
          have hpart : ((boundedVecs k h ×ˢ boundedVecs k (h - r)).filter fun p =>
              r < (∑ i, p.1 i) ∧ (∀ i, p.1 i = 0 ∨ p.2 i = 0)) =
            (Finset.Icc 1 h).biUnion fun M =>
              (boundedVecs k h ×ˢ boundedVecs k (h - r)).filter fun p =>
                (Finset.univ.filter fun i => p.1 i ≠ 0).card = M ∧
                r < (∑ i, p.1 i) ∧
                (∀ i, p.1 i = 0 ∨ p.2 i = 0) := by
            ext p
            simp only [mem_filter, mem_biUnion, mem_Icc, mem_product]
            constructor
            · rintro ⟨hp, hgt, hdisj⟩
              set M := (Finset.univ.filter fun i => p.1 i ≠ 0).card
              have hM_pos : 1 ≤ M := by
                by_contra h0
                have hemp : (Finset.univ.filter fun i => p.1 i ≠ 0) = ∅ :=
                  Finset.card_eq_zero.mp (by omega)
                have hs0 : ∑ i, p.1 i = 0 := Finset.sum_eq_zero fun i _ => by
                  by_contra hne
                  have : i ∈ (Finset.univ.filter fun j => p.1 j ≠ 0) := by simp [hne]
                  simp [hemp] at this
                omega
              have hM_le : M ≤ h := by
                have hp1 := mem_boundedVecs.mp hp.1
                calc M = ∑ _i ∈ Finset.univ.filter (fun i => p.1 i ≠ 0), 1 := by simp [M]
                  _ ≤ ∑ i ∈ Finset.univ.filter (fun i => p.1 i ≠ 0), p.1 i :=
                      Finset.sum_le_sum fun i hi => Nat.pos_of_ne_zero (by simp at hi; exact hi)
                  _ ≤ ∑ i, p.1 i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                  _ ≤ h := hp1
              exact ⟨M, ⟨hM_pos, hM_le⟩, hp, rfl, hgt, hdisj⟩
            · rintro ⟨M, _, hp, _, hgt, hdisj⟩
              exact ⟨hp, hgt, hdisj⟩
          rw [hpart, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun M _ => card_disjoint_pairs_fixed k h r M hrh
          · intro M₁ _ M₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p h1 h2
            simp only [mem_filter] at h1 h2
            exact hne (h1.2.1.symm.trans h2.2.1)
  have hncard_le : S.ncard ≤ validT.card := by
    let getR (x : S) := Classical.choose (extract_forbidden_relation hh ha hbh x.2.1 x.2.2)
    let getM (x : S) := Classical.choose (Classical.choose_spec (extract_forbidden_relation hh ha hbh x.2.1 x.2.2)).2.2
    let getN (x : S) := Classical.choose (Classical.choose_spec (Classical.choose_spec (extract_forbidden_relation hh ha hbh x.2.1 x.2.2)).2.2)
    let φ : S → validT := fun x =>
      ⟨(getR x, getM x, getN x), by
        have hr := Classical.choose_spec (extract_forbidden_relation hh ha hbh x.2.1 x.2.2)
        have hn := Classical.choose_spec (Classical.choose_spec hr.2.2)
        simp only [validT, mem_biUnion, mem_Icc, mem_image, mem_filter, mem_product, mem_boundedVecs]
        exact ⟨getR x, ⟨hr.1, hr.2.1⟩, (getM x, getN x), ⟨⟨hn.1, hn.2.1⟩, hn.2.2.2.1, hn.2.2.1⟩, rfl⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro x₁ x₂ heq
      have htri : (getR x₁, getM x₁, getN x₁) = (getR x₂, getM x₂, getN x₂) :=
        congrArg Subtype.val heq
      rcases Prod.mk.inj htri with ⟨hreq, hmn⟩
      rcases Prod.mk.inj hmn with ⟨hmeq, hneq⟩
      have hr2 := Classical.choose_spec (extract_forbidden_relation hh ha hbh x₂.2.1 x₂.2.2)
      have hn1 := Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (extract_forbidden_relation hh ha hbh x₁.2.1 x₁.2.2)).2.2)
      have hn2 := Classical.choose_spec (Classical.choose_spec hr2.2.2)
      have hrel1 : getR x₁ * (x₁.1 - a 0) + ∑ i, getN x₁ i * (a (i.val + 1) - a 0) =
          ∑ i, getM x₁ i * (a (i.val + 1) - a 0) := hn1.2.2.2.2
      have hrel2 : getR x₂ * (x₂.1 - a 0) + ∑ i, getN x₂ i * (a (i.val + 1) - a 0) =
          ∑ i, getM x₂ i * (a (i.val + 1) - a 0) := hn2.2.2.2.2
      rw [hreq, hmeq, hneq] at hrel1
      have hsub_eq : x₁.1 - a 0 = x₂.1 - a 0 :=
        Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hr2.1)
          (Nat.add_right_cancel (hrel1.trans hrel2.symm))
      have hle1 : a 0 ≤ x₁.1 := (hbound x₁.1 x₁.2).1
      have hle2 : a 0 ≤ x₂.1 := (hbound x₂.1 x₂.2).1
      exact Subtype.ext (by
        have := congrArg (· + a 0) hsub_eq
        rwa [Nat.sub_add_cancel hle1, Nat.sub_add_cancel hle2] at this)
    have : Fintype S := hfin.fintype
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    rw [Fintype.card_coe] at hcard
    rw [Set.ncard_eq_toFinset_card S hfin]
    have heq_card : hfin.toFinset.card = Fintype.card S := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.setCongr (Set.Finite.coe_toFinset hfin))
    omega
  exact ⟨hbound, hfin, le_trans hncard_le hcard_valid⟩

/-! ## Section 4: Lemma `mex` -/

lemma forbiddenSet_mono {h k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    forbiddenSet h k₁ ⊆ forbiddenSet h k₂ := by
  rintro x ⟨r, hr1, hr2, m, m', hm, hm', heq⟩
  let M : Fin k₂ → ℕ := fun i => if hi : i.val < k₁ then m ⟨i.val, hi⟩ else 0
  let M' : Fin k₂ → ℕ := fun i => if hi : i.val < k₁ then m' ⟨i.val, hi⟩ else 0
  have hsumM : ∑ i, M i = ∑ i, m i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k₂ => i.val < k₁)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ => ¬ i.val < k₁), M i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp only [mem_filter] at hi; simp [M, hi.2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], Fin.ext rfl⟩
    · intro i hi; simp [M, (mem_filter.mp hi).2]
  have hsumM' : ∑ i, M' i = ∑ i, m' i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k₂ => i.val < k₁)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ => ¬ i.val < k₁), M' i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp only [mem_filter] at hi; simp [M', hi.2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], Fin.ext rfl⟩
    · intro i hi; simp [M', (mem_filter.mp hi).2]
  have hsumZ : ∑ i : Fin k₂, (greedyBh h (i.val + 1) : ℤ) * ((M i : ℤ) - (M' i : ℤ)) =
      ∑ i : Fin k₁, (greedyBh h (i.val + 1) : ℤ) * ((m i : ℤ) - (m' i : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k₂ => i.val < k₁)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ => ¬ i.val < k₁),
        (greedyBh h (i.val + 1) : ℤ) * ((M i : ℤ) - (M' i : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp only [mem_filter] at hi; simp [M, M', hi.2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], Fin.ext rfl⟩
    · intro i hi; simp [M, M', (mem_filter.mp hi).2]
  exact ⟨r, hr1, hr2, M, M', hsumM ▸ hm, hsumM' ▸ hm', hsumZ ▸ heq⟩

lemma mem_forbiddenSet_of_not_isBh {h k x : ℕ} (hh : 1 ≤ h)
    (hxk : greedyBh h k < x)
    (hnot : ¬ IsBhSet h (insert x {y | ∃ i ≤ k, y = greedyBh h i})) :
    x ∈ forbiddenSet h k := by
  obtain ⟨r, hr1, hr2, m, n, hm, hn, _, _, hrel⟩ :=
    extract_forbidden_relation hh (greedyBh_strictMono hh) (greedyBh_isBhSet hh k) hxk hnot
  refine ⟨r, hr1, by omega, m, n, hm, hn, ?_⟩
  rw [greedyBh_zero] at hrel
  have hZ : (r * x : ℤ) + ∑ i, (n i : ℤ) * (greedyBh h (i.val + 1) : ℤ) =
      ∑ i, (m i : ℤ) * (greedyBh h (i.val + 1) : ℤ) := by
    have : r * x + ∑ i, n i * greedyBh h (i.val + 1) = ∑ i, m i * greedyBh h (i.val + 1) := by
      simpa using hrel
    exact_mod_cast this
  have hsub : ∑ i : Fin k, (greedyBh h (i.val + 1) : ℤ) * ((m i : ℤ) - (n i : ℤ)) =
      (∑ i, (m i : ℤ) * (greedyBh h (i.val + 1) : ℤ)) -
      (∑ i, (n i : ℤ) * (greedyBh h (i.val + 1) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

lemma not_isBh_of_mem_forbiddenSet {h k x : ℕ} (hh : 1 ≤ h)
    (hxk : greedyBh h k < x) (hx : x ∈ forbiddenSet h k) :
    ¬ IsBhSet h (insert x {y | ∃ i ≤ k, y = greedyBh h i}) := by
  obtain ⟨r, hr1, hr2, m, m', hm, hm', heq⟩ := hx
  intro hbh
  let s := vecToMultiset h k (greedyBh h) m
  let t := Multiset.replicate r x +
    Multiset.replicate (h - r - ∑ i, m' i) 0 +
    ∑ i : Fin k, Multiset.replicate (m' i) (greedyBh h (i.val + 1))
  have hs_card : s.card = h := vecToMultiset_card hm
  have ht_card : t.card = h := by
    simp only [t, Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
    omega
  have hs_mem : ∀ y ∈ s, y ∈ insert x {y | ∃ i ≤ k, y = greedyBh h i} := fun y hy =>
    Or.inr (vecToMultiset_mem (A := {y | ∃ i ≤ k, y = greedyBh h i}) (fun i hi => ⟨i, hi, rfl⟩) m y hy)
  have ht_mem : ∀ y ∈ t, y ∈ insert x {y | ∃ i ≤ k, y = greedyBh h i} := by
    intro y hy
    simp only [t, Multiset.mem_add] at hy
    rcases hy with (h1 | h2) | h3
    · exact Or.inl (Multiset.eq_of_mem_replicate h1)
    · rw [Multiset.eq_of_mem_replicate h2]; exact Or.inr ⟨0, Nat.zero_le k, (greedyBh_zero h).symm⟩
    · rw [Multiset.mem_sum] at h3
      obtain ⟨i, _, hi⟩ := h3
      rw [Multiset.eq_of_mem_replicate hi]
      exact Or.inr ⟨i.val + 1, i.isLt, rfl⟩
  have hsum : s.sum = t.sum := by
    have hZ : (s.sum : ℤ) = (t.sum : ℤ) := by
      have hsZ : (s.sum : ℤ) = ∑ i : Fin k, (greedyBh h (i.val + 1) : ℤ) * (m i : ℤ) := by
        simp only [s, vecToMultiset_sum, greedyBh_zero, mul_zero, zero_add]
        push_cast
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have htZ : (t.sum : ℤ) = (r : ℤ) * (x : ℤ) +
          ∑ i : Fin k, (greedyBh h (i.val + 1) : ℤ) * (m' i : ℤ) := by
        simp only [t, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_zero, add_zero,
          Multiset.sum_sum]
        push_cast
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hdiff : ∑ i : Fin k, (greedyBh h (i.val + 1) : ℤ) * ((m i : ℤ) - (m' i : ℤ)) =
          (∑ i, (greedyBh h (i.val + 1) : ℤ) * (m i : ℤ)) -
          (∑ i, (greedyBh h (i.val + 1) : ℤ) * (m' i : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
      linarith
    exact_mod_cast hZ
  have hst := hbh s t hs_card ht_card hs_mem ht_mem hsum
  have hcs : s.count x = 0 := Multiset.count_eq_zero.mpr fun hxmem => by
    obtain ⟨i, hi, heqi⟩ := vecToMultiset_mem (A := {y | ∃ i ≤ k, y = greedyBh h i})
      (fun i hi => ⟨i, hi, rfl⟩) m x hxmem
    have : greedyBh h i ≤ greedyBh h k := (greedyBh_strictMono hh).monotone hi
    omega
  have hct : r ≤ t.count x := by
    simp only [t, Multiset.count_add, Multiset.count_replicate_self]
    omega
  have := congrArg (Multiset.count x) hst
  omega

lemma lem_mex (h k : ℕ) (hh : 1 ≤ h) :
    (∀ x < greedyBh h (k + 1), x ∈ forbiddenSet h k) ∧
      greedyBh h (k + 1) ∉ forbiddenSet h k := by
  constructor
  · induction k with
    | zero =>
        intro x hx
        rw [greedyBh_one hh] at hx
        have hx0 : x = 0 := by omega
        subst hx0
        exact ⟨1, le_rfl, hh, Fin.elim0, Fin.elim0, by simp, by simp, by simp⟩
    | succ k ih =>
        intro x hx
        by_cases h1 : x < greedyBh h (k + 1)
        · exact forbiddenSet_mono (Nat.le_succ k) (ih x h1)
        · by_cases h2 : x = greedyBh h (k + 1)
          · subst h2
            refine ⟨1, le_rfl, hh, Pi.single ⟨k, Nat.lt_succ_self k⟩ 1, 0, ?_, by simp, ?_⟩
            · simp [Pi.single_apply]; exact hh
            · simp [Pi.single_apply]
          · exact mem_forbiddenSet_of_not_isBh hh (by omega)
              (greedyBh_min hh (by omega) hx)
  · intro hmem
    have hnot := not_isBh_of_mem_forbiddenSet hh
      (greedyBh_strictMono hh (Nat.lt_succ_self k)) hmem
    apply hnot
    convert greedyBh_isBhSet hh (k + 1) using 1
    ext y
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k + 1, le_rfl, rfl⟩
      · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_lt_of_le hi with rfl | hlt
      · left; rfl
      · right; exact ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩

lemma greedyBh_succ_eq_of_mex {h k y : ℕ} (hh : 1 ≤ h)
    (hbelow : ∀ x < y, x ∈ forbiddenSet h k)
    (hnot : y ∉ forbiddenSet h k) : greedyBh h (k + 1) = y := by
  obtain ⟨h1, h2⟩ := lem_mex h k hh
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2 (hbelow _ hlt)
  · exact hnot (h1 _ hgt)

/-! ## Section 5: Nested interval-cover lemma for odometers -/

lemma cover_biUnion_Icc {S : Set ℤ} (f g : ℤ → ℤ) (a b : ℤ)
    (hab : a ≤ b)
    (hcov : ∀ i, a ≤ i → i ≤ b → ∀ z, f i ≤ z → z ≤ g i → z ∈ S)
    (hgap : ∀ i, a ≤ i → i < b → f (i + 1) ≤ g i + 1) :
    ∃ M : ℤ, g b ≤ M ∧ ∀ z, f a ≤ z → z ≤ M → z ∈ S := by
  have aux : ∀ n : ℕ, a + n ≤ b →
      ∃ M : ℤ, g (a + n) ≤ M ∧ ∀ z, f a ≤ z → z ≤ M → z ∈ S := by
    intro n
    induction n with
    | zero =>
        intro hn
        exact ⟨g a, by simp, fun z hz1 hz2 => hcov a le_rfl hab z hz1 (by simpa using hz2)⟩
    | succ n ih =>
        intro hn
        obtain ⟨M, hMge, hMcov⟩ := ih (by omega)
        have hgap' : f (a + ↑(n + 1)) ≤ M + 1 := by
          have := hgap (a + n) (by omega) (by omega)
          have heq : a + ↑(n + 1) = a + ↑n + 1 := by push_cast; ring
          rw [heq]; omega
        refine ⟨max M (g (a + ↑(n + 1))), le_max_right _ _, fun z hz1 hz2 => ?_⟩
        by_cases hzM : z ≤ M
        · exact hMcov z hz1 hzM
        · exact hcov (a + ↑(n + 1)) (by omega) hn z (by omega) (by
            rcases max_cases M (g (a + ↑(n + 1))) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
  obtain ⟨M, hMge, hMcov⟩ := aux (b - a).toNat (by omega)
  have heq : a + ((b - a).toNat : ℤ) = b := by omega
  rw [heq] at hMge
  exact ⟨M, hMge, hMcov⟩

lemma cover_Icc_of_step {S : Set ℤ} (f g : ℤ → ℤ) (a b : ℤ)
    (hab : a ≤ b)
    (hcov : ∀ i, a ≤ i → i ≤ b → ∀ z, f i ≤ z → z ≤ g i → z ∈ S)
    (hgap : ∀ i, a ≤ i → i < b → f (i + 1) ≤ g i + 1)
    {z : ℤ} (hz1 : f a ≤ z) (hz2 : z ≤ g b) : z ∈ S := by
  obtain ⟨M, hMge, hMcov⟩ := cover_biUnion_Icc f g a b hab hcov hgap
  exact hMcov z hz1 (le_trans hz2 hMge)

/-! ## Section 6: Exact formulas for `γ_0` through `γ_4` -/

lemma posPart_add_negPart_split (d : ℤ) :
    (if 0 ≤ d then d else 0) + (if d < 0 then d else 0) = d := by
  split_ifs <;> omega

lemma delta1_mem_forbiddenSet {h k : ℕ} (hh : 1 ≤ h) {x : ℕ}
    (d : Fin k → ℤ)
    (hpos : ∑ i, (if 0 ≤ d i then d i else 0) ≤ (h : ℤ))
    (hneg : ∑ i, (if d i < 0 then -d i else 0) ≤ (h - 1 : ℕ))
    (heq : (x : ℤ) = ∑ i, (greedyBh h (i.val + 1) : ℤ) * d i) :
    x ∈ forbiddenSet h k := by
  let m : Fin k → ℕ := fun i => (d i).toNat
  let m' : Fin k → ℕ := fun i => (-d i).toNat
  refine ⟨1, le_rfl, hh, m, m', ?_, ?_, ?_⟩
  · have : (∑ i : Fin k, (m i : ℤ)) = ∑ i : Fin k, (if 0 ≤ d i then d i else 0) :=
      Finset.sum_congr rfl fun i _ => by dsimp [m]; split_ifs <;> omega
    exact_mod_cast (this.symm ▸ hpos)
  · have : (∑ i : Fin k, (m' i : ℤ)) = ∑ i : Fin k, (if d i < 0 then -d i else 0) :=
      Finset.sum_congr rfl fun i _ => by dsimp [m']; split_ifs <;> omega
    exact_mod_cast (this.symm ▸ hneg)
  · rw [Nat.cast_one, one_mul, heq]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; dsimp [m, m']; omega

lemma greedyBh_two {h : ℕ} (hh : 1 ≤ h) : greedyBh h 2 = h + 1 := by
  refine greedyBh_succ_eq_of_mex hh ?_ ?_
  · intro x hx
    refine delta1_mem_forbiddenSet hh (fun _ : Fin 1 => (x : ℤ)) ?_ ?_ ?_
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; split_ifs <;> omega
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; split_ifs <;> omega
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero,
        greedyBh_one hh]; ring
  · rintro ⟨r, hr1, hr2, m, m', hm, hm', heq⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero,
      greedyBh_one hh, Nat.cast_one, one_mul] at hm hm' heq
    have hm0 : (m 0 : ℤ) ≤ h := by exact_mod_cast (by simpa [Fin.default_eq_zero] using hm)
    have h1 : (r : ℤ) * (h + 1) ≤ (h : ℤ) := by
      have heq0 : (r : ℤ) * (h + 1) = (m 0 : ℤ) - (m' 0 : ℤ) := by simpa [Fin.default_eq_zero] using heq
      linarith only [heq0, show (0 : ℤ) ≤ m' 0 by positivity, hm0]
    have hrZ : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
    have h2 : (1 : ℤ) * (h + 1) ≤ (r : ℤ) * (h + 1) := by nlinarith only [hrZ, show (0 : ℤ) ≤ h + 1 by positivity]
    linarith only [h1, h2]

lemma greedyBh_three {h : ℕ} (hh : 1 ≤ h) : greedyBh h 3 = h ^ 2 + h + 1 := by
  have hg1 := greedyBh_one hh
  have hg2 := greedyBh_two hh
  refine greedyBh_succ_eq_of_mex hh ?_ ?_
  · intro x hx
    have hcov : ∀ z : ℤ, 0 ≤ z → z ≤ (h : ℤ) * (h + 1) →
        ∃ d₁ d₂ : ℤ, 0 ≤ d₂ ∧
          (if 0 ≤ d₁ then d₁ else 0) + d₂ ≤ h ∧
          (if d₁ < 0 then -d₁ else 0) ≤ (h - 1 : ℕ) ∧
          d₁ + (h + 1 : ℤ) * d₂ = z := by
      intro z hz1 hz2
      let S : Set ℤ := {w | ∃ d₁ d₂ : ℤ, 0 ≤ d₂ ∧
        (if 0 ≤ d₁ then d₁ else 0) + d₂ ≤ h ∧
        (if d₁ < 0 then -d₁ else 0) ≤ (h - 1 : ℕ) ∧
        d₁ + (h + 1 : ℤ) * d₂ = w}
      have hres : z ∈ S := cover_Icc_of_step
        (S := S)
        (fun d₂ => (1 - (h : ℤ)) + (h + 1) * d₂)
        (fun d₂ => ((h : ℤ) - d₂) + (h + 1) * d₂)
        0 h (by omega)
        (fun d₂ hd₂0 hd₂h w hw1 hw2 => by
          refine ⟨w - (h + 1) * d₂, d₂, hd₂0, ?_, ?_, by ring⟩
          · split_ifs <;> omega
          · split_ifs <;> omega)
        (fun d₂ _ _ => by nlinarith)
        (by nlinarith)
        (by nlinarith)
      exact hres
    obtain ⟨d₁, d₂, hd₂, hpos, hneg, heq⟩ := hcov x (by omega) (by nlinarith)
    refine delta1_mem_forbiddenSet hh ![d₁, d₂] ?_ ?_ ?_
    · rw [Fin.sum_univ_two]
      change (if 0 ≤ d₁ then d₁ else 0) + (if 0 ≤ d₂ then d₂ else 0) ≤ (h : ℤ)
      rw [if_pos hd₂]; exact hpos
    · rw [Fin.sum_univ_two]
      change (if d₁ < 0 then -d₁ else 0) + (if d₂ < 0 then -d₂ else 0) ≤ ((h - 1 : ℕ) : ℤ)
      rw [if_neg (by omega : ¬ d₂ < 0)]; omega
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
        Fin.val_one, hg1, hg2]
      push_cast; linarith
  · rintro ⟨r, hr1, hr2, m, m', hm, hm', heq⟩
    rw [Fin.sum_univ_two] at hm hm' heq
    simp only [Fin.val_zero, Fin.val_one, hg1, hg2] at heq
    push_cast at heq
    by_cases hr_eq : r = 1
    · subst hr_eq
      have hm'_nn : 0 ≤ (m' 0 : ℤ) + ((h : ℤ) + 1) * (m' 1 : ℤ) := by positivity
      have h1 : ((h : ℤ) ^ 2 + (h : ℤ) + 1) ≤ (m 0 : ℤ) + ((h : ℤ) + 1) * (m 1 : ℤ) := by
        simp only [Nat.cast_one, one_mul] at heq
        linarith only [heq, hm'_nn]
      have h2 : (m 0 : ℤ) + (m 1 : ℤ) ≤ h := by exact_mod_cast hm
      have h3 : (m 0 : ℤ) + (h + 1) * (m 1 : ℤ) ≤ h * (h + 1) := by
        nlinarith only [h2, show (0 : ℤ) ≤ m 0 by positivity, show (0 : ℤ) ≤ h by positivity]
      linarith only [h1, h3]
    · have hr2Z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (show 2 ≤ r by omega)
      have hm'_nn : 0 ≤ (m' 0 : ℤ) + (h + 1) * (m' 1 : ℤ) := by positivity
      have h2 : (m 0 : ℤ) + (m 1 : ℤ) ≤ h := by exact_mod_cast hm
      have h3 : (m 0 : ℤ) + (h + 1) * (m 1 : ℤ) ≤ h * (h + 1) := by
        nlinarith only [h2, show (0 : ℤ) ≤ m 0 by positivity, show (0 : ℤ) ≤ h by positivity]
      have h4 : (2 : ℤ) * ((h : ℤ) ^ 2 + h + 1) ≤ (r : ℤ) * ((h : ℤ) ^ 2 + h + 1) := by
        nlinarith only [hr2Z, show (0 : ℤ) ≤ (h : ℤ) ^ 2 + h + 1 by positivity]
      have h5 : (r : ℤ) * ((h : ℤ) ^ 2 + h + 1) ≤ (m 0 : ℤ) + (h + 1) * (m 1 : ℤ) := by
        nlinarith only [heq, hm'_nn]
      nlinarith only [h3, h4, h5, show (1 : ℤ) ≤ h by exact_mod_cast hh]

lemma greedyBh_four {h : ℕ} (hh : 1 ≤ h) :
    greedyBh h 4 = ((h + 3) / 2) * h ^ 2 + (3 * h + 2) / 2 := by
  have hg1 := greedyBh_one hh
  have hg2 := greedyBh_two hh
  have hg3 := greedyBh_three hh
  by_cases hh1 : h = 1
  · subst hh1
    refine greedyBh_succ_eq_of_mex hh ?_ ?_
    · intro x hx
      have hx' : x ≤ 3 := by omega
      interval_cases x
      · exact delta1_mem_forbiddenSet hh ![0, 0, 0] (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]) (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]) (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hg1, hg2, hg3])
      · exact delta1_mem_forbiddenSet hh ![1, 0, 0] (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]) (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]) (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hg1, hg2, hg3])
      · exact delta1_mem_forbiddenSet hh ![0, 1, 0] (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]) (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]) (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hg1, hg2, hg3])
      · exact delta1_mem_forbiddenSet hh ![0, 0, 1] (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]) (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]) (by rw [Fin.sum_univ_three]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hg1, hg2, hg3])
    · rintro ⟨r, hr1, hr2, m, m', hm, hm', heq⟩
      have hr : r = 1 := by omega
      subst hr
      rw [Fin.sum_univ_three] at hm hm' heq
      have h0 : m' 0 = 0 ∧ m' 1 = 0 ∧ m' 2 = 0 := by omega
      have hup : (m 0 : ℤ) + 2 * m 1 + 3 * m 2 ≤ 3 := by omega
      simp [hg1, hg2, hg3, h0.1, h0.2.1, h0.2.2] at heq
      omega
  have hh2 : 2 ≤ h := by omega
  set target : ℕ := ((h + 3) / 2) * h ^ 2 + (3 * h + 2) / 2
  have htarget_eq : (target : ℤ) = (h : ℤ) ^ 2 * ((h + 3) / 2 : ℕ) + ((3 * h) / 2 : ℕ) + 1 := by
    have hdiv : (3 * h + 2) / 2 = (3 * h) / 2 + 1 := by omega
    change ((((h + 3) / 2) * h ^ 2 + (3 * h + 2) / 2 : ℕ) : ℤ) = _
    rw [hdiv]; push_cast; ring
  let S : Set ℤ := {w | ∃ d₁ d₂ d₃ : ℤ,
    (if 0 ≤ d₁ then d₁ else 0) + (if 0 ≤ d₂ then d₂ else 0) + (if 0 ≤ d₃ then d₃ else 0) ≤ h ∧
    (if d₁ < 0 then -d₁ else 0) + (if d₂ < 0 then -d₂ else 0) + (if d₃ < 0 then -d₃ else 0) ≤
      (h - 1 : ℕ) ∧
    d₁ + (h + 1 : ℤ) * d₂ + ((h : ℤ) ^ 2 + h + 1) * d₃ = w}
  have hpart1 : ∀ z : ℤ, 0 ≤ z →
      z ≤ ((h / 2 : ℕ) : ℤ) * (h + 1) + (((h + 1) / 2 : ℕ) : ℤ) * (h ^ 2 + h + 1) → z ∈ S := by
    intro z hz1 hz2
    let l2 (d3 : ℤ) : ℤ := if d3 = 0 then 1 - h else -(h - d3)
    let u2 (d3 : ℤ) : ℤ := h - d3
    let l1 (d3 d2 : ℤ) : ℤ := if d2 < 0 then 1 - h - d2 else 1 - h
    let u1 (d3 d2 : ℤ) : ℤ := if 0 ≤ d2 then h - d3 - d2 else h - d3
    let g2fun (d3 d2 : ℤ) : ℤ := u1 d3 d2 + (h + 1) * d2 + (h ^ 2 + h + 1) * d3
    let f2fun (d3 d2 : ℤ) : ℤ := l1 d3 d2 + (h + 1) * d2 + (h ^ 2 + h + 1) * d3
    have hcov_d2 : ∀ d3 : ℤ, 0 ≤ d3 → d3 ≤ ((h + 1) / 2 : ℕ) →
        ∀ d2 : ℤ, l2 d3 ≤ d2 → d2 ≤ u2 d3 →
        ∀ w, f2fun d3 d2 ≤ w → w ≤ g2fun d3 d2 → w ∈ S := by
      intro d3 hd3_0 hd3_u d2 hd2_l hd2_u w hw1 hw2
      set d1 := w - (h + 1) * d2 - (h ^ 2 + h + 1) * d3
      refine ⟨d1, d2, d3, ?_, ?_, by dsimp [d1]; ring⟩
      · have h1 : l1 d3 d2 ≤ d1 := by dsimp [d1, f2fun] at hw1 ⊢; linarith only [hw1]
        have h2 : d1 ≤ u1 d3 d2 := by dsimp [d1, g2fun] at hw2 ⊢; linarith only [hw2]
        rw [if_pos hd3_0]
        by_cases hd2p : 0 ≤ d2
        · have hu1 : u1 d3 d2 = h - d3 - d2 := if_pos hd2p
          rw [if_pos hd2p]; dsimp [u2] at hd2_u
          by_cases hd1p : 0 ≤ d1
          · rw [if_pos hd1p]; omega
          · rw [if_neg hd1p]; omega
        · have hu1 : u1 d3 d2 = h - d3 := if_neg hd2p
          rw [if_neg hd2p]
          by_cases hd1p : 0 ≤ d1
          · rw [if_pos hd1p]; omega
          · rw [if_neg hd1p]; omega
      · have h1 : l1 d3 d2 ≤ d1 := by dsimp [d1, f2fun] at hw1 ⊢; linarith only [hw1]
        have h2 : d1 ≤ u1 d3 d2 := by dsimp [d1, g2fun] at hw2 ⊢; linarith only [hw2]
        rw [if_neg (by omega : ¬ d3 < 0)]
        by_cases hd2n : d2 < 0
        · have hl1 : l1 d3 d2 = 1 - h - d2 := if_pos hd2n
          rw [hl1] at h1
          rw [if_pos hd2n]; dsimp [l2] at hd2_l
          have hd2_ge : 1 - (h : ℤ) ≤ d2 := by split_ifs at hd2_l <;> omega
          by_cases hd1n : d1 < 0
          · rw [if_pos hd1n]; omega
          · rw [if_neg hd1n]; omega
        · have hl1 : l1 d3 d2 = 1 - h := if_neg hd2n
          rw [hl1] at h1
          rw [if_neg hd2n]
          by_cases hd1n : d1 < 0
          · rw [if_pos hd1n]; omega
          · rw [if_neg hd1n]; omega
    have hgap_d2 : ∀ d3 : ℤ, 0 ≤ d3 → d3 ≤ ((h + 1) / 2 : ℕ) →
        ∀ d2 : ℤ, l2 d3 ≤ d2 → d2 < u2 d3 → f2fun d3 (d2 + 1) ≤ g2fun d3 d2 + 1 := by
      intro d3 hd3_0 hd3_u d2 hd2_l hd2_u
      dsimp [f2fun, g2fun, l1, u1, l2, u2] at hd2_l hd2_u ⊢
      have hd2_ge : d3 - (h : ℤ) ≤ d2 := by split_ifs at hd2_l <;> omega
      rcases lt_or_ge d2 0 with h2n | h2p
      · rw [if_neg (by omega : ¬ 0 ≤ d2)]
        by_cases h2p1 : d2 + 1 < 0
        · rw [if_pos h2p1]; linarith only [hd2_ge, hd3_u]
        · rw [if_neg h2p1]; have : d2 = -1 := by omega
          have h2h : d3 ≤ (h : ℤ) - 1 := by linarith only [hd2_ge, h2n, h2p1]
          linarith only [h2h, this]
      · rw [if_pos h2p, if_neg (by omega : ¬ d2 + 1 < 0)]
        linarith only [hd2_u]
    have hcov_d3 : ∀ d3 : ℤ, 0 ≤ d3 → d3 ≤ ((h + 1) / 2 : ℕ) →
        ∀ w, f2fun d3 (l2 d3) ≤ w → w ≤ g2fun d3 (u2 d3) → w ∈ S := fun d3 h0 hu w hw1 hw2 =>
      cover_Icc_of_step (f2fun d3) (g2fun d3) (l2 d3) (u2 d3) (by dsimp [l2, u2]; split_ifs <;> omega)
        (hcov_d2 d3 h0 hu) (hgap_d2 d3 h0 hu) hw1 hw2
    have hgap_d3 : ∀ d3 : ℤ, 0 ≤ d3 → d3 < ((h + 1) / 2 : ℕ) →
        f2fun (d3 + 1) (l2 (d3 + 1)) ≤ g2fun d3 (u2 d3) + 1 := by
      intro d3 hd3_0 hd3_u
      dsimp [f2fun, g2fun, l1, u1, l2, u2]
      have hne0 : d3 + 1 ≠ 0 := by omega
      rw [if_neg hne0]
      have hneg_l : -(h - (d3 + 1)) < 0 := by omega
      have hpos_u : 0 ≤ h - d3 := by omega
      rw [if_pos hneg_l, if_pos hpos_u]
      have hbd : 2 * d3 ≤ (h : ℤ) - 1 := by omega
      have hgoal : 2 * ((1 - (h : ℤ) - (-(h - (d3 + 1))) + (h + 1) * (-(h - (d3 + 1))) + (h ^ 2 + h + 1) * (d3 + 1)) -
          ((h : ℤ) - d3 - (h - d3) + (h + 1) * (h - d3) + (h ^ 2 + h + 1) * d3)) =
          2 * (h : ℤ) * (2 * d3 - h) + 2 * d3 + 4 := by ring
      have hmul : 2 * (h : ℤ) * (2 * d3 - h) ≤ -2 * (h : ℤ) := by
        have := mul_le_mul_of_nonneg_left (show 2 * d3 - (h : ℤ) ≤ -1 by omega)
          (show (0 : ℤ) ≤ 2 * (h : ℤ) by omega)
        linarith only [this]
      linarith only [hgoal, hmul, hbd, hh2]
    have hfa : f2fun 0 (l2 0) ≤ 0 := by
      dsimp [f2fun, l1, l2]
      rw [if_pos (by omega : 1 - (h : ℤ) < 0)]
      nlinarith only [hh2]
    set d3_top : ℤ := (((h + 1) / 2 : ℕ) : ℤ)
    have hd3_top_0 : 0 ≤ d3_top := by omega
    have hgb_eq : g2fun d3_top (u2 d3_top) =
        ((h / 2 : ℕ) : ℤ) * (h + 1) + d3_top * (h ^ 2 + h + 1) := by
      have hu2_eq : u2 d3_top = ((h / 2 : ℕ) : ℤ) := by dsimp [u2, d3_top]; omega
      have hu1_eq : u1 d3_top (u2 d3_top) = 0 := by
        dsimp [u1, u2, d3_top]
        rw [if_pos (by omega : (0 : ℤ) ≤ (h : ℤ) - ((h : ℤ) + 1) / 2)]
        omega
      dsimp [g2fun]; rw [hu1_eq, hu2_eq]
      have hh2eq : ((h / 2 : ℕ) : ℤ) = (h : ℤ) / 2 := by omega
      rw [hh2eq]; ring
    exact cover_Icc_of_step (fun d3 => f2fun d3 (l2 d3)) (fun d3 => g2fun d3 (u2 d3))
      0 d3_top hd3_top_0 hcov_d3 hgap_d3 (le_trans hfa hz1) (by rw [hgb_eq]; exact hz2)
  refine greedyBh_succ_eq_of_mex hh ?_ ?_
  · intro x hx
    have hS_x : (x : ℤ) ∈ S := by
      by_cases h1 : (x : ℤ) ≤
          ((h / 2 : ℕ) : ℤ) * (h + 1) + (((h + 1) / 2 : ℕ) : ℤ) * (h ^ 2 + h + 1)
      · exact hpart1 x (by omega) h1
      · -- Second interval from Appendix A (eq:gamma4 part2)
        have hhh2 : 2 ≤ h := by
          by_contra hh1
          have heq1 : h = 1 := by omega
          subst heq1
          norm_num [target] at hx h1
          omega
        set d3 : ℤ := (((h + 3) / 2 : ℕ) : ℤ)
        set d2 : ℤ := -(((h + 1) / 2 : ℕ) : ℤ)
        set d1 : ℤ := (x : ℤ) - d2 * (h + 1) - d3 * (h ^ 2 + h + 1)
        refine ⟨d1, d2, d3, ?_, ?_, by dsimp [d1]; ring⟩
        · have hlo : ((h ^ 2 + h + 1 : ℤ) * d3 - h * ((h + 1) / 2 : ℕ) - h + 1) ≤ (x : ℤ) := by
            have hgap : (h ^ 2 + h + 1 : ℤ) * d3 - h * ((h + 1) / 2 : ℕ) - h + 1 ≤
                ((h / 2 : ℕ) : ℤ) * (h + 1) + (((h + 1) / 2 : ℕ) : ℤ) * (h ^ 2 + h + 1) + 1 := by
              have hd3s : d3 = (((h + 1) / 2 : ℕ) : ℤ) + 1 := by dsimp [d3]; omega
              have hpar : (((h + 1) / 2 : ℕ) : ℤ) + ((h / 2 : ℕ) : ℤ) = (h : ℤ) := by omega
              rw [hd3s]
              have heq_g : ((h / 2 : ℕ) : ℤ) * (h + 1) + (((h + 1) / 2 : ℕ) : ℤ) * (h ^ 2 + h + 1) + 1 -
                  ((h ^ 2 + h + 1 : ℤ) * ((((h + 1) / 2 : ℕ) : ℤ) + 1) - h * ((h + 1) / 2 : ℕ) - h + 1) =
                  (h : ℤ) * (h / 2 : ℕ) + (h / 2 : ℕ) + h * ((h + 1) / 2 : ℕ) - h ^ 2 - 1 := by ring
              have hmul : (h : ℤ) * (h / 2 : ℕ) + h * ((h + 1) / 2 : ℕ) = h ^ 2 := by
                calc (h : ℤ) * (h / 2 : ℕ) + h * ((h + 1) / 2 : ℕ)
                    = h * (((h + 1) / 2 : ℕ) + (h / 2 : ℕ)) := by ring
                  _ = h * h := by rw [hpar]
                  _ = h ^ 2 := by ring
              linarith only [heq_g, hmul, show (1 : ℤ) ≤ (h / 2 : ℕ) by omega]
            omega
          have hhi : (x : ℤ) ≤ (h : ℤ) ^ 2 * d3 + ((3 * h) / 2 : ℕ) := by
            have : (x : ℤ) < (target : ℤ) := by exact_mod_cast hx
            omega
          have hd1_hi : d1 ≤ h - d3 := by
            have hpar : ((h : ℤ) + 1) / 2 + (h : ℤ) / 2 = (h : ℤ) := by omega
            have h3h : (3 * (h : ℤ)) / 2 = (h : ℤ) + (h : ℤ) / 2 := by omega
            have hd3s : d3 = ((h : ℤ) + 1) / 2 + 1 := by dsimp [d3]; omega
            have h3eq : (((3 * h) / 2 : ℕ) : ℤ) = (3 * (h : ℤ)) / 2 := by omega
            have hhi' : (x : ℤ) ≤ (h : ℤ) ^ 2 * d3 + (3 * (h : ℤ)) / 2 := by
              linarith only [hhi, h3eq]
            have halg : d1 = (x : ℤ) - ((h : ℤ) ^ 2 * d3 + (3 * (h : ℤ)) / 2) + ((h : ℤ) - d3) := by
              dsimp [d1, d2]
              have hp1 : (((h + 1) / 2 : ℕ) : ℤ) = ((h : ℤ) + 1) / 2 := by omega
              rw [h3h, hd3s]
              try rw [hp1]
              linear_combination hpar
            linarith only [halg, hhi']
          have hd2_neg : ¬ 0 ≤ d2 := by dsimp [d2]; omega
          have hd3_pos : 0 ≤ d3 := by dsimp [d3]; omega
          rw [if_neg hd2_neg, if_pos hd3_pos]; split_ifs <;> omega
        · have hlo : ((h ^ 2 + h + 1 : ℤ) * d3 - h * ((h + 1) / 2 : ℕ) - h + 1) ≤ (x : ℤ) := by
            have hgap : (h ^ 2 + h + 1 : ℤ) * d3 - h * ((h + 1) / 2 : ℕ) - h + 1 ≤
                ((h / 2 : ℕ) : ℤ) * (h + 1) + (((h + 1) / 2 : ℕ) : ℤ) * (h ^ 2 + h + 1) + 1 := by
              have hd3s : d3 = (((h + 1) / 2 : ℕ) : ℤ) + 1 := by dsimp [d3]; omega
              have hpar : (((h + 1) / 2 : ℕ) : ℤ) + ((h / 2 : ℕ) : ℤ) = (h : ℤ) := by omega
              rw [hd3s]
              have heq_g : ((h / 2 : ℕ) : ℤ) * (h + 1) + (((h + 1) / 2 : ℕ) : ℤ) * (h ^ 2 + h + 1) + 1 -
                  ((h ^ 2 + h + 1 : ℤ) * ((((h + 1) / 2 : ℕ) : ℤ) + 1) - h * ((h + 1) / 2 : ℕ) - h + 1) =
                  (h : ℤ) * (h / 2 : ℕ) + (h / 2 : ℕ) + h * ((h + 1) / 2 : ℕ) - h ^ 2 - 1 := by ring
              have hmul : (h : ℤ) * (h / 2 : ℕ) + h * ((h + 1) / 2 : ℕ) = h ^ 2 := by
                calc (h : ℤ) * (h / 2 : ℕ) + h * ((h + 1) / 2 : ℕ)
                    = h * (((h + 1) / 2 : ℕ) + (h / 2 : ℕ)) := by ring
                  _ = h * h := by rw [hpar]
                  _ = h ^ 2 := by ring
              linarith only [heq_g, hmul, show (1 : ℤ) ≤ (h / 2 : ℕ) by omega]
            omega
          have hd1_lo : 1 - h + ((h + 1) / 2 : ℕ) ≤ d1 := by
            have halg : d1 - (1 - h + (((h + 1) / 2 : ℕ) : ℤ)) =
                (x : ℤ) - ((h ^ 2 + h + 1 : ℤ) * d3 - h * ((h + 1) / 2 : ℕ) - h + 1) := by
              dsimp [d1, d2]; ring
            linarith only [halg, hlo]
          have hd2_neg : d2 < 0 := by dsimp [d2]; omega
          have hd3_nneg : ¬ d3 < 0 := by dsimp [d3]; omega
          rw [if_pos hd2_neg, if_neg hd3_nneg]; split_ifs <;> dsimp [d2] at * <;> omega
    obtain ⟨d1, d2, d3, hpos, hneg, heq⟩ := hS_x
    refine delta1_mem_forbiddenSet hh ![d1, d2, d3] ?_ ?_ ?_
    · rw [Fin.sum_univ_three]
      change (if 0 ≤ d1 then d1 else 0) + (if 0 ≤ d2 then d2 else 0) + (if 0 ≤ d3 then d3 else 0) ≤ (h : ℤ)
      exact hpos
    · rw [Fin.sum_univ_three]
      change (if d1 < 0 then -d1 else 0) + (if d2 < 0 then -d2 else 0) + (if d3 < 0 then -d3 else 0) ≤ ((h - 1 : ℕ) : ℤ)
      exact hneg
    · rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, hg1, hg2, hg3]
      push_cast; linarith
  · rintro ⟨r, hr1, hr2, m, m', hm, hm', heq⟩
    rw [Fin.sum_univ_three] at hm hm' heq
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hg1, hg2, hg3] at heq
    push_cast at heq
    by_cases hr_eq : r = 1
    · subst hr_eq
      set d1 : ℤ := (m 0 : ℤ) - m' 0
      set d2 : ℤ := (m 1 : ℤ) - m' 1
      set d3 : ℤ := (m 2 : ℤ) - m' 2
      have hsum_pos : (if 0 ≤ d1 then d1 else 0) + (if 0 ≤ d2 then d2 else 0) +
          (if 0 ≤ d3 then d3 else 0) ≤ (h : ℤ) := by
        have hmZ : (m 0 : ℤ) + m 1 + m 2 ≤ h := by exact_mod_cast hm
        have h1 : (if 0 ≤ d1 then d1 else 0) ≤ m 0 := by dsimp [d1]; split_ifs <;> omega
        have h2 : (if 0 ≤ d2 then d2 else 0) ≤ m 1 := by dsimp [d2]; split_ifs <;> omega
        have h3 : (if 0 ≤ d3 then d3 else 0) ≤ m 2 := by dsimp [d3]; split_ifs <;> omega
        omega
      have hsum_neg : (if d1 < 0 then -d1 else 0) + (if d2 < 0 then -d2 else 0) +
          (if d3 < 0 then -d3 else 0) ≤ (h - 1 : ℕ) := by
        have hm'Z : (m' 0 : ℤ) + m' 1 + m' 2 ≤ (h - 1 : ℕ) := by exact_mod_cast hm'
        have h1 : (if d1 < 0 then -d1 else 0) ≤ m' 0 := by dsimp [d1]; split_ifs <;> omega
        have h2 : (if d2 < 0 then -d2 else 0) ≤ m' 1 := by dsimp [d2]; split_ifs <;> omega
        have h3 : (if d3 < 0 then -d3 else 0) ≤ m' 2 := by dsimp [d3]; split_ifs <;> omega
        omega
      have heq' : d1 + (h + 1 : ℤ) * d2 + ((h : ℤ) ^ 2 + h + 1) * d3 =
          (h : ℤ) ^ 2 * ((h + 3) / 2 : ℕ) + ((3 * h) / 2 : ℕ) + 1 := by
        have h1 : (target : ℤ) = d1 + (h + 1 : ℤ) * d2 + ((h : ℤ) ^ 2 + h + 1) * d3 := by
          dsimp [d1, d2, d3]; push_cast at heq; linarith
        linarith [htarget_eq]
      have hd1_lo : 1 - (h : ℤ) ≤ d1 := by split_ifs at hsum_neg <;> omega
      have hd2_lo : 1 - (h : ℤ) ≤ d2 := by split_ifs at hsum_neg <;> omega
      have hd1_hi : d1 ≤ h := by split_ifs at hsum_pos <;> omega
      have hd2_hi : d2 ≤ h := by split_ifs at hsum_pos <;> omega
      have hd3_le : d3 ≤ ((h + 3) / 2 : ℕ) := by
        by_contra hgt
        have hd3_ge : ((h + 3) / 2 : ℕ) + 1 ≤ d3 := by omega
        have hlb : (1 - (h : ℤ)) + (h + 1) * (1 - (h : ℤ)) +
            ((h : ℤ) ^ 2 + h + 1) * (((h + 3) / 2 : ℕ) + 1) ≤
            d1 + (h + 1 : ℤ) * d2 + ((h : ℤ) ^ 2 + h + 1) * d3 := by
          have h1 := mul_le_mul_of_nonneg_left hd2_lo (show (0 : ℤ) ≤ h + 1 by omega)
          have h2 := mul_le_mul_of_nonneg_left hd3_ge (show (0 : ℤ) ≤ (h : ℤ) ^ 2 + h + 1 by positivity)
          linarith only [hd1_lo, h1, h2]
        have hstrict : (h : ℤ) ^ 2 * ((h + 3) / 2 : ℕ) + ((3 * h) / 2 : ℕ) + 1 <
            (1 - (h : ℤ)) + (h + 1) * (1 - (h : ℤ)) +
            ((h : ℤ) ^ 2 + h + 1) * (((h + 3) / 2 : ℕ) + 1) := by
          have hdiff : ((1 - (h : ℤ)) + (h + 1) * (1 - (h : ℤ)) +
              ((h : ℤ) ^ 2 + h + 1) * (((h + 3) / 2 : ℕ) + 1)) -
              ((h : ℤ) ^ 2 * ((h + 3) / 2 : ℕ) + ((3 * h) / 2 : ℕ) + 1) =
              ((h : ℤ) + 1) * (((h + 3) / 2 : ℕ) : ℤ) + 2 - ((3 * h) / 2 : ℕ) := by ring
          have hd_lo : (h : ℤ) + 2 ≤ 2 * (((h + 3) / 2 : ℕ) : ℤ) := by omega
          have hb_hi : 2 * (((3 * h) / 2 : ℕ) : ℤ) ≤ 3 * (h : ℤ) := by omega
          have hmul : ((h : ℤ) + 1) * ((h : ℤ) + 2) ≤ 2 * (((h : ℤ) + 1) * (((h + 3) / 2 : ℕ) : ℤ)) := by
            have := mul_le_mul_of_nonneg_left hd_lo (show (0 : ℤ) ≤ h + 1 by omega)
            linarith only [this]
          have hexp : ((h : ℤ) + 1) * ((h : ℤ) + 2) + 4 - 3 * (h : ℤ) = (h : ℤ) ^ 2 + 6 := by ring
          have hpos2 : 0 < 2 * (((h : ℤ) + 1) * (((h + 3) / 2 : ℕ) : ℤ) + 2 - ((3 * h) / 2 : ℕ)) := by
            linarith only [hmul, hb_hi, hexp, sq_nonneg (h : ℤ)]
          linarith only [hdiff, hpos2]
        linarith only [heq', hlb, hstrict]
      have hd3_ge : ((h + 3) / 2 : ℕ) ≤ d3 := by
        by_contra hlt
        have hd3_hi : d3 ≤ ((h + 1) / 2 : ℕ) := by omega
        have hd12 : d1 + d2 ≤ (h : ℤ) - d3 := by
          have h1 : d1 ≤ if 0 ≤ d1 then d1 else 0 := by split_ifs <;> omega
          have h2 : d2 ≤ if 0 ≤ d2 then d2 else 0 := by split_ifs <;> omega
          have h3 : d3 ≤ if 0 ≤ d3 then d3 else 0 := by split_ifs <;> omega
          omega
        have hub : d1 + (h + 1 : ℤ) * d2 + ((h : ℤ) ^ 2 + h + 1) * d3 ≤
            ((h : ℤ) - ((h + 1) / 2 : ℕ)) * (h + 1) +
            ((h + 1) / 2 : ℕ) * ((h : ℤ) ^ 2 + h + 1) := by
          have hm1 : d1 + d2 ≤ (h : ℤ) - d3 := hd12
          have h2le : (h : ℤ) * d2 ≤ (h : ℤ) * ((h : ℤ) - d3) := by
            have hd2_ub : d2 ≤ (h : ℤ) - d3 := by
              have h1 : d2 ≤ if 0 ≤ d2 then d2 else 0 := by split_ifs <;> omega
              have h2 : d3 ≤ if 0 ≤ d3 then d3 else 0 := by split_ifs <;> omega
              have h3 : 0 ≤ if 0 ≤ d1 then d1 else 0 := by split_ifs <;> omega
              omega
            exact mul_le_mul_of_nonneg_left hd2_ub (by omega)
          have hstep1 : d1 + ((h : ℤ) + 1) * d2 ≤ ((h : ℤ) - d3) * ((h : ℤ) + 1) := by
            linarith only [hm1, h2le]
          have halg : ((h : ℤ) - d3) * ((h : ℤ) + 1) + ((h : ℤ) ^ 2 + h + 1) * d3 =
              (h : ℤ) * (h + 1) + (h : ℤ) ^ 2 * d3 := by ring
          have halg2 : ((h : ℤ) - ((h + 1) / 2 : ℕ)) * ((h : ℤ) + 1) +
              (((h + 1) / 2 : ℕ) : ℤ) * ((h : ℤ) ^ 2 + h + 1) =
              (h : ℤ) * (h + 1) + (h : ℤ) ^ 2 * (((h + 1) / 2 : ℕ) : ℤ) := by ring
          have hstep2 : (h : ℤ) ^ 2 * d3 ≤ (h : ℤ) ^ 2 * (((h + 1) / 2 : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left hd3_hi (sq_nonneg _)
          linarith only [hstep1, halg, halg2, hstep2]
        have hstrict : ((h : ℤ) - ((h + 1) / 2 : ℕ)) * (h + 1) +
            ((h + 1) / 2 : ℕ) * ((h : ℤ) ^ 2 + h + 1) <
            (h : ℤ) ^ 2 * ((h + 3) / 2 : ℕ) + ((3 * h) / 2 : ℕ) + 1 := by
          have hstep : (((h + 3) / 2 : ℕ) : ℤ) = (((h + 1) / 2 : ℕ) : ℤ) + 1 := by omega
          have hdiff : ((h : ℤ) ^ 2 * ((h + 3) / 2 : ℕ) + ((3 * h) / 2 : ℕ) + 1) -
              (((h : ℤ) - ((h + 1) / 2 : ℕ)) * (h + 1) +
                ((h + 1) / 2 : ℕ) * ((h : ℤ) ^ 2 + h + 1)) =
              ((3 * h) / 2 : ℕ) + 1 - (h : ℤ) := by rw [hstep]; ring
          have hgt : (h : ℤ) < (((3 * h) / 2 : ℕ) : ℤ) + 1 := by omega
          linarith only [hdiff, hgt]
        linarith only [heq', hub, hstrict]
      have hd3_eq : d3 = ((h + 3) / 2 : ℕ) := by omega
      rw [hd3_eq] at heq'
      have hred : d1 + (h + 1 : ℤ) * (d2 + ((h + 1) / 2 : ℕ)) = ((h / 2 : ℕ) : ℤ) := by
        have hstep : ((h + 3) / 2 : ℕ) = ((h + 1) / 2 : ℕ) + 1 := by omega
        have h3h : ((3 * h) / 2 : ℕ) = h + (h / 2 : ℕ) := by omega
        have hpar : ((h + 1) / 2 : ℕ) + (h / 2 : ℕ) = h := by omega
        have hstZ : (((h + 3) / 2 : ℕ) : ℤ) = ((h + 1) / 2 : ℕ) + 1 := by exact_mod_cast hstep
        have h3Z : (((3 * h) / 2 : ℕ) : ℤ) = h + (h / 2 : ℕ) := by exact_mod_cast h3h
        have hpZ : (((h + 1) / 2 : ℕ) : ℤ) + (h / 2 : ℕ) = h := by exact_mod_cast hpar
        rw [hstZ, h3Z] at heq'
        linarith
      set q := d2 + ((h + 1) / 2 : ℕ)
      have hq_cases : q = 0 ∨ q = 1 := by
        by_contra hnot
        by_cases hq_le : q ≤ -1
        · have hd1_eq : d1 = ((h / 2 : ℕ) : ℤ) - (h + 1) * q := by linarith only [hred]
          have hqm := mul_le_mul_of_nonneg_left hq_le (show (0 : ℤ) ≤ (h : ℤ) + 1 by omega)
          have hlb : (h : ℤ) + 1 ≤ d1 := by linarith only [hd1_eq, hqm, show (0 : ℤ) ≤ ((h / 2 : ℕ) : ℤ) by omega]
          linarith only [hlb, hd1_hi]
        · have hq_ge : 2 ≤ q := by omega
          have hd1_eq : d1 = ((h / 2 : ℕ) : ℤ) - (h + 1) * q := by linarith only [hred]
          have hqm := mul_le_mul_of_nonneg_left hq_ge (show (0 : ℤ) ≤ (h : ℤ) + 1 by omega)
          have hub : d1 ≤ -(h : ℤ) - 2 := by linarith only [hd1_eq, hqm, show ((h / 2 : ℕ) : ℤ) ≤ h by omega]
          linarith only [hub, hd1_lo]
      rcases hq_cases with hq0 | hq1
      · have hd1_eq : d1 = ((h / 2 : ℕ) : ℤ) := by rw [hq0] at hred; linarith only [hred]
        have h1 : (if 0 ≤ d1 then d1 else 0) = d1 := if_pos (by omega)
        have h3 : (if 0 ≤ d3 then d3 else 0) = d3 := if_pos (by omega)
        have h2 : 0 ≤ (if 0 ≤ d2 then d2 else 0) := by split_ifs <;> omega
        rw [h1, h3, hd1_eq, hd3_eq] at hsum_pos
        omega
      · have hd1_eq : d1 = ((h / 2 : ℕ) : ℤ) - (h + 1) := by rw [hq1] at hred; linarith only [hred]
        have hd2_eq : d2 = 1 - ((h + 1) / 2 : ℕ) := by dsimp only [q] at hq1; linarith only [hq1]
        have h1 : (if d1 < 0 then -d1 else 0) = -d1 := if_pos (by omega)
        have h2 : (if d2 < 0 then -d2 else 0) = -d2 := by
          split_ifs with hlt
          · rfl
          · have : ((h + 1) / 2 : ℕ) = 1 := by omega
            omega
        have h3 : 0 ≤ (if d3 < 0 then -d3 else 0) := by split_ifs <;> omega
        rw [h1, h2, hd1_eq, hd2_eq] at hsum_neg
        omega
    · have hr2' : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (show 2 ≤ r by omega)
      have hmZ : (m 0 : ℤ) + m 1 + m 2 ≤ h := by exact_mod_cast hm
      have hcoef_nn : (0 : ℤ) ≤ (h : ℤ) ^ 2 + h + 1 := by positivity
      have hup : (m 0 : ℤ) - m' 0 + (h + 1) * (m 1 - m' 1) +
          ((h : ℤ) ^ 2 + h + 1) * (m 2 - m' 2) ≤ h * ((h : ℤ) ^ 2 + h + 1) := by
        have h0 : (m 0 : ℤ) - m' 0 ≤ (m 0 : ℤ) * ((h : ℤ) ^ 2 + h + 1) := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ (h : ℤ) ^ 2 + h + 1 by
            linarith only [sq_nonneg (h : ℤ), hh2])
            (show (0 : ℤ) ≤ (m 0 : ℤ) by positivity)
          linarith only [this, show (0 : ℤ) ≤ (m' 0 : ℤ) by positivity]
        have h1 : ((h : ℤ) + 1) * ((m 1 : ℤ) - m' 1) ≤ (m 1 : ℤ) * ((h : ℤ) ^ 2 + h + 1) := by
          have h1a : ((h : ℤ) + 1) * ((m 1 : ℤ) - m' 1) ≤ ((h : ℤ) + 1) * (m 1 : ℤ) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h1b := mul_le_mul_of_nonneg_left (show (h : ℤ) + 1 ≤ (h : ℤ) ^ 2 + h + 1 by
            linarith only [sq_nonneg (h : ℤ)]) (show (0 : ℤ) ≤ (m 1 : ℤ) by positivity)
          linarith only [h1a, h1b, mul_comm ((h : ℤ) + 1) (m 1 : ℤ)]
        have h2 : ((h : ℤ) ^ 2 + h + 1) * ((m 2 : ℤ) - m' 2) ≤ (m 2 : ℤ) * ((h : ℤ) ^ 2 + h + 1) := by
          have := mul_le_mul_of_nonneg_right (show (m 2 : ℤ) - m' 2 ≤ (m 2 : ℤ) by omega) hcoef_nn
          linarith only [this, mul_comm ((h : ℤ) ^ 2 + h + 1) ((m 2 : ℤ) - m' 2)]
        have hsum_m := mul_le_mul_of_nonneg_right hmZ hcoef_nn
        rw [add_mul, add_mul] at hsum_m
        linarith only [h0, h1, h2, hsum_m]
      have h2t : (h : ℤ) * ((h : ℤ) ^ 2 + h + 1) < 2 * (target : ℤ) := by
        rw [htarget_eq]
        have hd_lo : (h : ℤ) + 2 ≤ 2 * (((h + 3) / 2 : ℕ) : ℤ) := by omega
        have hmul := mul_le_mul_of_nonneg_left hd_lo (sq_nonneg (h : ℤ))
        have hgap : (h : ℤ) ^ 2 * ((h : ℤ) + 2) + 2 - (h : ℤ) * ((h : ℤ) ^ 2 + h + 1) =
            (h : ℤ) ^ 2 - (h : ℤ) + 2 := by ring
        have hpos : (0 : ℤ) < (h : ℤ) ^ 2 - (h : ℤ) + 2 := by
          have : (0 : ℤ) ≤ (h : ℤ) * ((h : ℤ) - 1) := mul_nonneg (by omega) (by omega)
          linarith only [this]
        linarith only [hmul, hgap, hpos, show (0 : ℤ) ≤ (((3 * h) / 2 : ℕ) : ℤ) by positivity]
      have hr_mul : 2 * (target : ℤ) ≤ (r : ℤ) * (target : ℤ) :=
        mul_le_mul_of_nonneg_right hr2' (by positivity)
      simp only [one_mul] at heq
      linarith only [hr_mul, h2t, hup, heq]

/-! ## Section 7: Theorem `g5 lower` (`h⁴ + 4 h³ ≤ 8 γ_5(h)`) -/

lemma g5_small {h : ℕ} (hh1 : 1 ≤ h) (hh4 : h ≤ 4) :
    h ^ 4 + 4 * h ^ 3 ≤ 8 * greedyBh h 5 := by
  have hcl := lem_combinatorics h 5 hh1
  interval_cases h
  · have hc : (5 + 1).choose 5 = 6 := by decide
    rw [hc] at hcl; omega
  · have hc : (5 + 2).choose 5 = 21 := by decide
    rw [hc] at hcl; omega
  · have hg1 := greedyBh_one (h := 3) (by norm_num)
    have hg2 := greedyBh_two (h := 3) (by norm_num)
    have hg3 := greedyBh_three (h := 3) (by norm_num)
    have hg4 := greedyBh_four (h := 3) (by norm_num)
    have hc : (5 + 3).choose 5 = 56 := by decide
    rw [hc] at hcl
    have hlo : 24 ≤ greedyBh 3 5 := by
      have h19 : 19 ≤ greedyBh 3 5 := by omega
      have hmem : ∀ x : ℕ, 19 ≤ x → x ≤ 23 → x ∈ forbiddenSet 3 4 := by
        intro x hx1 hx2
        have mk : ∀ d : Fin 4 → ℤ,
            (if 0 ≤ d 0 then d 0 else 0) + (if 0 ≤ d 1 then d 1 else 0) +
              (if 0 ≤ d 2 then d 2 else 0) + (if 0 ≤ d 3 then d 3 else 0) ≤ 3 →
            (if d 0 < 0 then -d 0 else 0) + (if d 1 < 0 then -d 1 else 0) +
              (if d 2 < 0 then -d 2 else 0) + (if d 3 < 0 then -d 3 else 0) ≤ 2 →
            (x : ℤ) = d 0 + 4 * d 1 + 13 * d 2 + 32 * d 3 →
            x ∈ forbiddenSet 3 4 := fun d hp hn he =>
          delta1_mem_forbiddenSet (by norm_num) d
            (by rw [Fin.sum_univ_four]; exact hp)
            (by rw [Fin.sum_univ_four]; exact hn)
            (by rw [Fin.sum_univ_four]
                change (x : ℤ) = (greedyBh 3 1 : ℤ) * d 0 + (greedyBh 3 2 : ℤ) * d 1 +
                  (greedyBh 3 3 : ℤ) * d 2 + (greedyBh 3 4 : ℤ) * d 3
                rw [hg1, hg2, hg3, hg4]; norm_num; linarith only [he])
        interval_cases x
        · exact mk ![0, 0, -1, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
        · exact mk ![1, 0, -1, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
        · exact mk ![2, 0, -1, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
        · exact mk ![-1, 1, -1, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
        · exact mk ![0, 1, -1, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
      by_contra hlt
      have h23 : greedyBh 3 5 ≤ 23 := by omega
      exact (lem_mex 3 4 (by norm_num)).2 (hmem _ h19 h23)
    omega
  · have hg1 := greedyBh_one (h := 4) (by norm_num)
    have hg2 := greedyBh_two (h := 4) (by norm_num)
    have hg3 := greedyBh_three (h := 4) (by norm_num)
    have hg4 := greedyBh_four (h := 4) (by norm_num)
    have hgt : 55 < greedyBh 4 5 := by
      have := greedyBh_strictMono (h := 4) (by norm_num) (show 4 < 5 by omega)
      rw [hg4] at this; omega
    have hnot := (lem_mex 4 4 (by norm_num)).2
    have hcov : ∀ x : ℕ, 56 ≤ x → x ≤ 63 → x ∈ forbiddenSet 4 4 := by
      intro x hx1 hx2
      have mk : ∀ d : Fin 4 → ℤ,
          (if 0 ≤ d 0 then d 0 else 0) + (if 0 ≤ d 1 then d 1 else 0) +
            (if 0 ≤ d 2 then d 2 else 0) + (if 0 ≤ d 3 then d 3 else 0) ≤ 4 →
          (if d 0 < 0 then -d 0 else 0) + (if d 1 < 0 then -d 1 else 0) +
            (if d 2 < 0 then -d 2 else 0) + (if d 3 < 0 then -d 3 else 0) ≤ 3 →
          (x : ℤ) = d 0 + 5 * d 1 + 21 * d 2 + 55 * d 3 →
          x ∈ forbiddenSet 4 4 := fun d hp hn he =>
        delta1_mem_forbiddenSet (by norm_num) d
          (by rw [Fin.sum_univ_four]; exact hp)
          (by rw [Fin.sum_univ_four]; exact hn)
          (by rw [Fin.sum_univ_four]
              change (x : ℤ) = (greedyBh 4 1 : ℤ) * d 0 + (greedyBh 4 2 : ℤ) * d 1 +
                (greedyBh 4 3 : ℤ) * d 2 + (greedyBh 4 4 : ℤ) * d 3
              rw [hg1, hg2, hg3, hg4]; norm_num; linarith only [he])
      interval_cases x
      · exact mk ![1, 0, 0, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
      · exact mk ![2, 0, 0, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
      · exact mk ![3, 0, 0, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
      · exact mk ![-1, 1, 0, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
      · exact mk ![0, 1, 0, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
      · exact mk ![1, 1, 0, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
      · exact mk ![2, 1, 0, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
      · exact mk ![-2, 2, 0, 1] (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]) (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three])
    by_contra hlt
    have h56 : 56 ≤ greedyBh 4 5 := by omega
    have h63 : greedyBh 4 5 ≤ 63 := by omega
    exact hnot (hcov _ h56 h63)

private lemma g5_case_iv_ineq (h d4 : ℤ) (hh : 5 ≤ h) (_hd4_1 : 1 ≤ d4)
    (hd4_u : d4 < (h + 3) / 4) :
    d4 * (2 * h ^ 2 + 2 * h + 1) - 2 * (h + 1) * (h / 2) +
      (1 - 2 * ((h + 1) / 2)) * (h ^ 2 + h + 1) +
      ((h + 3) / 2) * h ^ 2 + (3 * h + 2) / 2 ≤ 1 := by
  have hcoef : 0 ≤ 2 * h ^ 2 + 2 * h + 1 := by nlinarith only [hh]
  have hd4_le : d4 ≤ (h - 1) / 4 := by omega
  have h1 : d4 * (2 * h ^ 2 + 2 * h + 1) ≤ ((h - 1) / 4) * (2 * h ^ 2 + 2 * h + 1) :=
    mul_le_mul_of_nonneg_right hd4_le hcoef
  set r := h % 4
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  set q := h / 4
  have hhq : h = 4 * q + r := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3
  · set t := q - 2
    have ht : 0 ≤ t := by omega
    have eh : h = 4 * (t + 2) := by omega
    have e1 : (h - 1) / 4 = (t + 2) - 1 := by omega
    have e2 : h / 2 = 2 * (t + 2) := by omega
    have e3 : (h + 1) / 2 = 2 * (t + 2) := by omega
    have e4 : (h + 3) / 2 = 2 * (t + 2) + 1 := by omega
    have e5 : (3 * h + 2) / 2 = 6 * (t + 2) + 1 := by omega
    rw [e1, eh] at h1
    rw [e2, e3, e4, e5, eh]
    have hdiff : 1 - (((t + 2) - 1) * (2 * (4 * (t + 2)) ^ 2 + 2 * (4 * (t + 2)) + 1) -
        2 * (4 * (t + 2) + 1) * (2 * (t + 2)) +
        (1 - 2 * (2 * (t + 2))) * ((4 * (t + 2)) ^ 2 + 4 * (t + 2) + 1) +
        (2 * (t + 2) + 1) * (4 * (t + 2)) ^ 2 + (6 * (t + 2) + 1)) =
        106 + 101 * t + 24 * t ^ 2 := by ring
    linarith only [h1, hdiff, show 0 ≤ 106 + 101 * t + 24 * t ^ 2 by positivity]
  · set t := q - 1
    have ht : 0 ≤ t := by omega
    have eh : h = 4 * (t + 1) + 1 := by omega
    have e1 : (h - 1) / 4 = t + 1 := by omega
    have e2 : h / 2 = 2 * (t + 1) := by omega
    have e3 : (h + 1) / 2 = 2 * (t + 1) + 1 := by omega
    have e4 : (h + 3) / 2 = 2 * (t + 1) + 2 := by omega
    have e5 : (3 * h + 2) / 2 = 6 * (t + 1) + 2 := by omega
    rw [e1, eh] at h1
    rw [e2, e3, e4, e5, eh]
    have hdiff : 1 - ((t + 1) * (2 * (4 * (t + 1) + 1) ^ 2 + 2 * (4 * (t + 1) + 1) + 1) -
        2 * (4 * (t + 1) + 1 + 1) * (2 * (t + 1)) +
        (1 - 2 * (2 * (t + 1) + 1)) * ((4 * (t + 1) + 1) ^ 2 + (4 * (t + 1) + 1) + 1) +
        (2 * (t + 1) + 2) * (4 * (t + 1) + 1) ^ 2 + (6 * (t + 1) + 2)) =
        11 + 19 * t + 8 * t ^ 2 := by ring
    linarith only [h1, hdiff, show 0 ≤ 11 + 19 * t + 8 * t ^ 2 by positivity]
  · set t := q - 1
    have ht : 0 ≤ t := by omega
    have eh : h = 4 * (t + 1) + 2 := by omega
    have e1 : (h - 1) / 4 = t + 1 := by omega
    have e2 : h / 2 = 2 * (t + 1) + 1 := by omega
    have e3 : (h + 1) / 2 = 2 * (t + 1) + 1 := by omega
    have e4 : (h + 3) / 2 = 2 * (t + 1) + 2 := by omega
    have e5 : (3 * h + 2) / 2 = 6 * (t + 1) + 4 := by omega
    rw [e1, eh] at h1
    rw [e2, e3, e4, e5, eh]
    have hdiff : 1 - ((t + 1) * (2 * (4 * (t + 1) + 2) ^ 2 + 2 * (4 * (t + 1) + 2) + 1) -
        2 * (4 * (t + 1) + 2 + 1) * (2 * (t + 1) + 1) +
        (1 - 2 * (2 * (t + 1) + 1)) * ((4 * (t + 1) + 2) ^ 2 + (4 * (t + 1) + 2) + 1) +
        (2 * (t + 1) + 2) * (4 * (t + 1) + 2) ^ 2 + (6 * (t + 1) + 4)) =
        19 + 25 * t + 8 * t ^ 2 := by ring
    linarith only [h1, hdiff, show 0 ≤ 19 + 25 * t + 8 * t ^ 2 by positivity]
  · set t := q - 1
    have ht : 0 ≤ t := by omega
    have eh : h = 4 * (t + 1) + 3 := by omega
    have e1 : (h - 1) / 4 = t + 1 := by omega
    have e2 : h / 2 = 2 * (t + 1) + 1 := by omega
    have e3 : (h + 1) / 2 = 2 * (t + 1) + 2 := by omega
    have e4 : (h + 3) / 2 = 2 * (t + 1) + 3 := by omega
    have e5 : (3 * h + 2) / 2 = 6 * (t + 1) + 5 := by omega
    rw [e1, eh] at h1
    rw [e2, e3, e4, e5, eh]
    have hdiff : 1 - ((t + 1) * (2 * (4 * (t + 1) + 3) ^ 2 + 2 * (4 * (t + 1) + 3) + 1) -
        2 * (4 * (t + 1) + 3 + 1) * (2 * (t + 1) + 1) +
        (1 - 2 * (2 * (t + 1) + 2)) * ((4 * (t + 1) + 3) ^ 2 + (4 * (t + 1) + 3) + 1) +
        (2 * (t + 1) + 3) * (4 * (t + 1) + 3) ^ 2 + (6 * (t + 1) + 5)) =
        79 + 87 * t + 24 * t ^ 2 := by ring
    linarith only [h1, hdiff, show 0 ≤ 79 + 87 * t + 24 * t ^ 2 by positivity]

lemma thm_g5_lower (h : ℕ) (hh : 1 ≤ h) : h ^ 4 + 4 * h ^ 3 ≤ 8 * greedyBh h 5 := by
  by_cases hh4 : h ≤ 4
  · exact g5_small hh hh4
  have hh5 : 5 ≤ h := by omega
  have hg1 := greedyBh_one hh
  have hg2 := greedyBh_two hh
  have hg3 := greedyBh_three hh
  have hg4 := greedyBh_four hh
  set g2 : ℤ := (h : ℤ) + 1
  set g3 : ℤ := (h : ℤ) ^ 2 + h + 1
  set g4 : ℤ := (((h + 3) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 + (((3 * h + 2) / 2 : ℕ) : ℤ)
  have hg4_eq : (greedyBh h 4 : ℤ) = g4 := by rw [hg4]; push_cast; rfl
  let pp (d : ℤ) : ℤ := if 0 ≤ d then d else 0
  let np (d : ℤ) : ℤ := if d < 0 then -d else 0
  let S : Set ℤ := {w | ∃ d1 d2 d3 d4 : ℤ,
    pp d1 + pp d2 + pp d3 + pp d4 ≤ h ∧
    np d1 + np d2 + np d3 + np d4 ≤ (h - 1 : ℕ) ∧
    d1 + g2 * d2 + g3 * d3 + g4 * d4 = w}
  -- Odometer bounds from Section 4 of arXiv:2312.10910
  let u4 : ℤ := ((h + 3) / 4 : ℕ)
  let l3 (d4 : ℤ) : ℤ := d4 - ((h + 1) / 2 : ℕ)
  let u3 (d4 : ℤ) : ℤ := ((h + 1) / 2 : ℕ) - d4
  let l2 (d4 d3 : ℤ) : ℤ := d4 + |d3| - h
  let u2 (d4 d3 : ℤ) : ℤ := h - d4 - |d3|
  let l1 (d4 d3 d2 : ℤ) : ℤ := 1 - h + np d2 + np d3 + np d4
  let u1 (d4 d3 d2 : ℤ) : ℤ := h - pp d2 - pp d3 - pp d4
  let f1 (d4 d3 d2 : ℤ) : ℤ := l1 d4 d3 d2 + g2 * d2 + g3 * d3 + g4 * d4
  let g1f (d4 d3 d2 : ℤ) : ℤ := u1 d4 d3 d2 + g2 * d2 + g3 * d3 + g4 * d4
  have hl1_eq : ∀ d4 d3 d2 : ℤ, 1 ≤ d4 →
      l1 d4 d3 d2 = 1 - h - (if d2 < 0 then d2 else 0) - (if d3 < 0 then d3 else 0) := by
    intro d4 d3 d2 hd4
    dsimp [l1, np]
    rw [if_neg (by omega : ¬ d4 < 0)]
    split_ifs <;> ring
  have hu1_eq : ∀ d4 d3 d2 : ℤ, 1 ≤ d4 →
      u1 d4 d3 d2 = h - d4 - (if 0 ≤ d2 then d2 else 0) - (if 0 ≤ d3 then d3 else 0) := by
    intro d4 d3 d2 hd4
    dsimp [u1, pp]
    rw [if_pos (by omega : 0 ≤ d4)]
    split_ifs <;> ring
  have hcov_d2 : ∀ d4 d3 d2 : ℤ, 1 ≤ d4 → d4 ≤ u4 → l3 d4 ≤ d3 → d3 ≤ u3 d4 →
      l2 d4 d3 ≤ d2 → d2 ≤ u2 d4 d3 →
      ∀ w, f1 d4 d3 d2 ≤ w → w ≤ g1f d4 d3 d2 → w ∈ S := by
    intro d4 d3 d2 hd4_1 hd4_u hd3_l hd3_u hd2_l hd2_u w hw1 hw2
    set d1 := w - g2 * d2 - g3 * d3 - g4 * d4
    have h1 : l1 d4 d3 d2 ≤ d1 := by dsimp [d1, f1] at hw1 ⊢; linarith
    have h2 : d1 ≤ u1 d4 d3 d2 := by dsimp [d1, g1f] at hw2 ⊢; linarith
    refine ⟨d1, d2, d3, d4, ?_, ?_, by dsimp [d1]; ring⟩
    · have h234 : pp d2 + pp d3 + pp d4 ≤ h := by
        have hd2_abs : |d2| ≤ h - d4 - |d3| := by
          dsimp [l2, u2] at hd2_l hd2_u; exact abs_le.mpr ⟨by omega, by omega⟩
        have hpp2 : pp d2 ≤ |d2| := by dsimp [pp]; split_ifs <;> [exact le_abs_self d2; exact abs_nonneg d2]
        have hpp3 : pp d3 ≤ |d3| := by dsimp [pp]; split_ifs <;> [exact le_abs_self d3; exact abs_nonneg d3]
        have hpp4 : pp d4 = d4 := by dsimp [pp]; exact if_pos (by omega)
        omega
      have h2' : d1 ≤ h - (pp d2 + pp d3 + pp d4) := by dsimp [u1] at h2; omega
      by_cases hd1 : 0 ≤ d1
      · have hpp1 : pp d1 = d1 := if_pos hd1
        omega
      · have hpp1 : pp d1 = 0 := if_neg hd1
        omega
    · have h234 : np d2 + np d3 + np d4 ≤ h - 1 := by
        have hd2_abs : |d2| ≤ h - d4 - |d3| := by
          dsimp [l2, u2] at hd2_l hd2_u; exact abs_le.mpr ⟨by omega, by omega⟩
        have hnp2 : np d2 ≤ |d2| := by dsimp [np]; split_ifs <;> [exact neg_le_abs d2; exact abs_nonneg d2]
        have hnp3 : np d3 ≤ |d3| := by dsimp [np]; split_ifs <;> [exact neg_le_abs d3; exact abs_nonneg d3]
        have hnp4 : np d4 = 0 := by dsimp [np]; exact if_neg (by omega)
        omega
      have h1' : 1 - h + (np d2 + np d3 + np d4) ≤ d1 := by dsimp [l1] at h1; omega
      by_cases hd1 : d1 < 0
      · have hnp1 : np d1 = -d1 := if_pos hd1
        omega
      · have hnp1 : np d1 = 0 := if_neg hd1
        omega
  -- Case (ii)
  have hgap_ii : ∀ d4 d3 d2 : ℤ, 1 ≤ d4 → d4 ≤ u4 → l3 d4 ≤ d3 → d3 ≤ u3 d4 →
      l2 d4 d3 ≤ d2 → d2 < u2 d4 d3 → f1 d4 d3 (d2 + 1) ≤ g1f d4 d3 d2 + 1 := by
    intro d4 d3 d2 hd4_1 _ _ _ hd2_l hd2_u
    dsimp [f1, g1f]
    rw [hl1_eq d4 d3 (d2 + 1) hd4_1, hu1_eq d4 d3 d2 hd4_1]
    dsimp [l2, u2] at hd2_l hd2_u
    have : (1 - h - (if d2 + 1 < 0 then d2 + 1 else 0) - (if d3 < 0 then d3 else 0)) -
        (h - d4 - (if 0 ≤ d2 then d2 else 0) - (if 0 ≤ d3 then d3 else 0)) + g2 ≤ 1 := by
      dsimp [g2]
      rcases lt_or_ge d3 0 with h3s | h3s <;> rcases lt_or_ge d2 0 with h2s | h2s
      · have h3a : |d3| = -d3 := abs_of_neg h3s
        rw [if_pos h3s, if_neg (by omega : ¬ 0 ≤ d3), if_neg (by omega : ¬ 0 ≤ d2)]
        split_ifs <;> omega
      · have h3a : |d3| = -d3 := abs_of_neg h3s
        rw [if_pos h3s, if_neg (by omega : ¬ 0 ≤ d3), if_pos h2s, if_neg (by omega : ¬ d2 + 1 < 0)]
        omega
      · have h3a : |d3| = d3 := abs_of_nonneg h3s
        rw [if_neg (by omega : ¬ d3 < 0), if_pos h3s, if_neg (by omega : ¬ 0 ≤ d2)]
        split_ifs <;> omega
      · have h3a : |d3| = d3 := abs_of_nonneg h3s
        rw [if_neg (by omega : ¬ d3 < 0), if_pos h3s, if_pos h2s, if_neg (by omega : ¬ d2 + 1 < 0)]
        omega
    linarith
  -- Case (iii)
  have hgap_iii : ∀ d4 d3 : ℤ, 1 ≤ d4 → d4 ≤ u4 → l3 d4 ≤ d3 → d3 < u3 d4 →
      f1 d4 (d3 + 1) (l2 d4 (d3 + 1)) ≤ g1f d4 d3 (u2 d4 d3) + 1 := by
    intro d4 d3 hd4_1 hd4_u hd3_l hd3_u
    dsimp [f1, g1f]
    rw [hl1_eq d4 (d3 + 1) (l2 d4 (d3 + 1)) hd4_1, hu1_eq d4 d3 (u2 d4 d3) hd4_1]
    dsimp [l3, u3, u4] at hd3_l hd3_u hd4_u
    have hdiff : (1 - h - (if l2 d4 (d3 + 1) < 0 then l2 d4 (d3 + 1) else 0) -
          (if d3 + 1 < 0 then d3 + 1 else 0)) -
        (h - d4 - (if 0 ≤ u2 d4 d3 then u2 d4 d3 else 0) - (if 0 ≤ d3 then d3 else 0)) +
        g2 * (l2 d4 (d3 + 1) - u2 d4 d3) + g3 ≤ 1 := by
      rcases lt_or_ge d3 0 with h3s | h3s
      · have ha1 : |d3| = -d3 := abs_of_neg h3s
        have ha2 : |d3 + 1| = -(d3 + 1) := abs_of_nonpos (by omega)
        have hu2_val : u2 d4 d3 = h - d4 + d3 := by dsimp [u2]; rw [ha1]; ring
        have hl2_val : l2 d4 (d3 + 1) = d4 - d3 - 1 - h := by dsimp [l2]; rw [ha2]; ring
        have hu2_pos : 0 ≤ u2 d4 d3 := by omega
        have hl2_neg : l2 d4 (d3 + 1) < 0 := by omega
        rw [if_pos hl2_neg, if_pos hu2_pos, if_neg (by omega : ¬ 0 ≤ d3), hu2_val, hl2_val]
        have hbd : 2 * d4 - 2 * d3 ≤ h + 1 := by omega
        have hh1 : (0 : ℤ) ≤ (h : ℤ) + 1 := by omega
        by_cases h3m1 : d3 + 1 < 0
        · rw [if_pos h3m1]
          dsimp [g2, g3]
          have hsq : (2 * d4 - 2 * d3 - 2 * (h : ℤ) - 1) * ((h : ℤ) + 1) ≤ (-(h : ℤ)) * ((h : ℤ) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith only [hbd]) hh1
          linarith only [hsq, hd4_1, h3s, h3m1]
        · have hd3_eq : d3 = -1 := by omega
          rw [if_neg h3m1, hd3_eq]
          dsimp [g2, g3]
          have hbd' : 2 * d4 ≤ (h : ℤ) - 1 := by linarith only [hbd, hd3_eq]
          have hsq : (2 * d4 - 2 * (h : ℤ) + 1) * ((h : ℤ) + 1) ≤ (-(h : ℤ)) * ((h : ℤ) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith only [hbd']) hh1
          linarith only [hsq, hd4_1]
      · have ha1 : |d3| = d3 := abs_of_nonneg h3s
        have ha2 : |d3 + 1| = d3 + 1 := abs_of_nonneg (by omega)
        have hu2_val : u2 d4 d3 = h - d4 - d3 := by dsimp [u2]; rw [ha1]
        have hl2_val : l2 d4 (d3 + 1) = d4 + d3 + 1 - h := by dsimp [l2]; rw [ha2]; ring
        have hu2_pos : 0 ≤ u2 d4 d3 := by omega
        have hl2_neg : l2 d4 (d3 + 1) < 0 := by omega
        have hbd : 2 * d4 + 2 * d3 ≤ h - 1 := by omega
        have hh1 : (0 : ℤ) ≤ (h : ℤ) + 1 := by omega
        rw [if_pos hl2_neg, if_neg (by omega : ¬ d3 + 1 < 0), if_pos hu2_pos, if_pos h3s,
          hu2_val, hl2_val]
        dsimp [g2, g3]
        nlinarith only [hbd, hh1, hd4_1, h3s]
    linarith
  -- Case (iv)
  have hgap_iv : ∀ d4 : ℤ, 1 ≤ d4 → d4 < u4 →
      f1 (d4 + 1) (l3 (d4 + 1)) (l2 (d4 + 1) (l3 (d4 + 1))) ≤
        g1f d4 (u3 d4) (u2 d4 (u3 d4)) + 1 := by
    intro d4 hd4_1 hd4_u
    dsimp [f1, g1f]
    rw [hl1_eq (d4 + 1) (l3 (d4 + 1)) (l2 (d4 + 1) (l3 (d4 + 1))) (by omega),
      hu1_eq d4 (u3 d4) (u2 d4 (u3 d4)) hd4_1]
    have hl3_val : l3 (d4 + 1) = d4 + 1 - ((h + 1) / 2 : ℕ) := by dsimp [l3]
    have hu3_val : u3 d4 = ((h + 1) / 2 : ℕ) - d4 := by dsimp [u3]
    have hl3_neg : l3 (d4 + 1) < 0 := by dsimp [l3, u4] at *; omega
    have hu3_pos : 0 ≤ u3 d4 := by dsimp [u3, u4] at *; omega
    have ha_l3 : |l3 (d4 + 1)| = ((h + 1) / 2 : ℕ) - d4 - 1 := by
      rw [abs_of_neg hl3_neg, hl3_val]; ring
    have ha_u3 : |u3 d4| = ((h + 1) / 2 : ℕ) - d4 := abs_of_nonneg hu3_pos
    have hl2_val : l2 (d4 + 1) (l3 (d4 + 1)) = -((h / 2 : ℕ) : ℤ) := by
      dsimp [l2]; rw [ha_l3]; omega
    have hu2_val : u2 d4 (u3 d4) = ((h / 2 : ℕ) : ℤ) := by
      dsimp [u2]; rw [ha_u3]; omega
    have hl2_neg : l2 (d4 + 1) (l3 (d4 + 1)) < 0 := by rw [hl2_val]; omega
    have hu2_pos : 0 ≤ u2 d4 (u3 d4) := by rw [hu2_val]; omega
    rw [if_pos hl2_neg, if_pos hl3_neg, if_pos hu2_pos, if_pos hu3_pos,
      hl2_val, hu2_val, hl3_val, hu3_val]
    have hmain := g5_case_iv_ineq h d4 (by omega) hd4_1 hd4_u
    have h1 : (((h + 1) / 2 : ℕ) : ℤ) = ((h : ℤ) + 1) / 2 := by omega
    have h2 : ((h / 2 : ℕ) : ℤ) = (h : ℤ) / 2 := by omega
    have h3 : (((h + 3) / 2 : ℕ) : ℤ) = ((h : ℤ) + 3) / 2 := by omega
    have h4 : (((3 * h + 2) / 2 : ℕ) : ℤ) = (3 * (h : ℤ) + 2) / 2 := by omega
    rw [h1, h2] at *
    have hpar : (h : ℤ) / 2 + ((h : ℤ) + 1) / 2 = (h : ℤ) := by omega
    have hgoal_eq : (1 - (h : ℤ) - (-((h : ℤ) / 2)) - (d4 + 1 - ((h : ℤ) + 1) / 2) +
        g2 * (-((h : ℤ) / 2)) + g3 * (d4 + 1 - ((h : ℤ) + 1) / 2) + g4 * (d4 + 1)) -
        ((h : ℤ) - d4 - ((h : ℤ) / 2) - (((h : ℤ) + 1) / 2 - d4) +
        g2 * ((h : ℤ) / 2) + g3 * (((h : ℤ) + 1) / 2 - d4) + g4 * d4) =
        d4 * (2 * (h : ℤ) ^ 2 + 2 * (h : ℤ) + 1) - 2 * ((h : ℤ) + 1) * ((h : ℤ) / 2) +
        (1 - 2 * (((h : ℤ) + 1) / 2)) * ((h : ℤ) ^ 2 + (h : ℤ) + 1) +
        (((h : ℤ) + 3) / 2) * (h : ℤ) ^ 2 + (3 * (h : ℤ) + 2) / 2 := by
      dsimp only [g2, g3, g4]; rw [h3, h4]; linear_combination 2 * hpar
    linarith only [hmain, hgoal_eq]
  -- Fold d2, then d3, then d4
  have hcov_d3 : ∀ d4 d3 : ℤ, 1 ≤ d4 → d4 ≤ u4 → l3 d4 ≤ d3 → d3 ≤ u3 d4 →
      ∀ w, f1 d4 d3 (l2 d4 d3) ≤ w → w ≤ g1f d4 d3 (u2 d4 d3) → w ∈ S := by
    intro d4 d3 h1 h2 h3 h4 w hw1 hw2
    have hle : l2 d4 d3 ≤ u2 d4 d3 := by
      dsimp [l2, u2, l3, u3, u4] at *; have := abs_le.mpr (show -(((h + 1) / 2 : ℕ) - d4) ≤ d3 ∧
        d3 ≤ ((h + 1) / 2 : ℕ) - d4 by omega); omega
    exact cover_Icc_of_step (f1 d4 d3) (g1f d4 d3) (l2 d4 d3) (u2 d4 d3) hle
      (fun d2 hd2l hd2u => hcov_d2 d4 d3 d2 h1 h2 h3 h4 hd2l hd2u)
      (fun d2 hd2l hd2u => hgap_ii d4 d3 d2 h1 h2 h3 h4 hd2l hd2u) hw1 hw2
  have hcov_d4 : ∀ d4 : ℤ, 1 ≤ d4 → d4 ≤ u4 →
      ∀ w, f1 d4 (l3 d4) (l2 d4 (l3 d4)) ≤ w → w ≤ g1f d4 (u3 d4) (u2 d4 (u3 d4)) → w ∈ S := by
    intro d4 h1 h2 w hw1 hw2
    have hle : l3 d4 ≤ u3 d4 := by dsimp [l3, u3, u4] at *; omega
    exact cover_Icc_of_step (fun d3 => f1 d4 d3 (l2 d4 d3)) (fun d3 => g1f d4 d3 (u2 d4 d3))
      (l3 d4) (u3 d4) hle (hcov_d3 d4 · h1 h2) (hgap_iii d4 · h1 h2) hw1 hw2
  -- Show f1 1 (l3 1) (l2 1 (l3 1)) <= g4
  have hstart : f1 1 (l3 1) (l2 1 (l3 1)) ≤ g4 := by
    dsimp [f1]
    rw [hl1_eq 1 (l3 1) (l2 1 (l3 1)) le_rfl]
    have hl3_neg : l3 1 < 0 := by dsimp [l3]; omega
    have ha_l3 : |l3 1| = ((h + 1) / 2 : ℕ) - 1 := by rw [abs_of_neg hl3_neg]; dsimp [l3]; ring
    have hl2_val : l2 1 (l3 1) = (((h + 1) / 2 : ℕ) : ℤ) - h := by
      dsimp [l2]; rw [ha_l3]
      have hp1 : (((h + 1) / 2 : ℕ) : ℤ) = ((h : ℤ) + 1) / 2 := by omega
      rw [hp1]; ring
    have hl2_neg : l2 1 (l3 1) < 0 := by rw [hl2_val]; omega
    rw [if_pos hl2_neg, if_pos hl3_neg]
    have hl3_val : l3 1 = 1 - (((h + 1) / 2 : ℕ) : ℤ) := rfl
    rw [hl2_val, hl3_val]
    have h0 : 1 - (h : ℤ) - ((((h + 1) / 2 : ℕ) : ℤ) - h) - (1 - (((h + 1) / 2 : ℕ) : ℤ)) = 0 := by ring
    have hcoeff : g2 * ((((h + 1) / 2 : ℕ) : ℤ) - h) + g3 * (1 - (((h + 1) / 2 : ℕ) : ℤ)) ≤ 0 := by
      have h2le : (((h + 1) / 2 : ℕ) : ℤ) ≤ (h : ℤ) := by omega
      have hg2_nn : 0 ≤ g2 := by dsimp [g2]; omega
      have hneg1 : g2 * ((((h + 1) / 2 : ℕ) : ℤ) - h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg2_nn (by omega)
      have hneg2 : g3 * (1 - (((h + 1) / 2 : ℕ) : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by dsimp [g3]; positivity) (by omega)
      linarith only [hneg1, hneg2]
    have hg4_nn : 0 ≤ g4 := by dsimp [g4]; positivity
    linarith only [h0, hcoeff, hg4_nn]
  -- Show the target bound lies below g1f u4 (u3 u4) (u2 u4 (u3 u4))
  set B : ℕ := (h ^ 4 + 4 * h ^ 3 + 7) / 8
  have hB_ge : h ^ 4 + 4 * h ^ 3 ≤ 8 * B := by dsimp [B]; omega
  have hend : (B : ℤ) ≤ g1f u4 (u3 u4) (u2 u4 (u3 u4)) := by
    dsimp [g1f]
    rw [hu1_eq u4 (u3 u4) (u2 u4 (u3 u4)) (by dsimp [u4]; omega)]
    have hu3_val : u3 u4 = ((h + 1) / 2 : ℕ) - u4 := rfl
    have hu3_pos : 0 ≤ u3 u4 := by dsimp [u3, u4]; omega
    have ha_u3 : |u3 u4| = ((h + 1) / 2 : ℕ) - u4 := abs_of_nonneg hu3_pos
    have hu2_val : u2 u4 (u3 u4) = ((h / 2 : ℕ) : ℤ) := by dsimp [u2]; rw [ha_u3]; omega
    have hu2_pos : 0 ≤ u2 u4 (u3 u4) := by rw [hu2_val]; omega
    rw [if_pos hu2_pos, if_pos hu3_pos, hu2_val, hu3_val]
    have h8 : (h : ℤ) ^ 4 + 4 * (h : ℤ) ^ 3 + 7 ≤
        8 * (g2 * (h / 2 : ℕ) + g3 * (((h + 1) / 2 : ℕ) - u4) + g4 * u4) := by
      have hr : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3 := by omega
      have hg_def : 8 * (g2 * ((h / 2 : ℕ) : ℤ) + g3 * ((((h + 1) / 2 : ℕ) : ℤ) - u4) + g4 * u4) =
          8 * (((h : ℤ) + 1) * ((h / 2 : ℕ) : ℤ) +
            ((h : ℤ) ^ 2 + (h : ℤ) + 1) * ((((h + 1) / 2 : ℕ) : ℤ) - (((h + 3) / 4 : ℕ) : ℤ)) +
            ((((h + 3) / 2 : ℕ) : ℤ) * (h : ℤ) ^ 2 + (((3 * h + 2) / 2 : ℕ) : ℤ)) * (((h + 3) / 4 : ℕ) : ℤ)) := rfl
      rw [hg_def]
      rcases hr with hr0 | hr1 | hr2 | hr3
      · set t : ℤ := ((h / 4 : ℕ) : ℤ) - 2
        have ht : 0 ≤ t := by omega
        have eh : (h : ℤ) = 4 * (t + 2) := by omega
        have e1 : (((h + 3) / 4 : ℕ) : ℤ) = t + 2 := by omega
        have e2 : (((h + 1) / 2 : ℕ) : ℤ) = 2 * (t + 2) := by omega
        have e3 : ((h / 2 : ℕ) : ℤ) = 2 * (t + 2) := by omega
        have e4 : (((h + 3) / 2 : ℕ) : ℤ) = 2 * (t + 2) + 1 := by omega
        have e5 : (((3 * h + 2) / 2 : ℕ) : ℤ) = 6 * (t + 2) + 1 := by omega
        rw [e1, e2, e3, e4, e5, eh]
        have hdiff : 8 * ((4 * (t + 2) + 1) * (2 * (t + 2)) +
            ((4 * (t + 2)) ^ 2 + 4 * (t + 2) + 1) * (2 * (t + 2) - (t + 2)) +
            ((2 * (t + 2) + 1) * (4 * (t + 2)) ^ 2 + (6 * (t + 2) + 1)) * (t + 2)) -
            ((4 * (t + 2)) ^ 4 + 4 * (4 * (t + 2)) ^ 3 + 7) =
            633 + 608 * t + 144 * t ^ 2 := by ring
        linarith only [hdiff, show 0 ≤ 633 + 608 * t + 144 * t ^ 2 by positivity]
      · set t : ℤ := ((h / 4 : ℕ) : ℤ) - 1
        have ht : 0 ≤ t := by omega
        have eh : (h : ℤ) = 4 * (t + 1) + 1 := by omega
        have e1 : (((h + 3) / 4 : ℕ) : ℤ) = (t + 1) + 1 := by omega
        have e2 : (((h + 1) / 2 : ℕ) : ℤ) = 2 * (t + 1) + 1 := by omega
        have e3 : ((h / 2 : ℕ) : ℤ) = 2 * (t + 1) := by omega
        have e4 : (((h + 3) / 2 : ℕ) : ℤ) = 2 * (t + 1) + 2 := by omega
        have e5 : (((3 * h + 2) / 2 : ℕ) : ℤ) = 6 * (t + 1) + 2 := by omega
        rw [e1, e2, e3, e4, e5, eh]
        have hdiff : 8 * ((4 * (t + 1) + 1 + 1) * (2 * (t + 1)) +
            ((4 * (t + 1) + 1) ^ 2 + (4 * (t + 1) + 1) + 1) * ((2 * (t + 1) + 1) - ((t + 1) + 1)) +
            ((2 * (t + 1) + 2) * (4 * (t + 1) + 1) ^ 2 + (6 * (t + 1) + 2)) * ((t + 1) + 1)) -
            ((4 * (t + 1) + 1) ^ 4 + 4 * (4 * (t + 1) + 1) ^ 3 + 7) =
            940 + 1880 * t + 1216 * t ^ 2 + 256 * t ^ 3 := by ring
        linarith only [hdiff, show 0 ≤ 940 + 1880 * t + 1216 * t ^ 2 + 256 * t ^ 3 by positivity]
      · set t : ℤ := ((h / 4 : ℕ) : ℤ) - 1
        have ht : 0 ≤ t := by omega
        have eh : (h : ℤ) = 4 * (t + 1) + 2 := by omega
        have e1 : (((h + 3) / 4 : ℕ) : ℤ) = (t + 1) + 1 := by omega
        have e2 : (((h + 1) / 2 : ℕ) : ℤ) = 2 * (t + 1) + 1 := by omega
        have e3 : ((h / 2 : ℕ) : ℤ) = 2 * (t + 1) + 1 := by omega
        have e4 : (((h + 3) / 2 : ℕ) : ℤ) = 2 * (t + 1) + 2 := by omega
        have e5 : (((3 * h + 2) / 2 : ℕ) : ℤ) = 6 * (t + 1) + 4 := by omega
        rw [e1, e2, e3, e4, e5, eh]
        have hdiff : 8 * ((4 * (t + 1) + 2 + 1) * (2 * (t + 1) + 1) +
            ((4 * (t + 1) + 2) ^ 2 + (4 * (t + 1) + 2) + 1) * ((2 * (t + 1) + 1) - ((t + 1) + 1)) +
            ((2 * (t + 1) + 2) * (4 * (t + 1) + 2) ^ 2 + (6 * (t + 1) + 4)) * ((t + 1) + 1)) -
            ((4 * (t + 1) + 2) ^ 4 + 4 * (4 * (t + 1) + 2) ^ 3 + 7) =
            809 + 1336 * t + 720 * t ^ 2 + 128 * t ^ 3 := by ring
        linarith only [hdiff, show 0 ≤ 809 + 1336 * t + 720 * t ^ 2 + 128 * t ^ 3 by positivity]
      · set t : ℤ := ((h / 4 : ℕ) : ℤ) - 1
        have ht : 0 ≤ t := by omega
        have eh : (h : ℤ) = 4 * (t + 1) + 3 := by omega
        have e1 : (((h + 3) / 4 : ℕ) : ℤ) = (t + 1) + 1 := by omega
        have e2 : (((h + 1) / 2 : ℕ) : ℤ) = 2 * (t + 1) + 2 := by omega
        have e3 : ((h / 2 : ℕ) : ℤ) = 2 * (t + 1) + 1 := by omega
        have e4 : (((h + 3) / 2 : ℕ) : ℤ) = 2 * (t + 1) + 3 := by omega
        have e5 : (((3 * h + 2) / 2 : ℕ) : ℤ) = 6 * (t + 1) + 5 := by omega
        rw [e1, e2, e3, e4, e5, eh]
        have hdiff : 8 * ((4 * (t + 1) + 3 + 1) * (2 * (t + 1) + 1) +
            ((4 * (t + 1) + 3) ^ 2 + (4 * (t + 1) + 3) + 1) * ((2 * (t + 1) + 2) - ((t + 1) + 1)) +
            ((2 * (t + 1) + 3) * (4 * (t + 1) + 3) ^ 2 + (6 * (t + 1) + 5)) * ((t + 1) + 1)) -
            ((4 * (t + 1) + 3) ^ 4 + 4 * (4 * (t + 1) + 3) ^ 3 + 7) =
            1420 + 1992 * t + 896 * t ^ 2 + 128 * t ^ 3 := by ring
        linarith only [hdiff, show 0 ≤ 1420 + 1992 * t + 896 * t ^ 2 + 128 * t ^ 3 by positivity]
    have hslack : 0 ≤ (h : ℤ) - u4 - ((h / 2 : ℕ) : ℤ) - (((h + 1) / 2 : ℕ) - u4) := by omega
    have hB_le : 8 * (B : ℤ) ≤ (h : ℤ) ^ 4 + 4 * (h : ℤ) ^ 3 + 7 := by dsimp [B]; omega
    linarith
  have hg5_ge_B : B ≤ greedyBh h 5 := by
    by_contra hlt
    push Not at hlt
    have hg5_gt : greedyBh h 4 < greedyBh h 5 := greedyBh_strictMono hh (show 4 < 5 by omega)
    have hS_mem : (greedyBh h 5 : ℤ) ∈ S :=
      cover_Icc_of_step
        (fun d4 => f1 d4 (l3 d4) (l2 d4 (l3 d4)))
        (fun d4 => g1f d4 (u3 d4) (u2 d4 (u3 d4)))
        1 u4 (by dsimp [u4]; omega) hcov_d4 hgap_iv
        (le_trans hstart (by rw [← hg4_eq]; exact_mod_cast le_of_lt hg5_gt))
        (le_trans (by exact_mod_cast le_of_lt hlt) hend)
    obtain ⟨d1, d2, d3, d4, hpos, hneg, heq⟩ := hS_mem
    have hforb : greedyBh h 5 ∈ forbiddenSet h 4 :=
      delta1_mem_forbiddenSet hh ![d1, d2, d3, d4]
        (by rw [Fin.sum_univ_four]
            change pp d1 + pp d2 + pp d3 + pp d4 ≤ (h : ℤ)
            exact hpos)
        (by rw [Fin.sum_univ_four]
            change np d1 + np d2 + np d3 + np d4 ≤ ((h - 1 : ℕ) : ℤ)
            exact hneg)
        (by
          rw [Fin.sum_univ_four]
          change (greedyBh h 5 : ℤ) = (greedyBh h 1 : ℤ) * d1 + (greedyBh h 2 : ℤ) * d2 +
            (greedyBh h 3 : ℤ) * d3 + (greedyBh h 4 : ℤ) * d4
          rw [hg1, hg2, hg3, hg4_eq]
          push_cast; dsimp only [g2, g3] at heq; linarith only [heq])
    exact (lem_mex h 4 hh).2 hforb
  omega

/-! ## Section 8: Section 6 upper-bound recurrence and decay -/

lemma choose_le_pow_div_fact (n d : ℕ) :
    (n.choose d : ℝ) ≤ (n : ℝ) ^ d / (d.factorial : ℝ) := by
  have hpos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  have hnat : n.choose d * d.factorial ≤ n ^ d := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n d
  exact_mod_cast hnat

lemma sum_range_pow_le (T d : ℕ) :
    ∑ t ∈ Finset.range (T + 1), (t : ℝ) ^ d ≤
      ((T + 1 : ℝ) ^ (d + 1)) / ((d + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  induction T with
  | zero =>
      simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton, one_pow]
      cases d with
      | zero => simp
      | succ d =>
          simp only [zero_pow (Nat.succ_ne_zero d), zero_mul]
          norm_num
  | succ T ih =>
      rw [Finset.sum_range_succ, add_mul]
      have hstep : ((T + 1 : ℝ) ^ d) * ((d + 1 : ℕ) : ℝ) + (T + 1 : ℝ) ^ (d + 1) ≤
          (T + 2 : ℝ) ^ (d + 1) := by
        have hbin : (T + 2 : ℝ) ^ (d + 1) =
            ∑ i ∈ Finset.range (d + 2),
              (T + 1 : ℝ) ^ i * 1 ^ (d + 1 - i) * ((d + 1).choose i : ℝ) := by
          rw [show (T + 2 : ℝ) = (T + 1 : ℝ) + 1 by ring, add_pow]
        have hsub : {d, d + 1} ⊆ Finset.range (d + 2) := by
          intro x hx; simp only [mem_insert, mem_singleton, mem_range] at hx ⊢; omega
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun i => (T + 1 : ℝ) ^ i * 1 ^ (d + 1 - i) * ((d + 1).choose i : ℝ))
          (fun i _ _ => by positivity)
        have hpair : ∑ i ∈ ({d, d + 1} : Finset ℕ),
            (T + 1 : ℝ) ^ i * 1 ^ (d + 1 - i) * ((d + 1).choose i : ℝ) =
            ((T + 1 : ℝ) ^ d) * ((d + 1 : ℕ) : ℝ) + (T + 1 : ℝ) ^ (d + 1) := by
          rw [Finset.sum_pair (by omega : d ≠ d + 1)]
          simp [Nat.choose_succ_self_right]
        linarith only [hbin, hle, hpair]
      have hcast : ((↑(T + 1) : ℝ) + 1) = (T + 2 : ℝ) := by push_cast; ring
      have hcast2 : (↑(T + 1) : ℝ) = (T : ℝ) + 1 := by push_cast; ring
      rw [hcast, hcast2]
      linarith only [ih, hstep]

lemma add_pow_leading_bound {a K h : ℝ} {m : ℕ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hK : 0 ≤ K) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    (a * h + K) ^ m ≤ a ^ m * h ^ m + (1 + K) ^ m * h ^ (m - 1) := by
  rw [add_pow, Finset.sum_range_succ]
  have hlead : (a * h) ^ m * K ^ (m - m) * (m.choose m : ℝ) = a ^ m * h ^ m := by
    simp [mul_pow]
  rw [hlead, add_comm (a ^ m * h ^ m)]
  refine add_le_add_left ?_ _
  calc ∑ i ∈ Finset.range m, (a * h) ^ i * K ^ (m - i) * (m.choose i : ℝ)
      ≤ ∑ i ∈ Finset.range m, h ^ (m - 1) * (K ^ (m - i) * (m.choose i : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have him : i ≤ m - 1 := by simp only [mem_range] at hi; omega
        have hai : a ^ i ≤ 1 := pow_le_one₀ ha0 ha1
        have hhi : h ^ i ≤ h ^ (m - 1) := pow_le_pow_right₀ hh him
        have h1 : (a * h) ^ i ≤ h ^ (m - 1) := by
          rw [mul_pow]
          calc a ^ i * h ^ i ≤ 1 * h ^ (m - 1) := mul_le_mul hai hhi (by positivity) (by norm_num)
            _ = h ^ (m - 1) := one_mul _
        have h2 : 0 ≤ K ^ (m - i) * (m.choose i : ℝ) := by positivity
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 h2
    _ = h ^ (m - 1) * ∑ i ∈ Finset.range m, (1 : ℝ) ^ i * K ^ (m - i) * (m.choose i : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ h ^ (m - 1) * ∑ i ∈ Finset.range (m + 1), (1 : ℝ) ^ i * K ^ (m - i) * (m.choose i : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_range_succ]; linarith [show (0 : ℝ) ≤ (1 : ℝ) ^ m * K ^ (m - m) * (m.choose m : ℝ) by positivity]
    _ = (1 + K) ^ m * h ^ (m - 1) := by rw [← add_pow, mul_comm]

lemma card_F1_slice_le (k h mk : ℕ) (_hh : 1 ≤ h) (_hmk : mk ≤ h) (hk : 1 ≤ k) :
    ((boundedVecs (k - 1) (h - mk) ×ˢ boundedVecs (k - 1) (h - 1)).filter
      fun p => ∀ i, p.1 i = 0 ∨ p.2 i = 0).card ≤
    ∑ j ∈ Finset.range k,
      (k - 1).choose j * (h - 1).choose j * (h - mk + (k - 1 - j)).choose (k - 1 - j) := by
  let S (A : Finset (Fin (k - 1))) :=
    ((boundedVecs (k - 1) (h - mk)).filter fun m => ∀ i, m i ≠ 0 → i ∈ Aᶜ) ×ˢ
    ((boundedVecs (k - 1) (h - 1)).filter fun m' => ∀ i, m' i ≠ 0 ↔ i ∈ A)
  have hpart : ((boundedVecs (k - 1) (h - mk) ×ˢ boundedVecs (k - 1) (h - 1)).filter
      fun p => ∀ i, p.1 i = 0 ∨ p.2 i = 0) =
    (Finset.univ : Finset (Finset (Fin (k - 1)))).biUnion S := by
    ext ⟨m, m'⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_univ, true_and, S, mem_compl]
    constructor
    · rintro ⟨⟨hm, hm'⟩, hdisj⟩
      refine ⟨Finset.univ.filter fun i => m' i ≠ 0,
        ⟨hm, fun i hmi hm'i => by rcases hdisj i with h1 | h2; exact hmi h1; exact (by simp at hm'i; exact hm'i h2)⟩,
        ⟨hm', fun i => by simp⟩⟩
    · rintro ⟨A, ⟨hm, hms⟩, ⟨hm', hm's⟩⟩
      refine ⟨⟨hm, hm'⟩, fun i => ?_⟩
      by_cases hi : m' i = 0
      · right; exact hi
      · left; by_contra hmi; exact hms i hmi ((hm's i).mp hi)
  have hdisjS : Set.PairwiseDisjoint ((Finset.univ : Finset (Finset (Fin (k - 1)))) : Set (Finset (Fin (k - 1)))) S := by
    intro A _ B _ hAB
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨m, m'⟩ h1 h2
    simp only [S, mem_product, mem_filter] at h1 h2
    apply hAB; ext i; rw [← h1.2.2 i, h2.2.2 i]
  rw [hpart, Finset.card_biUnion hdisjS]
  have hterm : ∀ A : Finset (Fin (k - 1)), (S A).card ≤
      (h - 1).choose A.card * (h - mk + (k - 1 - A.card)).choose (k - 1 - A.card) := by
    intro A
    rw [Finset.card_product]
    have h1 := card_support_subset_bounded Aᶜ (h - mk)
    have hAc : Aᶜ.card = k - 1 - A.card := by rw [Finset.card_compl, Fintype.card_fin]
    have h2 := card_pos_on_support_bounded A A.card (h - 1) rfl
    rw [h1, hAc, h2, mul_comm]
    rw [show h - mk + (k - 1 - A.card) = (k - 1 - A.card) + (h - mk) by omega, Nat.choose_symm_add]
    by_cases hle : A.card ≤ h - 1
    · rw [if_pos hle]
    · rw [if_neg hle, zero_mul, Nat.choose_eq_zero_of_lt (by omega : h - 1 < A.card), zero_mul]
  calc ∑ A : Finset (Fin (k - 1)), (S A).card
      ≤ ∑ A : Finset (Fin (k - 1)),
          (h - 1).choose A.card * (h - mk + (k - 1 - A.card)).choose (k - 1 - A.card) :=
        Finset.sum_le_sum fun A _ => hterm A
    _ = ∑ j ∈ Finset.range k,
          ∑ A ∈ (Finset.univ : Finset (Fin (k - 1))).powersetCard j,
            (h - 1).choose j * (h - mk + (k - 1 - j)).choose (k - 1 - j) := by
        have hcov : (Finset.univ : Finset (Finset (Fin (k - 1)))) =
            (Finset.range k).biUnion fun j =>
              (Finset.univ : Finset (Fin (k - 1))).powersetCard j := by
          ext A; simp only [mem_univ, mem_biUnion, mem_range, mem_powersetCard,
            Finset.subset_univ, true_and, true_iff]
          exact ⟨A.card, by have := Finset.card_le_univ A; simp at this; omega, rfl⟩
        rw [hcov, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A hA => ?_
          rw [(mem_powersetCard.mp hA).2]
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro A h1 h2
          exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    _ = ∑ j ∈ Finset.range k,
          (k - 1).choose j * (h - 1).choose j * (h - mk + (k - 1 - j)).choose (k - 1 - j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_fin, mul_assoc]

/-- One inductive step of Section 6 of `arXiv:2312.10910`. -/
lemma upper_bound_step {k : ℕ} {ak bk ak1 : ℝ}
    (hk : 4 ≤ k) (hak : 0 < ak) (hbk_lo : ak / 2 ≤ bk) (hbk_hi : bk ≤ ak)
    (hrec : bk + ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (1 - bk / ak) ^ (k - j) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) ≤ ak1)
    (ihk : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBh h k : ℝ) ≤ ak * (h : ℝ) ^ (k - 1) + C * (h : ℝ) ^ (k - 2))
    (ihk1 : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBh h (k - 1) : ℝ) ≤ C * (h : ℝ) ^ (k - 2)) :
    ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBh h (k + 1) : ℝ) ≤ ak1 * (h : ℝ) ^ k + C * (h : ℝ) ^ (k - 1) := by
  obtain ⟨Ck0, hCk0⟩ := ihk
  obtain ⟨Cp0, hCp0⟩ := ihk1
  set Ck := max Ck0 0
  set Cp := max Cp0 0
  have hCk_nn : 0 ≤ Ck := le_max_right _ _
  have hCp_nn : 0 ≤ Cp := le_max_right _ _
  have hCk : ∀ h : ℕ, 1 ≤ h →
      (greedyBh h k : ℝ) ≤ ak * (h : ℝ) ^ (k - 1) + Ck * (h : ℝ) ^ (k - 2) := fun h hh =>
    le_trans (hCk0 h hh) (by nlinarith [le_max_left Ck0 0, show (0 : ℝ) ≤ (h : ℝ) ^ (k - 2) by positivity])
  have hCp : ∀ h : ℕ, 1 ≤ h →
      (greedyBh h (k - 1) : ℝ) ≤ Cp * (h : ℝ) ^ (k - 2) := fun h hh =>
    le_trans (hCp0 h hh) (by nlinarith [le_max_left Cp0 0, show (0 : ℝ) ≤ (h : ℝ) ^ (k - 2) by positivity])
  have hbk_pos : 0 < bk := by linarith
  set D := Ck + Cp
  set K := D / ak + (k : ℝ)
  have hK_nn : 0 ≤ K := by positivity
  set Ctail : ℝ := 2 + Ck + ∑ j ∈ Finset.range k,
    ((k - 1).choose j : ℝ) * (1 + K) ^ (k - j) /
      ((j.factorial : ℝ) * ((k - j).factorial : ℝ))
  have hH_step : ∀ h : ℕ, 1 ≤ h →
      2 * Ck / ak ≤ (h : ℝ) → Cp / bk ≤ (h : ℝ) →
      (greedyBh h (k + 1) : ℝ) ≤ ak1 * (h : ℝ) ^ k + Ctail * (h : ℝ) ^ (k - 1) := by
    intro h hh hH1 hH2
    have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hpow_split : (h : ℝ) * (h : ℝ) ^ (k - 1) = (h : ℝ) ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpow_split2 : (h : ℝ) * (h : ℝ) ^ (k - 2) = (h : ℝ) ^ (k - 1) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    set B : ℕ := Nat.floor (bk * (h : ℝ) ^ k)
    have hB_le : (B : ℝ) ≤ bk * (h : ℝ) ^ k := Nat.floor_le (by positivity)
    have hB_gt : bk * (h : ℝ) ^ k - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
    set T : ℕ := Nat.floor ((1 - bk / ak) * (h : ℝ) + D / ak)
    have hT_le : (T : ℝ) ≤ (1 - bk / ak) * (h : ℝ) + D / ak := by
      have ha_frac : 0 ≤ 1 - bk / ak := by
        have : bk / ak ≤ 1 := (div_le_one hak).mpr hbk_hi; linarith
      exact Nat.floor_le (by positivity)
    -- Target sets covering `forbiddenSet h k ∩ (B, ∞)`
    let S2 : Finset ℕ := Finset.Ioc B (Nat.floor (bk * (h : ℝ) ^ k + Ck * (h : ℝ) ^ (k - 1)))
    let pairs (mk : ℕ) :=
      (boundedVecs (k - 1) (h - mk) ×ˢ boundedVecs (k - 1) (h - 1)).filter
        fun p => ∀ i, p.1 i = 0 ∨ p.2 i = 0
    let valOfZ (mk : ℕ) (p : (Fin (k - 1) → ℕ) × (Fin (k - 1) → ℕ)) : ℤ :=
      (mk : ℤ) * (greedyBh h k : ℤ) +
        ∑ i : Fin (k - 1), (greedyBh h (i.val + 1) : ℤ) * ((p.1 i : ℤ) - (p.2 i : ℤ))
    let S1 : Finset ℕ := (Finset.range (T + 1)).biUnion fun t =>
      (pairs (h - t)).image fun p => (valOfZ (h - t) p).toNat
    have hcov_all : ∀ x ∈ Finset.Ioc B (greedyBh h (k + 1) - 1), x ∈ S2 ∪ S1 := by
      intro x hx
      simp only [mem_Ioc] at hx
      have hx_lt : x < greedyBh h (k + 1) := by
        by_cases hg0 : greedyBh h (k + 1) = 0
        · rw [hg0] at hx; omega
        · omega
      have hforb := (lem_mex h k hh).1 x hx_lt
      obtain ⟨r, hr1, hr2, m, m', hm, hm', heq⟩ := hforb
      have hmono := (greedyBh_strictMono hh).monotone
      have hr_x_le : (r : ℝ) * (x : ℝ) ≤ (h : ℝ) * (greedyBh h k : ℝ) := by
        have h1 : (r : ℤ) * (x : ℤ) ≤ ∑ i : Fin k, (greedyBh h (i.val + 1) : ℤ) * (m i : ℤ) := by
          rw [heq]; refine Finset.sum_le_sum fun i _ => ?_
          have : (0 : ℤ) ≤ (greedyBh h (i.val + 1) : ℤ) * (m' i : ℤ) := by positivity
          linarith
        have h2 : ∑ i : Fin k, (greedyBh h (i.val + 1) : ℤ) * (m i : ℤ) ≤
            (greedyBh h k : ℤ) * ∑ i : Fin k, (m i : ℤ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (by exact_mod_cast hmono i.isLt) (by positivity)
        have hmZ : ∑ i : Fin k, (m i : ℤ) ≤ h := by exact_mod_cast hm
        have : (r : ℤ) * (x : ℤ) ≤ (h : ℤ) * (greedyBh h k : ℤ) := by nlinarith
        exact_mod_cast this
      have hgk_bound := hCk h hh
      have hhg_k : (h : ℝ) * (greedyBh h k : ℝ) ≤
          ak * (h : ℝ) ^ k + Ck * (h : ℝ) ^ (k - 1) := by
        calc (h : ℝ) * (greedyBh h k : ℝ)
            ≤ (h : ℝ) * (ak * (h : ℝ) ^ (k - 1) + Ck * (h : ℝ) ^ (k - 2)) :=
              mul_le_mul_of_nonneg_left hgk_bound (by positivity)
          _ = ak * ((h : ℝ) * (h : ℝ) ^ (k - 1)) + Ck * ((h : ℝ) * (h : ℝ) ^ (k - 2)) := by ring
          _ = ak * (h : ℝ) ^ k + Ck * (h : ℝ) ^ (k - 1) := by rw [hpow_split, hpow_split2]
      have hx_gt : bk * (h : ℝ) ^ k < (x : ℝ) := by
        have : (B : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx.1
        linarith
      by_cases hr3 : 3 ≤ r
      · exfalso
        have h3x : (3 : ℝ) * (bk * (h : ℝ) ^ k) < (r : ℝ) * (x : ℝ) := by
          have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
          have hbpos : 0 < bk * (h : ℝ) ^ k := by positivity
          nlinarith only [hrR, hx_gt, hbpos]
        have hCk_le : Ck * (h : ℝ) ^ (k - 1) ≤ (ak / 2) * (h : ℝ) ^ k := by
          have h1 : 2 * Ck ≤ ak * (h : ℝ) := by
            have := (div_le_iff₀ hak).mp hH1; linarith only [this]
          calc Ck * (h : ℝ) ^ (k - 1) ≤ (ak / 2 * (h : ℝ)) * (h : ℝ) ^ (k - 1) :=
                mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
            _ = (ak / 2) * (h : ℝ) ^ k := by rw [mul_assoc, hpow_split]
        have hpow_nn : 0 ≤ (h : ℝ) ^ k := by positivity
        nlinarith only [h3x, hr_x_le, hhg_k, hCk_le, hbk_lo, hpow_nn]
      · by_cases hr_two : r = 2
        · subst hr_two
          rw [mem_union]; left
          simp only [S2, mem_Ioc]
          refine ⟨hx.1, Nat.le_floor ?_⟩
          have h2x : (2 : ℝ) * (x : ℝ) ≤ ak * (h : ℝ) ^ k + Ck * (h : ℝ) ^ (k - 1) := by
            have hr2R : ((2 : ℕ) : ℝ) = 2 := by norm_num
            rw [hr2R] at hr_x_le
            linarith only [hr_x_le, hhg_k]
          have hpow_nn : 0 ≤ (h : ℝ) ^ k := by positivity
          have hc_nn : 0 ≤ Ck * (h : ℝ) ^ (k - 1) := by positivity
          nlinarith only [h2x, hbk_lo, hpow_nn, hc_nn]
        · have hr_one : r = 1 := by omega
          subst hr_one
          rw [mem_union]; right
          -- Cancel overlap between m and m'
          let M : Fin k → ℕ := fun i => m i - m' i
          let M' : Fin k → ℕ := fun i => m' i - m i
          have hM_sum : ∑ i, M i ≤ h :=
            le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le _ _) hm
          have hM'_sum : ∑ i, M' i ≤ h - 1 :=
            le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le _ _) hm'
          have hM_disj : ∀ i, M i = 0 ∨ M' i = 0 := fun i => by dsimp [M, M']; omega
          have heqM : (x : ℤ) = ∑ i : Fin k, (greedyBh h (i.val + 1) : ℤ) * ((M i : ℤ) - (M' i : ℤ)) := by
            rw [Nat.cast_one, one_mul] at heq
            rw [heq]; refine Finset.sum_congr rfl fun i _ => by dsimp [M, M']; congr 1; omega
          let last : Fin k := ⟨k - 1, by omega⟩
          have hlast_eq : last.val + 1 = k := by dsimp [last]; omega
          -- Split off last coordinate
          let splitSum : ℤ := ∑ i : Fin (k - 1),
            (greedyBh h (i.val + 1) : ℤ) * ((M ⟨i.val, by omega⟩ : ℤ) - (M' ⟨i.val, by omega⟩ : ℤ))
          have hsplit : (x : ℤ) =
              (greedyBh h k : ℤ) * ((M last : ℤ) - (M' last : ℤ)) + splitSum := by
            rw [heqM, ← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
            have hval : (greedyBh h (last.val + 1) : ℤ) = (greedyBh h k : ℤ) := by rw [hlast_eq]
            rw [hval, add_comm]; congr 1
            refine Finset.sum_bij (fun i hi => ⟨i.val, by
              have hne : i.val ≠ k - 1 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
              omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j _
              exact ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
                ⟨fun he => by have := congrArg Fin.val he; dsimp [last] at this; omega,
                  mem_univ _⟩, Fin.ext rfl⟩
            · intro _ _; rfl
          have hsp_le : splitSum ≤
              ((h - M last : ℕ) : ℤ) * (greedyBh h (k - 1) : ℤ) := by
            have hsub_sum : ∑ i : Fin (k - 1), M ⟨i.val, by omega⟩ ≤ h - M last := by
              have h1 : (∑ i : Fin (k - 1), M ⟨i.val, by omega⟩) + M last = ∑ i : Fin k, M i := by
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]; congr 1
                refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
                · intro j _; exact Finset.mem_erase.mpr
                    ⟨fun he => by have := congrArg Fin.val he; dsimp [last] at this; omega,
                      mem_univ _⟩
                · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro i hi
                  have hne : i.val ≠ k - 1 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
                  exact ⟨⟨i.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
                · intro _ _; rfl
              omega
            calc splitSum ≤ ∑ i : Fin (k - 1),
                    (greedyBh h (i.val + 1) : ℤ) * (M ⟨i.val, by omega⟩ : ℤ) :=
                  Finset.sum_le_sum fun i _ => by
                    have hnn : (0 : ℤ) ≤ (greedyBh h (i.val + 1) : ℤ) * (M' ⟨i.val, by omega⟩ : ℤ) := by
                      positivity
                    linarith only [hnn]
              _ ≤ ∑ i : Fin (k - 1), (greedyBh h (k - 1) : ℤ) * (M ⟨i.val, by omega⟩ : ℤ) :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                    (by exact_mod_cast hmono (by omega : i.val + 1 ≤ k - 1)) (by positivity)
              _ = (greedyBh h (k - 1) : ℤ) * ∑ i : Fin (k - 1), (M ⟨i.val, by omega⟩ : ℤ) :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ ((h - M last : ℕ) : ℤ) * (greedyBh h (k - 1) : ℤ) := by
                  have hZ : ∑ i : Fin (k - 1), (M ⟨i.val, by omega⟩ : ℤ) ≤ (h - M last : ℕ) := by
                    exact_mod_cast hsub_sum
                  have hg_nn : (0 : ℤ) ≤ (greedyBh h (k - 1) : ℤ) := by positivity
                  nlinarith only [hZ, hg_nn]
          have hMlast_pos : 0 < M last := by
            by_contra h0
            have hz : M last = 0 := by omega
            have hle : (x : ℤ) ≤ (h : ℤ) * (greedyBh h (k - 1) : ℤ) := by
              have : (greedyBh h k : ℤ) * ((M last : ℤ) - (M' last : ℤ)) ≤ 0 := by
                rw [hz]; simp only [Nat.cast_zero, zero_sub, mul_neg]
                linarith only [show (0 : ℤ) ≤ (greedyBh h k : ℤ) * (M' last : ℤ) by positivity]
              rw [hz] at hsp_le; simp at hsp_le; linarith only [hsplit, this, hsp_le]
            have hleR : (x : ℝ) ≤ (h : ℝ) * (greedyBh h (k - 1) : ℝ) := by exact_mod_cast hle
            have hg1_le : (h : ℝ) * (greedyBh h (k - 1) : ℝ) ≤ Cp * (h : ℝ) ^ (k - 1) := by
              calc (h : ℝ) * (greedyBh h (k - 1) : ℝ)
                  ≤ (h : ℝ) * (Cp * (h : ℝ) ^ (k - 2)) :=
                    mul_le_mul_of_nonneg_left (hCp h hh) (by positivity)
                _ = Cp * ((h : ℝ) * (h : ℝ) ^ (k - 2)) := by ring
                _ = Cp * (h : ℝ) ^ (k - 1) := by rw [hpow_split2]
            have hCp_le : Cp * (h : ℝ) ^ (k - 1) ≤ bk * (h : ℝ) ^ k := by
              have h1 : Cp ≤ bk * (h : ℝ) := by
                have := (div_le_iff₀ hbk_pos).mp hH2; linarith only [this]
              calc Cp * (h : ℝ) ^ (k - 1) ≤ (bk * (h : ℝ)) * (h : ℝ) ^ (k - 1) :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = bk * (h : ℝ) ^ k := by rw [mul_assoc, hpow_split]
            linarith only [hx_gt, hleR, hg1_le, hCp_le]
          have hM'last_zero : M' last = 0 := by
            rcases hM_disj last with h1 | h2
            · omega
            · exact h2
          have hMlast_le : M last ≤ h :=
            le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ last)) hM_sum
          set t := h - M last
          have ht_le : t ≤ T := by
            refine Nat.le_floor ?_
            have hx_ub : (x : ℝ) ≤ (M last : ℝ) * (greedyBh h k : ℝ) +
                (t : ℝ) * (greedyBh h (k - 1) : ℝ) := by
              rw [hM'last_zero] at hsplit
              have : (x : ℤ) ≤ (M last : ℤ) * (greedyBh h k : ℤ) +
                  (t : ℤ) * (greedyBh h (k - 1) : ℤ) := by
                simp only [Nat.cast_zero, sub_zero] at hsplit
                linarith only [hsplit, hsp_le]
              exact_mod_cast this
            have hMlast_R : (M last : ℝ) ≤ (h : ℝ) := by exact_mod_cast hMlast_le
            have ht_R : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast (Nat.sub_le h (M last))
            have h1 : (M last : ℝ) * (greedyBh h k : ℝ) ≤
                (M last : ℝ) * ak * (h : ℝ) ^ (k - 1) + Ck * (h : ℝ) ^ (k - 1) := by
              calc (M last : ℝ) * (greedyBh h k : ℝ)
                  ≤ (M last : ℝ) * (ak * (h : ℝ) ^ (k - 1) + Ck * (h : ℝ) ^ (k - 2)) :=
                    mul_le_mul_of_nonneg_left hgk_bound (by positivity)
                _ = (M last : ℝ) * ak * (h : ℝ) ^ (k - 1) +
                    Ck * ((M last : ℝ) * (h : ℝ) ^ (k - 2)) := by ring
                _ ≤ (M last : ℝ) * ak * (h : ℝ) ^ (k - 1) +
                    Ck * ((h : ℝ) * (h : ℝ) ^ (k - 2)) := by
                      gcongr
                _ = (M last : ℝ) * ak * (h : ℝ) ^ (k - 1) + Ck * (h : ℝ) ^ (k - 1) := by
                      rw [hpow_split2]
            have h2 : (t : ℝ) * (greedyBh h (k - 1) : ℝ) ≤ Cp * (h : ℝ) ^ (k - 1) := by
              calc (t : ℝ) * (greedyBh h (k - 1) : ℝ)
                  ≤ (h : ℝ) * (Cp * (h : ℝ) ^ (k - 2)) :=
                    mul_le_mul ht_R (hCp h hh) (by positivity) (by positivity)
                _ = Cp * ((h : ℝ) * (h : ℝ) ^ (k - 2)) := by ring
                _ = Cp * (h : ℝ) ^ (k - 1) := by rw [hpow_split2]
            have h3 : bk * (h : ℝ) ^ k < (M last : ℝ) * ak * (h : ℝ) ^ (k - 1) +
                D * (h : ℝ) ^ (k - 1) := by linarith
            have hpow_pos : (0 : ℝ) < (h : ℝ) ^ (k - 1) := by positivity
            have h4 : bk * (h : ℝ) < (M last : ℝ) * ak + D := by
              have : bk * (h : ℝ) ^ k = bk * (h : ℝ) * (h : ℝ) ^ (k - 1) := by
                rw [mul_assoc, hpow_split]
              rw [this] at h3
              exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hpow_pos)
            have ht_eqR : (t : ℝ) = (h : ℝ) - (M last : ℝ) := by
              rw [Nat.cast_sub hMlast_le]
            have h5 : (M last : ℝ) > (bk * (h : ℝ) - D) / ak := by
              exact (div_lt_iff₀ hak).mpr (by linarith only [h4])
            have : (1 - bk / ak) * (h : ℝ) + D / ak = (h : ℝ) - (bk * (h : ℝ) - D) / ak := by
              field_simp; ring
            linarith
          simp only [S1, mem_biUnion, mem_range, mem_image, pairs, mem_filter, mem_product,
            mem_boundedVecs]
          let p1 : Fin (k - 1) → ℕ := fun i => M ⟨i.val, by omega⟩
          let p2 : Fin (k - 1) → ℕ := fun i => M' ⟨i.val, by omega⟩
          have hp1_le : ∑ i, p1 i ≤ h - (h - t) := by
            have h1 : (∑ i : Fin (k - 1), p1 i) + M last = ∑ i : Fin k, M i := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]; congr 1
              refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
              · intro j _; exact Finset.mem_erase.mpr
                  ⟨fun he => by have := congrArg Fin.val he; dsimp [last] at this; omega, mem_univ _⟩
              · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro i hi
                have hne : i.val ≠ k - 1 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
                exact ⟨⟨i.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
              · intro _ _; rfl
            omega
          have hp2_le : ∑ i, p2 i ≤ h - 1 := by
            have h1 : ∑ i : Fin (k - 1), p2 i ≤ ∑ i : Fin k, M' i := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
              have : ∑ i : Fin (k - 1), p2 i =
                  ∑ i ∈ Finset.univ.erase last, M' i := by
                refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
                · intro j _; exact Finset.mem_erase.mpr
                    ⟨fun he => by have := congrArg Fin.val he; dsimp [last] at this; omega, mem_univ _⟩
                · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro i hi
                  have hne : i.val ≠ k - 1 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
                  exact ⟨⟨i.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
                · intro _ _; rfl
              omega
            omega
          refine ⟨t, by omega, (p1, p2), ⟨⟨hp1_le, hp2_le⟩, fun i => hM_disj ⟨i.val, by omega⟩⟩, ?_⟩
          have heq_val : valOfZ (h - t) (p1, p2) = (x : ℤ) := by
            rw [hsplit, hM'last_zero]
            have hht : h - t = M last := by omega
            rw [hht]; dsimp [valOfZ, splitSum, p1, p2]; ring
          rw [heq_val]; exact Int.toNat_natCast x
    have hcard_le : greedyBh h (k + 1) ≤ B + 1 + S2.card + S1.card := by
      have h1 : (Finset.Ioc B (greedyBh h (k + 1) - 1)).card ≤ (S2 ∪ S1).card :=
        Finset.card_le_card hcov_all
      have h2 : (S2 ∪ S1).card ≤ S2.card + S1.card := Finset.card_union_le _ _
      rw [Nat.card_Ioc] at h1
      omega
    have hS2_le' : (S2.card : ℝ) ≤ Ck * (h : ℝ) ^ (k - 1) + 1 := by
      have hc : S2.card = Nat.floor (bk * (h : ℝ) ^ k + Ck * (h : ℝ) ^ (k - 1)) - B := by
        simp [S2, Nat.card_Ioc]
      by_cases hle : B ≤ Nat.floor (bk * (h : ℝ) ^ k + Ck * (h : ℝ) ^ (k - 1))
      · rw [hc, Nat.cast_sub hle]
        linarith [Nat.floor_le (show 0 ≤ bk * (h : ℝ) ^ k + Ck * (h : ℝ) ^ (k - 1) by positivity)]
      · have : S2.card = 0 := by omega
        rw [this, Nat.cast_zero]; positivity
    -- Bound S1.card
    have hS1_le : (S1.card : ℝ) ≤
        (∑ j ∈ Finset.range k,
          ((k - 1).choose j : ℝ) * (1 - bk / ak) ^ (k - j) /
            ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * (h : ℝ) ^ k +
        (∑ j ∈ Finset.range k,
          ((k - 1).choose j : ℝ) * (1 + K) ^ (k - j) /
            ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * (h : ℝ) ^ (k - 1) := by
      have hc1 : S1.card ≤ ∑ t ∈ Finset.range (T + 1), (pairs (h - t)).card :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      have hc2 : ∑ t ∈ Finset.range (T + 1), (pairs (h - t)).card ≤
          ∑ j ∈ Finset.range k, ∑ t ∈ Finset.range (T + 1),
            (k - 1).choose j * (h - 1).choose j * (t + (k - 1 - j)).choose (k - 1 - j) := by
        calc ∑ t ∈ Finset.range (T + 1), (pairs (h - t)).card
            ≤ ∑ t ∈ Finset.range (T + 1), ∑ j ∈ Finset.range k,
                (k - 1).choose j * (h - 1).choose j * (t + (k - 1 - j)).choose (k - 1 - j) := by
              refine Finset.sum_le_sum fun t ht => ?_
              by_cases hth : t ≤ h
              · have hct := card_F1_slice_le k h (h - t) hh (Nat.sub_le h t) (by omega)
                dsimp only [pairs]
                rw [Nat.sub_sub_self hth] at hct ⊢
                exact hct
              · -- Wait: for t > h, h - t = 0 so h - (h - t) = h <= t!
                have := card_F1_slice_le k h (h - t) hh (Nat.sub_le h t) (by omega)
                refine le_trans this (Finset.sum_le_sum fun j _ => ?_)
                exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
          _ = _ := Finset.sum_comm
      have hcR : (S1.card : ℝ) ≤ ∑ j ∈ Finset.range k,
          ∑ t ∈ Finset.range (T + 1),
            ((k - 1).choose j : ℝ) * ((h - 1).choose j : ℝ) *
              ((t + (k - 1 - j)).choose (k - 1 - j) : ℝ) := by
        exact_mod_cast le_trans hc1 hc2
      refine le_trans hcR ?_
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjk : j < k := mem_range.mp hj
      set d := k - 1 - j
      have hd1 : d + 1 = k - j := by omega
      have hjd : j + d = k - 1 := by omega
      have hjd1 : j + (d + 1) = k := by omega
      have hc_h : ((h - 1).choose j : ℝ) ≤ (h : ℝ) ^ j / (j.factorial : ℝ) := by
        calc ((h - 1).choose j : ℝ) ≤ ((h - 1 : ℕ) : ℝ) ^ j / (j.factorial : ℝ) :=
              choose_le_pow_div_fact (h - 1) j
          _ ≤ (h : ℝ) ^ j / (j.factorial : ℝ) := by
              gcongr; exact_mod_cast Nat.sub_le h 1
      have hsum_t : ∑ t ∈ Finset.range (T + 1), ((t + d).choose d : ℝ) ≤
          ((T + d + 1 : ℝ) ^ (d + 1)) / (((d + 1).factorial : ℕ) : ℝ) := by
        have hstep1 : ∑ t ∈ Finset.range (T + 1), ((t + d).choose d : ℝ) ≤
            (∑ t ∈ Finset.range (T + 1), ((t + d : ℕ) : ℝ) ^ d) / (d.factorial : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_le_sum fun t _ => choose_le_pow_div_fact (t + d) d
        have hstep2 : ∑ t ∈ Finset.range (T + 1), ((t + d : ℕ) : ℝ) ^ d ≤
            ∑ u ∈ Finset.range (T + d + 1), (u : ℝ) ^ d := by
          have : ∑ t ∈ Finset.range (T + 1), ((t + d : ℕ) : ℝ) ^ d =
              ∑ u ∈ Finset.Ico d (T + d + 1), (u : ℝ) ^ d := by
            refine Finset.sum_bij (fun t _ => t + d) ?_ ?_ ?_ ?_
            · intro t ht; simp only [mem_range, mem_Ico] at ht ⊢; omega
            · intro _ _ _ _ he; omega
            · intro u hu; simp only [mem_Ico] at hu
              exact ⟨u - d, by simp only [mem_range]; omega, by omega⟩
            · intro _ _; rfl
          rw [this]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
            simp only [mem_Ico, mem_range] at hu ⊢; omega) (fun _ _ _ => by positivity)
        have hstep3 := sum_range_pow_le (T + d) d
        have hfact : (d.factorial : ℝ) * ((d + 1 : ℕ) : ℝ) = ((d + 1).factorial : ℝ) := by
          exact_mod_cast (by rw [mul_comm, Nat.factorial_succ] :
            d.factorial * (d + 1) = (d + 1).factorial)
        have htd : ((T + d : ℕ) : ℝ) + 1 = (T + d + 1 : ℝ) := by push_cast; ring
        calc ∑ t ∈ Finset.range (T + 1), ((t + d).choose d : ℝ)
            ≤ (∑ u ∈ Finset.range (T + d + 1), (u : ℝ) ^ d) / (d.factorial : ℝ) :=
              le_trans hstep1 (div_le_div_of_nonneg_right hstep2 (by positivity))
          _ ≤ (((T + d + 1 : ℝ) ^ (d + 1)) / ((d + 1 : ℕ) : ℝ)) / (d.factorial : ℝ) := by
              rw [← htd]; exact div_le_div_of_nonneg_right hstep3 (by positivity)
          _ = ((T + d + 1 : ℝ) ^ (d + 1)) / (((d + 1).factorial : ℕ) : ℝ) := by
              rw [div_div, mul_comm ((d + 1 : ℕ) : ℝ), hfact]
      have hbase : (T + d + 1 : ℝ) ≤ (1 - bk / ak) * (h : ℝ) + K := by
        have hd_le : (d + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ k)
        dsimp [K]; linarith
      have ha_nn : 0 ≤ 1 - bk / ak := by
        have : bk / ak ≤ 1 := (div_le_one hak).mpr hbk_hi; linarith
      have ha_le1 : 1 - bk / ak ≤ 1 := by linarith [show 0 ≤ bk / ak by positivity]
      have hpow_b : (T + d + 1 : ℝ) ^ (d + 1) ≤
          (1 - bk / ak) ^ (d + 1) * (h : ℝ) ^ (d + 1) +
            (1 + K) ^ (d + 1) * (h : ℝ) ^ d := by
        calc (T + d + 1 : ℝ) ^ (d + 1)
            ≤ ((1 - bk / ak) * (h : ℝ) + K) ^ (d + 1) := by gcongr
          _ ≤ (1 - bk / ak) ^ (d + 1) * (h : ℝ) ^ (d + 1) +
                (1 + K) ^ (d + 1) * (h : ℝ) ^ d := by
              simpa using add_pow_leading_bound ha_nn ha_le1 hK_nn hhR (by omega : 1 ≤ d + 1)
      have hfactor : ∑ t ∈ Finset.range (T + 1),
            ((k - 1).choose j : ℝ) * ((h - 1).choose j : ℝ) * ((t + d).choose d : ℝ) =
          ((k - 1).choose j : ℝ) * ((h - 1).choose j : ℝ) *
            ∑ t ∈ Finset.range (T + 1), ((t + d).choose d : ℝ) := by
        rw [Finset.mul_sum]
      rw [hfactor]
      calc ((k - 1).choose j : ℝ) * ((h - 1).choose j : ℝ) *
              ∑ t ∈ Finset.range (T + 1), ((t + d).choose d : ℝ)
          ≤ ((k - 1).choose j : ℝ) * ((h : ℝ) ^ j / (j.factorial : ℝ)) *
              ((((1 - bk / ak) ^ (d + 1) * (h : ℝ) ^ (d + 1) +
                (1 + K) ^ (d + 1) * (h : ℝ) ^ d)) / ((d + 1).factorial : ℝ)) := by
            have h1 : ((k - 1).choose j : ℝ) * ((h - 1).choose j : ℝ) ≤
                ((k - 1).choose j : ℝ) * ((h : ℝ) ^ j / (j.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hc_h (Nat.cast_nonneg _)
            have h2 := le_trans hsum_t (div_le_div_of_nonneg_right hpow_b (by positivity))
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((k - 1).choose j : ℝ) * (1 - bk / ak) ^ (d + 1) /
              ((j.factorial : ℝ) * ((d + 1).factorial : ℝ)) * (h : ℝ) ^ (j + (d + 1)) +
            ((k - 1).choose j : ℝ) * (1 + K) ^ (d + 1) /
              ((j.factorial : ℝ) * ((d + 1).factorial : ℝ)) * (h : ℝ) ^ (j + d) := by
            rw [pow_add (h : ℝ) j (d + 1), pow_add (h : ℝ) j d]; ring
        _ = ((k - 1).choose j : ℝ) * (1 - bk / ak) ^ (k - j) /
              ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) * (h : ℝ) ^ k +
            ((k - 1).choose j : ℝ) * (1 + K) ^ (k - j) /
              ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) * (h : ℝ) ^ (k - 1) := by
            rw [hd1, hjd, show j + (k - j) = k by omega]
    have hcard_R : (greedyBh h (k + 1) : ℝ) ≤ (B : ℝ) + 1 + (S2.card : ℝ) + (S1.card : ℝ) := by
      exact_mod_cast hcard_le
    have h1_le : (1 : ℝ) ≤ (h : ℝ) ^ (k - 1) := one_le_pow₀ hhR
    have hsum_coeff : (bk + ∑ j ∈ Finset.range k,
          ((k - 1).choose j : ℝ) * (1 - bk / ak) ^ (k - j) /
            ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * (h : ℝ) ^ k ≤
        ak1 * (h : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hrec (by positivity)
    rw [add_mul] at hsum_coeff
    dsimp [Ctail]
    linarith only [hcard_R, hB_le, hS2_le', hS1_le, h1_le, hsum_coeff]
  -- Absorb finitely many small h < H0 into C
  set H0 : ℕ := max 1 (max (Nat.ceil (2 * Ck / ak)) (Nat.ceil (Cp / bk)))
  set Csmall : ℝ := ∑ h ∈ Finset.range H0, (greedyBh h (k + 1) : ℝ)
  refine ⟨max Ctail Csmall, fun h hh => ?_⟩
  by_cases hbig : H0 ≤ h
  · have h1 : 2 * Ck / ak ≤ (h : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right 1 _) hbig))
    have h2 : Cp / bk ≤ (h : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right 1 _) hbig))
    exact le_trans (hH_step h hh h1 h2) (by
      gcongr; exact le_max_left _ _)
  · have hmem : h ∈ Finset.range H0 := mem_range.mpr (by omega)
    have hle1 : (greedyBh h (k + 1) : ℝ) ≤ Csmall :=
      Finset.single_le_sum (f := fun h : ℕ => (greedyBh h (k + 1) : ℝ)) (fun _ _ => by positivity) hmem
    have hpow_ge : (1 : ℝ) ≤ (h : ℝ) ^ (k - 1) := one_le_pow₀ (by exact_mod_cast hh)
    have hak1_nn : 0 ≤ ak1 := by
      have : 0 ≤ ∑ j ∈ Finset.range k,
          ((k - 1).choose j : ℝ) * (1 - bk / ak) ^ (k - j) /
            ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) :=
        Finset.sum_nonneg fun j _ => by
          have : 0 ≤ 1 - bk / ak := by linarith [(div_le_one hak).mpr hbk_hi]
          positivity
      linarith
    calc (greedyBh h (k + 1) : ℝ) ≤ Csmall := hle1
      _ ≤ Csmall * (h : ℝ) ^ (k - 1) := by nlinarith [show (0 : ℝ) ≤ Csmall by positivity]
      _ ≤ max Ctail Csmall * (h : ℝ) ^ (k - 1) := by gcongr; exact le_max_right _ _
      _ ≤ ak1 * (h : ℝ) ^ k + max Ctail Csmall * (h : ℝ) ^ (k - 1) := by
          linarith [show 0 ≤ ak1 * (h : ℝ) ^ k by positivity]

lemma alphaSeq_pos : ∀ k : ℕ, 1 ≤ k → 0 < (alphaSeq k : ℝ)
  | 0, h => by omega
  | 1, _ => by simp [alphaSeq]
  | 2, _ => by simp [alphaSeq]
  | 3, _ => by simp [alphaSeq]
  | 4, _ => by norm_num [alphaSeq]
  | 5, _ => by norm_num [alphaSeq]
  | 6, _ => by norm_num [alphaSeq]
  | 7, _ => by norm_num [alphaSeq]
  | k + 8, _ => by
      have ih := alphaSeq_pos (k + 7) (by omega)
      have hsum_nn : (0 : ℚ) ≤
          (∑ j ∈ Finset.range (k + 7),
            (Nat.choose (k + 6) j * Nat.choose (k + 7) j * 2 ^ j : ℚ)) /
          ((2 ^ (k + 7) * Nat.factorial (k + 7) : ℕ) : ℚ) := by positivity
      have hrec : alphaSeq (k + 8) = alphaSeq (k + 7) / 2 +
          (∑ j ∈ Finset.range (k + 7),
            (Nat.choose (k + 6) j * Nat.choose (k + 7) j * 2 ^ j : ℚ)) /
          ((2 ^ (k + 7) * Nat.factorial (k + 7) : ℕ) : ℚ) := by rfl
      rw [hrec]; push_cast
      have hsumR : (0 : ℝ) ≤ ((∑ j ∈ Finset.range (k + 7),
            (Nat.choose (k + 6) j * Nat.choose (k + 7) j * 2 ^ j : ℚ)) /
          ((2 ^ (k + 7) * Nat.factorial (k + 7) : ℕ) : ℚ) : ℚ) := by exact_mod_cast hsum_nn
      push_cast at hsumR
      linarith only [ih, hsumR]

lemma alphaSeq_rec_ge7 (k : ℕ) (hk : 7 ≤ k) :
    (alphaSeq (k + 1) : ℝ) = (alphaSeq k : ℝ) / 2 +
      ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (k - j) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdef : alphaSeq (m + 7 + 1) = alphaSeq (m + 7) / 2 +
      (∑ j ∈ Finset.range (m + 7),
        (Nat.choose (m + 7 - 1) j * Nat.choose (m + 7) j * 2 ^ j : ℚ)) /
      ((2 ^ (m + 7) * Nat.factorial (m + 7) : ℕ) : ℚ) := rfl
  rw [hdef]; push_cast; congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ m + 7 := le_of_lt (mem_range.mp hj)
  have hchoose : ((m + 7).choose j : ℝ) * (j.factorial : ℝ) * ((m + 7 - j).factorial : ℝ) =
      ((m + 7).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (m + 7 - j) = (2 : ℝ) ^ (m + 7) := by
    rw [← pow_add, Nat.add_sub_cancel' hjk]
  have hpos1 : (j.factorial : ℝ) ≠ 0 := by positivity
  have hpos2 : ((m + 7 - j).factorial : ℝ) ≠ 0 := by positivity
  have hpos3 : ((m + 7).factorial : ℝ) ≠ 0 := by positivity
  have hpos4 : (2 : ℝ) ^ (m + 7 - j) ≠ 0 := by positivity
  have hpos5 : (2 : ℝ) ^ (m + 7) ≠ 0 := by positivity
  rw [one_div_pow]
  field_simp
  calc ((m + 6).choose j : ℝ) * ((m + 7).choose j : ℝ) * (2 : ℝ) ^ j *
          (2 : ℝ) ^ (m + 7 - j) * (j.factorial : ℝ) * ((m + 7 - j).factorial : ℝ)
      = ((m + 6).choose j : ℝ) *
          (((m + 7).choose j : ℝ) * (j.factorial : ℝ) * ((m + 7 - j).factorial : ℝ)) *
          ((2 : ℝ) ^ j * (2 : ℝ) ^ (m + 7 - j)) := by ring
    _ = ((m + 6).choose j : ℝ) * ((m + 7).factorial : ℝ) * (2 : ℝ) ^ (m + 7) := by
        rw [hchoose, hpow]
    _ = ((m + 6).choose j : ℝ) * (2 : ℝ) ^ (m + 7) * ((m + 7).factorial : ℝ) := by ring

lemma thm_upper_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBh h k : ℝ) ≤ (alphaSeq k : ℝ) * (h : ℝ) ^ (k - 1) + C * (h : ℝ) ^ (k - 2) := by
  have hγ3 : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h → (greedyBh h 3 : ℝ) ≤ C * (h : ℝ) ^ 2 :=
    ⟨3, fun h hh => by
      rw [greedyBh_three hh]; push_cast
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      nlinarith⟩
  have hγ4 : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBh h 4 : ℝ) ≤ (alphaSeq 4 : ℝ) * (h : ℝ) ^ 3 + C * (h : ℝ) ^ 2 :=
    ⟨4, fun h hh => by
      rw [greedyBh_four hh]; norm_num [alphaSeq]
      have h1' : 2 * (((h + 3) / 2 : ℕ) : ℝ) ≤ (h : ℝ) + 3 := by
        exact_mod_cast (show 2 * ((h + 3) / 2) ≤ h + 3 by omega)
      have h2' : 2 * (((3 * h) / 2 : ℕ) : ℝ) ≤ 3 * (h : ℝ) := by
        exact_mod_cast (show 2 * ((3 * h) / 2) ≤ 3 * h by omega)
      have h1R : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hsq : 0 ≤ (h : ℝ) ^ 2 := sq_nonneg (h : ℝ)
      have hm1 : 2 * (((h + 3) / 2 : ℕ) : ℝ) * (h : ℝ) ^ 2 ≤ ((h : ℝ) + 3) * (h : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h1' hsq
      have hh_sq : (h : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith only [h1R]
      have h1_sq : (1 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith only [h1R]
      linarith only [hm1, h2', hh_sq, h1_sq]⟩
  have hγ5 : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBh h 5 : ℝ) ≤ (alphaSeq 5 : ℝ) * (h : ℝ) ^ 4 + C * (h : ℝ) ^ 3 :=
    upper_bound_step (k := 4) (ak := alphaSeq 4) (bk := 406671 / 1000000) (ak1 := alphaSeq 5)
      (by norm_num) (by norm_num [alphaSeq]) (by norm_num [alphaSeq]) (by norm_num [alphaSeq])
      (by norm_num [alphaSeq, Finset.sum_range_succ, Nat.factorial, Nat.choose]) hγ4 hγ3
  have hγ4_s : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h → (greedyBh h 4 : ℝ) ≤ C * (h : ℝ) ^ 3 := by
    obtain ⟨C, hC⟩ := hγ4
    refine ⟨(alphaSeq 4 : ℝ) + max C 0, fun h hh => ?_⟩
    have := hC h hh
    have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have h2 : C * (h : ℝ) ^ 2 ≤ max C 0 * (h : ℝ) ^ 3 := by
      calc C * (h : ℝ) ^ 2 ≤ max C 0 * (h : ℝ) ^ 2 := by gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (h : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (le_max_right _ _)
    rw [add_mul]; linarith only [this, h2]
  have hγ6 : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBh h 6 : ℝ) ≤ (alphaSeq 6 : ℝ) * (h : ℝ) ^ 5 + C * (h : ℝ) ^ 4 :=
    upper_bound_step (k := 5) (ak := alphaSeq 5) (bk := 308672 / 1000000) (ak1 := alphaSeq 6)
      (by norm_num) (by norm_num [alphaSeq]) (by norm_num [alphaSeq]) (by norm_num [alphaSeq])
      (by norm_num [alphaSeq, Finset.sum_range_succ, Nat.factorial, Nat.choose]) hγ5 hγ4_s
  have hγ5_s : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h → (greedyBh h 5 : ℝ) ≤ C * (h : ℝ) ^ 4 := by
    obtain ⟨C, hC⟩ := hγ5
    refine ⟨(alphaSeq 5 : ℝ) + max C 0, fun h hh => ?_⟩
    have := hC h hh
    have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have h2 : C * (h : ℝ) ^ 3 ≤ max C 0 * (h : ℝ) ^ 4 := by
      calc C * (h : ℝ) ^ 3 ≤ max C 0 * (h : ℝ) ^ 3 := by gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (h : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (le_max_right _ _)
    rw [add_mul]; linarith only [this, h2]
  have hγ7 : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBh h 7 : ℝ) ≤ (alphaSeq 7 : ℝ) * (h : ℝ) ^ 6 + C * (h : ℝ) ^ 5 :=
    upper_bound_step (k := 6) (ak := alphaSeq 6) (bk := 203975 / 1000000) (ak1 := alphaSeq 7)
      (by norm_num) (by norm_num [alphaSeq]) (by norm_num [alphaSeq]) (by norm_num [alphaSeq])
      (by norm_num [alphaSeq, Finset.sum_range_succ, Nat.factorial, Nat.choose]) hγ6 hγ5_s
  have hge7 : ∀ n : ℕ,
      (∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
        (greedyBh h (n + 7) : ℝ) ≤
          (alphaSeq (n + 7) : ℝ) * (h : ℝ) ^ (n + 6) + C * (h : ℝ) ^ (n + 5)) ∧
      (∃ C : ℝ, ∀ h : ℕ, 1 ≤ h → (greedyBh h (n + 6) : ℝ) ≤ C * (h : ℝ) ^ (n + 5)) := by
    intro n
    induction n with
    | zero =>
        refine ⟨hγ7, ?_⟩
        obtain ⟨C, hC⟩ := hγ6
        refine ⟨(alphaSeq 6 : ℝ) + max C 0, fun h hh => ?_⟩
        have := hC h hh
        have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        have h2 : C * (h : ℝ) ^ 4 ≤ max C 0 * (h : ℝ) ^ 5 := by
          calc C * (h : ℝ) ^ 4 ≤ max C 0 * (h : ℝ) ^ 4 := by gcongr; exact le_max_left _ _
            _ ≤ max C 0 * (h : ℝ) ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega))
                (le_max_right _ _)
        simp only [zero_add]
        rw [add_mul]; linarith only [this, h2]
    | succ n ih =>
        obtain ⟨ih_cur, ih_prev⟩ := ih
        have hcur_s : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
            (greedyBh h (n + 7) : ℝ) ≤ C * (h : ℝ) ^ (n + 6) := by
          obtain ⟨C, hC⟩ := ih_cur
          refine ⟨(alphaSeq (n + 7) : ℝ) + max C 0, fun h hh => ?_⟩
          have := hC h hh
          have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
          have h2 : C * (h : ℝ) ^ (n + 5) ≤ max C 0 * (h : ℝ) ^ (n + 6) := by
            calc C * (h : ℝ) ^ (n + 5) ≤ max C 0 * (h : ℝ) ^ (n + 5) := by
                  gcongr; exact le_max_left _ _
              _ ≤ max C 0 * (h : ℝ) ^ (n + 6) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (le_max_right _ _)
          have := hC h hh
          rw [add_mul]; linarith only [this, h2]
        have hstep := upper_bound_step (k := n + 7)
          (ak := alphaSeq (n + 7)) (bk := (alphaSeq (n + 7) : ℝ) / 2)
          (ak1 := alphaSeq (n + 8))
          (by omega) (alphaSeq_pos (n + 7) (by omega)) le_rfl
          (by linarith [alphaSeq_pos (n + 7) (by omega)])
          (by
            have hrec := alphaSeq_rec_ge7 (n + 7) (by omega)
            have hfrac : 1 - (alphaSeq (n + 7) : ℝ) / 2 / (alphaSeq (n + 7) : ℝ) = 1 / 2 := by
              have hne : (alphaSeq (n + 7) : ℝ) ≠ 0 := ne_of_gt (alphaSeq_pos (n + 7) (by omega))
              field_simp; ring
            rw [hfrac]
            linarith)
          ih_cur ih_prev
        exact ⟨by simpa [show n + 1 + 7 = n + 7 + 1 by omega, show n + 1 + 6 = n + 7 by omega,
          show n + 1 + 5 = n + 6 by omega] using hstep, by simpa using hcur_s⟩
  by_cases h7 : 7 ≤ k
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h7
    simpa [show n + 7 - 1 = n + 6 by omega, show n + 7 - 2 = n + 5 by omega] using (hge7 n).1
  · interval_cases k
    · exact hγ4
    · exact hγ5
    · exact hγ6

lemma alphaSeq_decay_bound :
    ∃ M : ℝ, ∀ k : ℕ, (2 : ℝ) ^ k * (alphaSeq k : ℝ) ≤ M := by
  have hstep_tight : ∀ k : ℕ, 7 ≤ k →
      (2 : ℝ) ^ (k + 1) * (alphaSeq (k + 1) : ℝ) ≤
        (2 : ℝ) ^ k * (alphaSeq k : ℝ) + (8 : ℝ) ^ k / (k.factorial : ℝ) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hdef : alphaSeq (m + 7 + 1) = alphaSeq (m + 7) / 2 +
        (∑ j ∈ Finset.range (m + 7),
          (Nat.choose (m + 7 - 1) j * Nat.choose (m + 7) j * 2 ^ j : ℚ)) /
        ((2 ^ (m + 7) * Nat.factorial (m + 7) : ℕ) : ℚ) := rfl
    rw [hdef]; push_cast
    have hmul_eq : (2 : ℝ) ^ (m + 7 + 1) * ((alphaSeq (m + 7) : ℝ) / 2) =
        (2 : ℝ) ^ (m + 7) * (alphaSeq (m + 7) : ℝ) := by rw [pow_succ]; ring
    rw [mul_add, hmul_eq]
    gcongr
    have hsum_le : 2 * ∑ j ∈ Finset.range (m + 7),
          ((m + 7 - 1).choose j : ℝ) * ((m + 7).choose j : ℝ) * (2 : ℝ) ^ j ≤
        (8 : ℝ) ^ (m + 7) := by
      calc 2 * ∑ j ∈ Finset.range (m + 7),
              ((m + 7 - 1).choose j : ℝ) * ((m + 7).choose j : ℝ) * (2 : ℝ) ^ j
          ≤ 2 * ∑ j ∈ Finset.range (m + 7),
              ((m + 7).choose j : ℝ) * ((m + 7).choose j : ℝ) * (2 : ℝ) ^ (m + 6) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by norm_num)
            have h1 : (m + 7 - 1).choose j ≤ (m + 7).choose j :=
              Nat.choose_le_choose j (Nat.sub_le _ _)
            have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (m + 6) :=
              pow_le_pow_right₀ (by norm_num) (by have := mem_range.mp hj; omega)
            gcongr
        _ = (2 : ℝ) ^ (m + 7) * ∑ j ∈ Finset.range (m + 7), ((m + 7).choose j : ℝ) ^ 2 := by
            rw [show (2 : ℝ) ^ (m + 7) = 2 * (2 : ℝ) ^ (m + 6) by
              rw [show m + 7 = (m + 6) + 1 by omega, pow_succ]; ring]
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (2 : ℝ) ^ (m + 7) * (∑ j ∈ Finset.range (m + 7 + 1), ((m + 7).choose j : ℝ)) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsub : ∑ j ∈ Finset.range (m + 7), ((m + 7).choose j : ℝ) ^ 2 ≤
                ∑ j ∈ Finset.range (m + 7 + 1), ((m + 7).choose j : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.le_succ _)) (fun _ _ _ => sq_nonneg _)
            exact le_trans hsub (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => by positivity)
        _ = (8 : ℝ) ^ (m + 7) := by
            have hsum_bin : ∑ j ∈ Finset.range (m + 7 + 1), ((m + 7).choose j : ℝ) =
                (2 : ℝ) ^ (m + 7) := by exact_mod_cast Nat.sum_range_choose (m + 7)
            rw [hsum_bin, show (8 : ℝ) = 2 * 2 ^ 2 by norm_num, mul_pow, ← pow_mul, ← pow_mul,
              mul_comm 2 (m + 7)]
    calc (2 : ℝ) ^ (m + 7 + 1) *
            ((∑ j ∈ Finset.range (m + 7),
              ((m + 7 - 1).choose j : ℝ) * ((m + 7).choose j : ℝ) * (2 : ℝ) ^ j) /
            ((2 : ℝ) ^ (m + 7) * ((m + 7).factorial : ℝ)))
        = 2 * (∑ j ∈ Finset.range (m + 7),
              ((m + 7 - 1).choose j : ℝ) * ((m + 7).choose j : ℝ) * (2 : ℝ) ^ j) /
            ((m + 7).factorial : ℝ) := by rw [pow_succ]; field_simp
      _ ≤ (8 : ℝ) ^ (m + 7) / ((m + 7).factorial : ℝ) := by gcongr
  have hsum_all : ∀ n : ℕ,
      (2 : ℝ) ^ (n + 7) * (alphaSeq (n + 7) : ℝ) ≤
        (2 : ℝ) ^ 7 * (alphaSeq 7 : ℝ) + ∑ i ∈ Finset.range n, (8 : ℝ) ^ (i + 7) / ((i + 7).factorial : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hs := hstep_tight (n + 7) (by omega)
        have heq : n + 1 + 7 = n + 7 + 1 := by omega
        rw [heq]; linarith
  have hsumm : Summable (fun i : ℕ => (8 : ℝ) ^ i / (i.factorial : ℝ)) :=
    Real.summable_pow_div_factorial 8
  set M₀ : ℝ := (2 : ℝ) ^ 7 * (alphaSeq 7 : ℝ) + ∑' i : ℕ, (8 : ℝ) ^ i / (i.factorial : ℝ)
  set M := max M₀ (∑ k ∈ Finset.range 7, (2 : ℝ) ^ k * (alphaSeq k : ℝ))
  refine ⟨M, fun k => ?_⟩
  by_cases h7 : 7 ≤ k
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h7
    have h1 := hsum_all n
    have h2 : ∑ i ∈ Finset.range n, (8 : ℝ) ^ (i + 7) / ((i + 7).factorial : ℝ) ≤
        ∑' i : ℕ, (8 : ℝ) ^ i / (i.factorial : ℝ) := by
      have hinj : (Finset.range n).image (· + 7) = Finset.Ico 7 (n + 7) := by
        ext x; simp only [mem_image, mem_range, mem_Ico]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro hx; exact ⟨x - 7, by omega, by omega⟩
      have hre : ∑ i ∈ Finset.range n, (8 : ℝ) ^ (i + 7) / ((i + 7).factorial : ℝ) =
          ∑ j ∈ Finset.Ico 7 (n + 7), (8 : ℝ) ^ j / (j.factorial : ℝ) := by
        rw [← hinj, Finset.sum_image (fun _ _ _ _ h => by omega)]
      rw [hre]
      exact hsumm.sum_le_tsum _ (fun _ _ => by positivity)
    exact le_trans (by linarith) (le_max_left _ _)
  · have hmem : k ∈ Finset.range 7 := mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun i : ℕ => (2 : ℝ) ^ i * (alphaSeq i : ℝ))
      (fun i _ => by
        by_cases hi : i = 0
        · subst hi; simp [alphaSeq]
        · have := alphaSeq_pos i (by omega); positivity)
      hmem
    exact le_trans hle (le_max_right _ _)

lemma alphaSeq_tendsto_zero (ε : ℝ) (hε0 : 0 < ε) (hε2 : ε < 2) :
    Filter.Tendsto (fun k : ℕ => (2 - ε) ^ k * (alphaSeq k : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨M, hM⟩ := alphaSeq_decay_bound
  have hM_nn : 0 ≤ M := le_trans (by simp [alphaSeq]) (hM 0)
  have hratio_nn : 0 ≤ (2 - ε) / 2 := by linarith
  have hratio_lt : (2 - ε) / 2 < 1 := by linarith
  have hdom : Filter.Tendsto (fun k : ℕ => M * ((2 - ε) / 2) ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul M
  refine squeeze_zero ?_ ?_ hdom
  · intro k
    by_cases hk : k = 0
    · subst hk; simp [alphaSeq]
    · have ha := alphaSeq_pos k (by omega)
      have hb : 0 ≤ 2 - ε := by linarith
      positivity
  · intro k
    have hkM := hM k
    have hpow : (2 - ε) ^ k = (2 : ℝ) ^ k * ((2 - ε) / 2) ^ k := by
      rw [div_pow]; field_simp
    rw [hpow]
    calc (2 : ℝ) ^ k * ((2 - ε) / 2) ^ k * (alphaSeq k : ℝ)
        = ((2 : ℝ) ^ k * (alphaSeq k : ℝ)) * ((2 - ε) / 2) ^ k := by ring
      _ ≤ M * ((2 - ε) / 2) ^ k := mul_le_mul_of_nonneg_right hkM (by positivity)

end OMA.P_arxiv_2312_10910_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_10910_c2.main :=
  ⟨OMA.P_arxiv_2312_10910_c2.parent_stmt,
   OMA.P_arxiv_2312_10910_c2.lem_combinatorics_lower,
   OMA.P_arxiv_2312_10910_c2.lem_combinatorics,
   OMA.P_arxiv_2312_10910_c2.lem_greedy_forbiddens,
   fun _ k hh => OMA.P_arxiv_2312_10910_c2.greedyBh_succ_le_mul_add_one hh k,
   OMA.P_arxiv_2312_10910_c2.lem_mex,
   fun h hh =>
     ⟨OMA.P_arxiv_2312_10910_c2.greedyBh_zero h,
      OMA.P_arxiv_2312_10910_c2.greedyBh_one hh,
      OMA.P_arxiv_2312_10910_c2.greedyBh_two hh,
      OMA.P_arxiv_2312_10910_c2.greedyBh_three hh,
      OMA.P_arxiv_2312_10910_c2.greedyBh_four hh⟩,
   OMA.P_arxiv_2312_10910_c2.thm_g5_lower,
   OMA.P_arxiv_2312_10910_c2.thm_upper_bound,
   OMA.P_arxiv_2312_10910_c2.alphaSeq_decay_bound,
   OMA.P_arxiv_2312_10910_c2.alphaSeq_tendsto_zero⟩
