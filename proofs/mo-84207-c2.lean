import OMAStatements.S_mo_84207_c2

open Finset Filter Topology
namespace OMA.S_mo_84207_c2

noncomputable section

private def w (s : Finset ℕ) : ℝ := Real.log (antichains s).card

private lemma good {s t : Finset ℕ} :
    t ∈ antichains s ↔ t ⊆ s ∧ ∀ x ∈ t, ∀ y ∈ t, x ∣ y → x = y := by
  simp only [antichains, mem_filter, mem_powerset]

private lemma pos (s : Finset ℕ) : 0 < ((antichains s).card : ℝ) := by
  exact_mod_cast card_pos.mpr (show (antichains s).Nonempty from ⟨∅, by simp [good]⟩)

private lemma mono {s t : Finset ℕ} (h : s ⊆ t) : w s ≤ w t := by
  apply Real.log_le_log (pos s)
  exact_mod_cast card_le_card (show antichains s ⊆ antichains t from fun a ha =>
    good.mpr ⟨(good.mp ha).1.trans h, (good.mp ha).2⟩)

private lemma crude (s : Finset ℕ) : w s ≤ s.card * Real.log 2 := by
  have h : (antichains s).card ≤ 2 ^ s.card := by
    rw [← card_powerset]
    exact card_le_card (filter_subset _ _)
  rw [← Real.log_pow]
  exact Real.log_le_log (pos s) (by exact_mod_cast h)

private lemma cut {s a : Finset ℕ} (ha : a ∈ antichains s) (t : Finset ℕ) :
    a ∩ t ∈ antichains t := by
  refine good.mpr ⟨inter_subset_right, ?_⟩
  exact fun x hx y hy => (good.mp ha).2 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1

private lemma split_le (s t : Finset ℕ) : w (s ∪ t) ≤ w s + w t := by
  have h : (antichains (s ∪ t)).card ≤ ((antichains s) ×ˢ (antichains t)).card := by
    apply card_le_card_of_injOn (fun a => (a ∩ s, a ∩ t))
    · exact fun a ha => mem_product.mpr ⟨cut ha s, cut ha t⟩
    · have recov : ∀ a ∈ antichains (s ∪ t), a ∩ s ∪ a ∩ t = a := by
        intro a ha
        rw [← inter_union_distrib_left, inter_eq_left.mpr (good.mp ha).1]
      intro a ha b hb e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      exact (recov a ha).symm.trans ((congrArg₂ (· ∪ ·) e₁ e₂).trans (recov b hb))
  rw [card_product] at h
  unfold w
  rw [← Real.log_mul (pos s).ne' (pos t).ne']
  exact Real.log_le_log (pos _) (by exact_mod_cast h)

private lemma join_le {s t : Finset ℕ}
    (h : ∀ x ∈ s, ∀ y ∈ t, ¬ x ∣ y ∧ ¬ y ∣ x) : w s + w t ≤ w (s ∪ t) := by
  have recov : ∀ z ∈ antichains s ×ˢ antichains t,
      ((z.1 ∪ z.2) ∩ s, (z.1 ∪ z.2) ∩ t) = z := by
    rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have has := (good.mp ha).1
    have hbt := (good.mp hb).1
    have ds : Disjoint s t := disjoint_left.mpr fun _ hx hy => (h _ hx _ hy).1 (dvd_refl _)
    simp only [union_inter_distrib_right, inter_eq_left.mpr has, inter_eq_left.mpr hbt,
      disjoint_iff_inter_eq_empty.mp (ds.mono_left has),
      disjoint_iff_inter_eq_empty.mp (ds.symm.mono_left hbt), empty_union, union_empty]
  have hcard : (antichains s ×ˢ antichains t).card ≤ (antichains (s ∪ t)).card := by
    apply card_le_card_of_injOn (fun z => z.1 ∪ z.2)
    · intro z hz
      obtain ⟨ha,hb⟩ := mem_product.mp hz
      obtain ⟨has,ga⟩ := good.mp ha
      obtain ⟨hbt,gb⟩ := good.mp hb
      refine good.mpr ⟨union_subset_union has hbt, ?_⟩
      intro x hx y hy d
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · exact ga _ hx _ hy d
      · exact ((h _ (has hx) _ (hbt hy)).1 d).elim
      · exact ((h _ (has hy) _ (hbt hx)).2 d).elim
      · exact gb _ hx _ hy d
    · intro a ha b hb e
      exact (recov a ha).symm.trans
        ((congrArg (fun u => (u ∩ s, u ∩ t)) e).trans (recov b hb))
  rw [card_product] at hcard
  unfold w
  rw [← Real.log_mul (pos s).ne' (pos t).ne']
  exact Real.log_le_log (mul_pos (pos s) (pos t)) (by exact_mod_cast hcard)

private lemma scale (s : Finset ℕ) {b : ℕ} (hb : 0 < b) :
    w (s.image (b * ·)) = w s := by
  have inj : Function.Injective (b * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hb h
  suffices (antichains s).card = (antichains (s.image (b * ·))).card by rw [w,w,this]
  apply card_bij (fun a _ => a.image (b * ·))
  · intro a ha
    refine good.mpr ⟨image_mono _ (good.mp ha).1, ?_⟩
    intro x hx y hy d
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [(good.mp ha).2 i hi j hj ((Nat.mul_dvd_mul_iff_left hb).mp d)]
  · exact fun _ _ _ _ e => (Finset.image_injective inj) e
  · intro t ht
    refine ⟨s.filter fun i => b * i ∈ t, good.mpr ⟨filter_subset _ _, ?_⟩, ?_⟩
    · intro i hi j hj d
      exact inj ((good.mp ht).2 _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
        (mul_dvd_mul_left b d))
    · ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ((good.mp ht).1 hx)
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi,hx⟩, rfl⟩


private lemma empty_w : w ∅ = 0 := by
  have he : antichains ∅ = {∅} := by ext; simp [good]; rintro rfl; simp
  simp [w, he]

private lemma sum_upper (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    w (s.biUnion f) ≤ ∑ i ∈ s, w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [empty_w]
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (split_le _ _).trans (add_le_add le_rfl ih)

private lemma sum_lower (s : Finset ℕ) (f : ℕ → Finset ℕ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, ¬ x ∣ y) :
    ∑ i ∈ s, w (f i) ≤ w (s.biUnion f) := by
  induction s using Finset.induction_on with
  | empty => simp [empty_w]
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    refine (add_le_add le_rfl (ih (fun u hu v hv =>
      sep u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)))).trans (join_le ?_)
    intro x hx y hy
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    have ne : i ≠ j := by rintro rfl; contradiction
    exact ⟨sep i (mem_insert_self ..) j (mem_insert_of_mem hj) ne x hx y hy,
      sep j (mem_insert_of_mem hj) i (mem_insert_self ..) ne.symm y hy x hx⟩

/- Split each number into a base coprime to k! and a smooth multiplier. -/
private def bases (m n : ℕ) := (Icc 1 n).filter m.Coprime
private def block (k n b : ℕ) :=
  (Nat.smoothNumbersUpTo (n / b) (k+1)).image (b * ·)

private lemma factor (k x : ℕ) (hx : 0 < x) :
    ∃ b a, (Nat.factorial k).Coprime b ∧ a ∈ Nat.smoothNumbers (k+1) ∧ x = b * a := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hc : (Nat.factorial k).Coprime x
    · exact ⟨x,1,hc,Nat.mem_smoothNumbers'.mpr (by
        intro p hp hd
        exact (hp.not_dvd_one hd).elim), (mul_one x).symm⟩
    have ex : ∃ p, Nat.Prime p ∧ p ∣ Nat.factorial k ∧ p ∣ x := by
      by_contra! h
      exact hc (Nat.coprime_of_dvd h)
    obtain ⟨p,hp,hd,y,rfl⟩ := ex
    have hy : 0 < y := Nat.pos_of_mul_pos_left hx
    obtain ⟨b,a,hb,ha,he⟩ := ih y (by nlinarith [hp.one_lt]) hy
    refine ⟨b,p*a,hb,Nat.mul_mem_smoothNumbers
      (Nat.mem_smoothNumbers_of_lt hp.pos (Nat.lt_succ_of_le (hp.dvd_factorial.mp hd))) ha, ?_⟩
    rw [he, mul_left_comm]

private lemma base_dvd {k b a : ℕ} (hb : (Nat.factorial k).Coprime b)
    (ha : a ∈ Nat.smoothNumbers (k+1)) {c : ℕ} (hd : b ∣ c * a) : b ∣ c := by
  apply Nat.Coprime.dvd_of_dvd_mul_right _ hd
  apply Nat.coprime_of_dvd
  intro p hp hpb hpa
  have hpk := hp.dvd_factorial.mpr (Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp ha p hp hpa))
  exact hp.not_dvd_one (by simpa [hb.gcd_eq_one] using Nat.dvd_gcd hpk hpb)

private lemma base_info {k n b : ℕ} (hb : b ∈ bases (Nat.factorial k) n) :
    0 < b ∧ (Nat.factorial k).Coprime b :=
  ⟨(mem_Icc.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩

private lemma block_info {k n b x : ℕ} (hb : b ∈ bases (Nat.factorial k) n)
    (hx : x ∈ block k n b) :
    x ∈ Icc 1 n ∧ b ∣ x ∧ ∃ a ∈ Nat.smoothNumbers (k+1), x = b * a := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨hle,hs⟩ := Nat.mem_smoothNumbersUpTo.mp ha
  have h := (base_info hb).1
  exact ⟨mem_Icc.mpr ⟨Nat.mul_pos h (Nat.pos_of_ne_zero hs.1),
    by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h).mp hle⟩,
    dvd_mul_right _ _, a, hs, rfl⟩

private lemma cover (k n : ℕ) :
    (bases (Nat.factorial k) n).biUnion (block k n) = Icc 1 n := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
    exact (block_info hb hx).1
  · intro hx
    obtain ⟨hx,hn⟩ := mem_Icc.mp hx
    obtain ⟨b,a,hb,ha,rfl⟩ := factor k x hx
    have h : 0 < b := Nat.pos_of_mul_pos_right hx
    refine mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨h,
      (Nat.le_of_dvd hx (dvd_mul_right b a)).trans hn⟩,hb⟩, ?_⟩
    exact mem_image.mpr ⟨a, Nat.mem_smoothNumbersUpTo.mpr
      ⟨(Nat.le_div_iff_mul_le h).mpr (by rwa [mul_comm]), ha⟩, rfl⟩

private lemma unique_base {k n b c x y q : ℕ}
    (hb : b ∈ bases (Nat.factorial k) n) (hc : c ∈ bases (Nat.factorial k) n)
    (hx : x ∈ block k n b) (hy : y ∈ block k n c)
    (hq : q ∈ Nat.smoothNumbers (k+1)) (e : y = x * q) : b = c := by
  obtain ⟨_,dx,a,ha,ex⟩ := block_info hb hx
  obtain ⟨_,dy,d,hd,ey⟩ := block_info hc hy
  apply Nat.dvd_antisymm
  · exact base_dvd (base_info hb).2 hd (by rw [← ey,e]; exact dvd_mul_of_dvd_left dx _)
  · apply base_dvd (base_info hc).2 (Nat.mul_mem_smoothNumbers ha hq)
    rwa [← mul_assoc, ← ex, ← e]


private def total (k n : ℕ) : ℝ :=
  ∑ b ∈ bases (Nat.factorial k) n, smoothLog k (n / b)

/- Dropping the first floor(n/k) integers eliminates every divisibility
relation between different bases. Each deleted integer costs at most log 2. -/
private lemma sandwich (k n : ℕ) (hk : 0 < k) :
    Real.log (p n) ≤ total k n ∧ total k n ≤ Real.log (p n) + ↑(n / k) * Real.log 2 := by
  let s := bases (Nat.factorial k) n
  let lo := fun b => (block k n b).filter (fun x => x ≤ n / k)
  let hi := fun b => (block k n b).filter (fun x => ¬ x ≤ n / k)
  have ht : total k n = ∑ b ∈ s, w (block k n b) := by
    apply sum_congr rfl
    intro b hb
    exact (scale _ (base_info hb).1).symm
  rw [ht]
  change w (Icc 1 n) ≤ _ ∧ _ ≤ w (Icc 1 n) + _
  constructor
  · simpa only [s, cover] using sum_upper s (block k n)
  have hdis : (s : Set ℕ).PairwiseDisjoint lo := by
    intro b hb c hc hne
    apply disjoint_left.mpr
    intro x hx hy
    apply hne
    exact unique_base hb hc (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (Nat.mem_smoothNumbers_of_lt (by decide : 0 < 1) (by omega)) (mul_one x).symm
  have hcard : ∑ b ∈ s, (lo b).card ≤ n / k := by
    rw [← card_biUnion hdis]
    have hsub : s.biUnion lo ⊆ Icc 1 (n / k) := by
      apply biUnion_subset.mpr
      intro b hb x hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (block_info hb hx).1).1,hl⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have high : ∑ b ∈ s, w (hi b) ≤ w (Icc 1 n) := by
    refine (sum_lower s hi ?_).trans (mono (biUnion_subset.mpr ?_))
    · intro b hb c hc hne x hx y hy hd
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      obtain ⟨hy,_⟩ := mem_filter.mp hy
      obtain ⟨q,rfl⟩ := hd
      obtain ⟨hp,hn⟩ := mem_Icc.mp (block_info hc hy).1
      have hlt : q < k := lt_of_mul_lt_mul_left
        (hn.trans_lt ((Nat.div_lt_iff_lt_mul hk).mp (lt_of_not_ge hl))) (Nat.zero_le x)
      exact hne (unique_base hb hc hx hy
        (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_mul_pos_left hp) (by omega)) rfl)
    · intro b hb x hx
      exact (block_info hb (mem_filter.mp hx).1).1
  calc
    _ ≤ ∑ b ∈ s, (w (hi b) + ↑(lo b).card * Real.log 2) := by
      apply sum_le_sum
      intro b _
      have e : lo b ∪ hi b = block k n b := filter_union_filter_not_eq _ _
      exact (congrArg w e.symm).le.trans ((split_le _ _).trans
        (by rw [add_comm]; exact add_le_add le_rfl (crude _)))
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum]
      exact add_le_add high (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (Real.log_nonneg (by norm_num)))

private lemma base_bounds (m n : ℕ) (hm : 0 < m) :
    m.totient * (n / m) ≤ (bases m n).card ∧
    (bases m n).card ≤ m.totient * (n / m + 1) := by
  have e : Icc 1 n = Ico 1 (1+n) := by ext; simp; omega
  unfold bases
  rw [e]
  refine ⟨?_, Nat.Ico_filter_coprime_le 1 n hm.ne'⟩
  have exactBlocks : ∀ j : ℕ, ((Ico 1 (1+j*m)).filter m.Coprime).card = m.totient * j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← add_assoc,
        ← Ico_union_Ico_eq_Ico (by omega : 1 ≤ 1+j*m) (by omega : 1+j*m ≤ 1+j*m+m),
        filter_union, card_union_of_disjoint, ih, Nat.filter_coprime_Ico_eq_totient, Nat.mul_succ]
      exact (Ico_disjoint_Ico_consecutive ..).mono (filter_subset _ _) (filter_subset _ _)
  rw [← exactBlocks]
  exact card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl
    (Nat.add_le_add_left (Nat.div_mul_le_self n m) 1)))


private lemma density (m a : ℕ) (hm : 0 < m) (ha : 0 < a) :
    Tendsto (fun n : ℕ => ((bases m (n/a)).card : ℝ) / n)
      atTop (𝓝 ((m.totient : ℝ) / (m * (a : ℝ)))) := by
  let r := (m.totient : ℝ) / (m * (a : ℝ))
  have ht := tendsto_const_div_atTop_nhds_zero_nat (m.totient : ℝ)
  have bounds : ∀ᶠ n : ℕ in atTop,
      r - (m.totient : ℝ) / n ≤ ((bases m (n/a)).card : ℝ) / n ∧
      ((bases m (n/a)).card : ℝ) / n ≤ r + (m.totient : ℝ) / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hl,hu⟩ := base_bounds m (n/a) hm
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm a m] at hl hu
    have hd : 0 < (m : ℝ) * a := by positivity
    have h₁ : (n : ℝ) / (m * (a : ℝ)) - 1 ≤ ↑(n / (m*a)) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := n) (Nat.mul_pos hm ha)).le
    have h₂ : (↑(n / (m*a)) : ℝ) ≤ (n : ℝ) / (m * (a : ℝ)) := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := n) (n := m*a))
    have hn' : 0 < (n : ℝ) := by positivity
    constructor
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
      have hh : (m.totient : ℝ) * ↑(n / (m*a)) ≤ (bases m (n/a)).card := by
        exact_mod_cast hl
      unfold r
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m.totient)]
    · rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hn']
      have hh : ((bases m (n/a)).card : ℝ) ≤ m.totient * (↑(n / (m*a)) + (1 : ℝ)) := by
        exact_mod_cast hu
      unfold r
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) m.totient)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => r - (m.totient : ℝ) / n) atTop (𝓝 r) by
      simpa using (tendsto_const_nhds (x := r)).sub ht)
    (show Tendsto (fun n : ℕ => r + (m.totient : ℝ) / n) atTop (𝓝 r) by
      simpa using (tendsto_const_nhds (x := r)).add ht)
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

private def delta (k a : ℕ) := smoothLog k a - smoothLog k (a-1)

private lemma delta_bounds (k a : ℕ) : 0 ≤ delta k a ∧ delta k a ≤ Real.log 2 := by
  let s := Nat.smoothNumbersUpTo (a-1) (k+1)
  let t := Nat.smoothNumbersUpTo a (k+1)
  have hst : s ⊆ t := by
    intro i hi
    rw [Nat.mem_smoothNumbersUpTo] at hi ⊢
    exact ⟨by omega,hi.2⟩
  have hts : t ⊆ s ∪ {a} := by
    intro i hi
    rw [Nat.mem_smoothNumbersUpTo] at hi
    rw [mem_union, mem_singleton, Nat.mem_smoothNumbersUpTo]
    by_cases h : i = a
    · exact Or.inr h
    · exact Or.inl ⟨by omega,hi.2⟩
  change 0 ≤ w t - w s ∧ w t - w s ≤ _
  refine ⟨sub_nonneg.mpr (mono hst), ?_⟩
  have h1 : w {a} ≤ Real.log 2 := by simpa using crude {a}
  linarith [mono hts, split_le s {a}]

private lemma telescope (k m : ℕ) :
    ∑ a ∈ Nat.smoothNumbersUpTo m (k+1), delta k a = smoothLog k m := by
  induction m with
  | zero =>
    have he : Nat.smoothNumbersUpTo 0 (k+1) = ∅ := by
      ext x
      simp only [Nat.mem_smoothNumbersUpTo, notMem_empty, iff_false]
      exact fun h => h.2.1 (by omega)
    change _ = w _
    rw [he, sum_empty, empty_w]
  | succ m ih =>
    by_cases h : m+1 ∈ Nat.smoothNumbers (k+1)
    · have he : Nat.smoothNumbersUpTo (m+1) (k+1) =
          insert (m+1) (Nat.smoothNumbersUpTo m (k+1)) := by
        ext x
        simp only [mem_insert, Nat.mem_smoothNumbersUpTo]
        by_cases e : x = m+1
        · simp [e,h]
        · simp [e, show x ≤ m+1 ↔ x ≤ m by omega]
      rw [he, sum_insert (by simp [Nat.mem_smoothNumbersUpTo]), ih]
      simp [delta]
    · have he : Nat.smoothNumbersUpTo (m+1) (k+1) = Nat.smoothNumbersUpTo m (k+1) := by
        ext x
        simp only [Nat.mem_smoothNumbersUpTo]
        by_cases e : x = m+1
        · simp [e,h]
        · rw [show x ≤ m+1 ↔ x ≤ m by omega]
      unfold smoothLog at ih ⊢
      rwa [he]

private lemma exchange (k n : ℕ) :
    total k n = ∑ a ∈ Nat.smoothNumbersUpTo n (k+1),
      delta k a * (bases (Nat.factorial k) (n/a)).card := by
  let m := Nat.factorial k
  let s := Nat.smoothNumbersUpTo n (k+1)
  calc
    _ = ∑ b ∈ bases m n, ∑ a ∈ s, if a*b ≤ n then delta k a else 0 := by
      apply sum_congr rfl
      intro b hb
      have hp := (base_info hb).1
      have e : s.filter (fun a => a*b ≤ n) = Nat.smoothNumbersUpTo (n/b) (k+1) := by
        ext a
        simp only [s, mem_filter, Nat.mem_smoothNumbersUpTo, ← Nat.le_div_iff_mul_le hp]
        have := Nat.div_le_self n b
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans this,h.2⟩,h.1⟩⟩
      rw [← sum_filter, e, telescope]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      have hp := Nat.pos_of_ne_zero (Nat.mem_smoothNumbersUpTo.mp ha).2.1
      have e : (bases m n).filter (fun b => a*b ≤ n) = bases m (n/a) := by
        ext b
        simp only [bases, mem_filter, mem_Icc, Nat.mul_comm a b, ← Nat.le_div_iff_mul_le hp]
        have := Nat.div_le_self n a
        constructor
        · exact fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩
        · exact fun h => ⟨⟨⟨h.1.1,h.1.2.trans this⟩,h.2⟩,h.1.2⟩
      rw [← sum_filter, e, sum_const, nsmul_eq_mul, mul_comm]

private def term (k n : ℕ) (a : ℕ) :=
  delta k a * (((bases (Nat.factorial k) (n/a)).card : ℝ) / n)

private lemma series (k n : ℕ) :
    total k n / n = ∑' a : Nat.smoothNumbers (k+1), term k n a.val := by
  rw [tsum_eq_sum (s := (range (n+1)).subtype (· ∈ Nat.smoothNumbers (k+1))) ?_]
  · rw [sum_subtype_eq_sum_filter (term k n), exchange, sum_div]
    apply sum_congr rfl
    intro a _
    exact mul_div_assoc ..
  · intro a ha
    have h : n < a.val := by
      simp only [Finset.mem_subtype, mem_range] at ha
      omega
    simp [term, Nat.div_eq_of_lt h, bases]

/- The restricted Euler product supplies a summable majorant even at exponent one. -/
private lemma reciprocal (k : ℕ) :
    Summable (fun a : Nat.smoothNumbers (k+1) => (a.val : ℝ)⁻¹) := by
  let f : ℕ →* ℝ := {
    toFun := fun x => (x : ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intros; simp [mul_comm] }
  have h : ∀ {p : ℕ}, Nat.Prime p → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    h (k+1)).1
  change Summable (fun a : Nat.smoothNumbers (k+1) => ‖(a.val : ℝ)⁻¹‖) at hs
  simpa using hs

private lemma ratio_bound {n a : ℕ} (hn : 0 < n) :
    (↑(n/a) : ℝ) / n ≤ (a : ℝ)⁻¹ := by
  refine (div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg n)).trans ?_
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_mul_inv (n : ℝ) (a : ℝ), mul_comm, mul_div_cancel_right₀ _ hn']

private lemma converges (k : ℕ) :
    Tendsto (fun n : ℕ => total k n / n) atTop (𝓝 (rate k)) := by
  simp_rw [series]
  unfold rate
  apply tendsto_tsum_of_dominated_convergence ((reciprocal k).mul_left (Real.log 2))
  · intro a
    exact (density _ _ (Nat.factorial_pos k) (Nat.pos_of_ne_zero a.property.1)).const_mul
      (delta k a.val)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    intro a
    have hc : (bases (Nat.factorial k) (n/a.val)).card ≤ n/a.val := by
      unfold bases
      simpa [Nat.card_Icc] using card_le_card
        (filter_subset (Nat.factorial k).Coprime (Icc 1 (n/a.val)))
    obtain ⟨hl,hu⟩ := delta_bounds k a.val
    unfold term
    rw [Real.norm_of_nonneg (mul_nonneg hl (by positivity))]
    exact mul_le_mul hu ((div_le_div_of_nonneg_right (by exact_mod_cast hc)
      (Nat.cast_nonneg n)).trans (ratio_bound (a := a.val) hn))
      (by positivity) (Real.log_nonneg (by norm_num))

private def growth (n : ℕ) := Real.log (p n) / n

private lemma compare_rates (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, growth n ≤ total k n / n ∧
      total k n / n ≤ growth n + Real.log 2 / k := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨hl,hu⟩ := sandwich k n hk
  refine ⟨div_le_div_of_nonneg_right hl (Nat.cast_nonneg _),
    (div_le_div_of_nonneg_right hu (Nat.cast_nonneg n)).trans ?_⟩
  rw [add_div, mul_comm _ (Real.log 2), mul_div_assoc, div_eq_mul_inv (Real.log 2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ratio_bound (a := k) hn)
    (Real.log_nonneg (by norm_num)))

private lemma growth_cauchy : CauchySeq growth := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k,hk,hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).eventually
      (gt_mem_nhds (show 0 < ε / 2 by linarith)))).exists
  have hclose := (converges k).eventually (Metric.ball_mem_nhds (rate k)
    (show 0 < ε / 4 by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((compare_rates k hk).and hclose)
  refine ⟨N, fun m hm n hn => ?_⟩
  obtain ⟨⟨hm₁,hm₂⟩,hm₃⟩ := hN m hm
  obtain ⟨⟨hn₁,hn₂⟩,hn₃⟩ := hN n hn
  rw [Real.dist_eq, abs_lt] at hm₃ hn₃
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end
end OMA.S_mo_84207_c2

open OMA.S_mo_84207_c2

theorem OMA.solution : type_of% @OMA.S_mo_84207_c2.main := by
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete growth_cauchy
  refine ⟨c,hc,?_⟩
  intro k hk
  have h := compare_rates k hk
  exact ⟨le_of_tendsto_of_tendsto hc (converges k) (h.mono fun _ hx => hx.1),
    le_of_tendsto_of_tendsto (converges k) (hc.add_const (Real.log 2 / k))
      (h.mono fun _ hx => hx.2)⟩
