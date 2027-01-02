import OMAStatements.S_mo_432471_c2

open Finset Filter OMA.S_mo_432471_c2

noncomputable def avg (p : ℕ → ℝ) (k : ℕ) : ℝ := (∑ i ∈ range k, p i * info p i) / mass p k

noncomputable def gap (p : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  p i * max (t - info p i) 0

variable {p : ℕ → ℝ} {k : ℕ}

lemma first_pos (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) :
    0 < p 0 :=
  (hn 0).lt_of_ne fun h => one_ne_zero <| hs.unique <| hasSum_zero.congr_fun fun i =>
    le_antisymm ((hp i.zero_le).trans h.ge) (hn i)

lemma mass_bounds (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hk : 0 < k) : mass p k ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨sum_pos' (fun i _ => hn i) ⟨0, mem_range.2 hk, first_pos hp hn hs⟩,
    sum_le_hasSum _ (fun i _ => hn i) hs⟩

lemma info_nonneg (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (i : ℕ) : 0 ≤ info p i :=
  neg_nonneg.2 (Real.log_nonpos (hn i) (le_hasSum hs i fun j _ => hn j))

lemma gap_nonneg (hn : ∀ i, 0 ≤ p i) (t : ℝ) (i : ℕ) : 0 ≤ gap p t i :=
  mul_nonneg (hn i) (le_max_right _ _)

lemma score_le (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (hm : 0 < mass p k)
    (t : ℝ) : tailScore p (info p) (mass p k) t ≤ avg p k := by
  have hg : Summable (gap p t) :=
    (hs.summable.mul_right (max t 0)).of_nonneg_of_le (gap_nonneg hn t) fun i =>
      mul_le_mul_of_nonneg_left (max_le_max (sub_le_self _ (info_nonneg hn hs i)) le_rfl) (hn i)
  have h := (sum_le_sum (s := range k) fun i _ => mul_le_mul_of_nonneg_left
    (le_max_left (t - info p i) 0) (hn i)).trans (hg.sum_le_tsum _ fun i _ => gap_nonneg hn t i)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
  change t - (∑' i, gap p t i) / mass p k ≤ _
  rw [sub_le_iff_le_add, avg, ← add_div, le_div_iff₀ hm]
  unfold mass gap
  linarith

lemma gap_eq (hn : ∀ i, 0 ≤ p i) {t : ℝ}
    (hl : ∀ i < k, 0 < p i → info p i ≤ t)
    (hu : ∀ i ≥ k, 0 < p i → t ≤ info p i) :
    HasSum (gap p t) (mass p k * t - ∑ i ∈ range k, p i * info p i) := by
  have h : ∀ i, gap p t i = if i ∈ range k then p i * t - p i * info p i else 0 := fun i => by
    unfold gap
    rcases (hn i).eq_or_lt with h | h
    · simp [← h]
    split_ifs with hi
    · rw [max_eq_left (sub_nonneg.2 (hl i (mem_range.1 hi) h)), mul_sub]
    · rw [max_eq_right (sub_nonpos.2 (hu i (by simpa using hi) h)), mul_zero]
  rw [funext h, mass, sum_mul, ← sum_sub_distrib, ← sum_extend_by_zero]
  exact hasSum_sum_of_ne_finset_zero fun i hi => if_neg hi

lemma retain_mass (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) {t : ℝ}
    (hj : ∃ j < k, 0 < p j ∧ info p j = t)
    (hl : ∀ i < k, 0 < p i → info p i ≤ t)
    (hu : ∀ i ≥ k, 0 < p i → t ≤ info p i) :
    ∃ r ∈ Set.Ioc (0 : ℝ) 1, HasSum (retained p (info p) t r) (mass p k) := by
  obtain ⟨a, hA⟩ := hs.summable.indicator {i | info p i < t}
  obtain ⟨b, hB⟩ := hs.summable.indicator {i | info p i ≤ t}
  have ha : a < mass p k := by
    rw [hA.unique (hasSum_sum_of_ne_finset_zero (s := range k) fun i hi =>
      Set.indicator_apply_eq_zero.2 fun h => le_antisymm
        (not_lt.1 fun h0 => (hu i (by simpa using hi) h0).not_gt h) (hn i))]
    obtain ⟨j, hjk, hpj, he⟩ := hj
    exact sum_lt_sum (fun i _ => Set.indicator_le_self' (fun _ _ => hn _) _)
      ⟨j, mem_range.2 hjk, by simpa [he] using hpj⟩
  have hb : mass p k ≤ b := by
    refine (sum_le_sum fun i hi => ?_).trans
      (sum_le_hasSum _ (fun i _ => Set.indicator_nonneg (fun _ _ => hn _) _) hB)
    by_cases h : info p i ≤ t
    · simp [h]
    · simpa [h] using not_lt.1 (mt (hl i (mem_range.1 hi)) h)
  have hab : 0 < b - a := by linarith
  refine ⟨(mass p k - a) / (b - a),
    ⟨div_pos (sub_pos.2 ha) hab, (div_le_one hab).2 (by linarith)⟩, ?_⟩
  have h := hA.add ((hB.sub hA).mul_left ((mass p k - a) / (b - a)))
  rw [div_mul_cancel₀ _ hab.ne', add_sub_cancel] at h
  refine h.congr_fun fun i => ?_
  rcases lt_trichotomy (info p i) t with hi | hi | hi
  · simp [retained, hi, hi.le]
  · simp [retained, hi]
  · simp [retained, hi.not_gt, hi.ne', hi.not_ge]

lemma representations (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hk : 0 < k) :
    IsGreatest (Set.range (tailScore p (info p) (mass p k))) (avg p k) ∧
    IsCutoffExpectation p (info p) (1 - mass p k) (mass p k * avg p k) := by
  have hm := (mass_bounds hp hn hs hk).1
  obtain ⟨j, hj, h⟩ := exists_max_image ((range k).filter (0 < p ·)) (info p)
    ⟨0, mem_filter.2 ⟨mem_range.2 hk, first_pos hp hn hs⟩⟩
  simp only [mem_filter, mem_range] at hj h
  set t := info p j
  have hl := fun i (hi : i < k) (hpi : 0 < p i) => h i ⟨hi, hpi⟩
  have hu : ∀ i ≥ k, 0 < p i → t ≤ info p i :=
    fun i hi hpi => neg_le_neg (Real.log_le_log hpi (hp (hj.1.le.trans hi)))
  have hg := gap_eq hn hl hu
  obtain ⟨r, hr, hw⟩ := retain_mass (t := t) hn hs ⟨j, hj.1, hj.2, rfl⟩ hl hu
  refine ⟨⟨⟨t, ?_⟩, fun _ ⟨s, h⟩ => h ▸ score_le hn hs hm s⟩, t, r, hr, by simpa using hw, ?_⟩
  · change t - (∑' i, gap p t i) / mass p k = _
    rw [avg, hg.tsum_eq, sub_div, mul_div_cancel_left₀ _ hm.ne', sub_sub_cancel]
  have h := (hw.mul_right t).sub hg
  rw [sub_sub_cancel] at h
  rw [avg, mul_div_cancel₀ _ hm.ne']
  refine h.congr_fun fun i => ?_
  rcases lt_trichotomy (info p i) t with hi | hi | hi
  · simp only [retained, if_pos hi, gap, max_eq_left (sub_nonneg.2 hi.le)]
    ring
  · simp [gap, hi]
  · simp [retained, hi.not_gt, hi.ne', gap, max_eq_right (sub_nonpos.2 hi.le)]

lemma monotone_avg (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) :
    MonotoneOn (avg p) (Set.Ici 1) := by
  intro k hk l hl hkl
  obtain ⟨t, ht⟩ := (representations hp hn hs hk).1.1
  refine ht ▸ le_trans ?_ (score_le hn hs (mass_bounds hp hn hs hl).1 t)
  exact sub_le_sub_left (div_le_div_of_nonneg_left (tsum_nonneg (gap_nonneg hn t))
    (mass_bounds hp hn hs hk).1
    (sum_le_sum_of_subset_of_nonneg (range_mono hkl) fun i _ _ => hn i)) _

lemma finite_end (hs : HasSum p 1) (hz : ∀ i ≥ k, p i = 0) :
    avg p k = ∑' i, p i * info p i := by
  have h : ∀ i ∉ range k, p i = 0 := fun i hi => hz i (by simpa using hi)
  rw [avg, show mass p k = 1 from (tsum_eq_sum h).symm.trans hs.tsum_eq, div_one]
  exact (tsum_eq_sum fun i hi => by rw [h i hi, zero_mul]).symm

lemma infinite_end (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hd : ¬ Summable (fun i => p i * info p i)) : Tendsto (avg p) atTop atTop := by
  have hnn : ∀ i, 0 ≤ p i * info p i := fun i => mul_nonneg (hn i) (info_nonneg hn hs i)
  refine tendsto_atTop_mono' atTop ?_ ((not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).1 hd)
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨hm, hm'⟩ := mass_bounds hp hn hs hk
  exact le_div_self (sum_nonneg fun i _ => hnn i) hm hm'

theorem OMA.solution : type_of% @OMA.S_mo_432471_c2.main := by
  refine ⟨avg, fun p hp hn hs => ⟨fun k hk => ?_, monotone_avg hp hn hs, ?_,
    fun _ => finite_end hs, fun h hh => ?_, infinite_end hp hn hs⟩⟩
  · obtain ⟨hm, hc⟩ := representations hp hn hs hk
    refine ⟨mass_bounds hp hn hs hk, hm, hc, rfl, fun q he => ?_⟩
    unfold avg mass info
    congr 1 <;> exact sum_congr rfl fun i hi => by rw [he i (mem_range.1 hi)]
  · show avg p 1 = info p 0
    simp [avg, mass, (first_pos hp hn hs).ne']
  · exact div_one h ▸ hh.tendsto_sum_nat.div hs.tendsto_sum_nat one_ne_zero
