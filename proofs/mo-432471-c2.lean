import OMAStatements.S_mo_432471_c2

open Finset Filter OMA.S_mo_432471_c2

namespace TopInformation

noncomputable def total (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, p i * info p i

noncomputable def avg (p : ℕ → ℝ) (k : ℕ) : ℝ := total p k / mass p k

noncomputable def gap (p : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  p i * max (t - info p i) 0

variable {p : ℕ → ℝ} {k : ℕ}

lemma first_pos (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) :
    0 < p 0 := by
  by_contra! h
  have hz : p = fun _ => 0 := funext fun i =>
    le_antisymm ((hp (Nat.zero_le i)).trans h) (hn i)
  have := hs.tsum_eq
  simp [hz] at this

lemma mass_bounds (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hk : 0 < k) : mass p k ∈ Set.Ioc (0 : ℝ) 1 := by
  constructor
  · exact sum_pos' (fun i _ => hn i) ⟨0, mem_range.mpr hk, first_pos hp hn hs⟩
  · exact (hs.summable.sum_le_tsum (range k) (fun i _ => hn i)).trans_eq hs.tsum_eq

lemma info_nonneg (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (i : ℕ) :
    0 ≤ info p i :=
  neg_nonneg.mpr (Real.log_nonpos (hn i)
    ((hs.summable.le_tsum i (fun j _ => hn j)).trans_eq hs.tsum_eq))

lemma gap_summable (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (t : ℝ) :
    Summable (gap p t) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hn i) (le_max_right _ _))
    (fun i => mul_le_mul_of_nonneg_left ?_ (hn i)) (hs.mul_right (max t 0)).summable
  exact max_le_max (sub_le_self _ (info_nonneg hn hs i)) le_rfl

lemma score_le (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) (hm : 0 < mass p k)
    (t : ℝ) : tailScore p (info p) (mass p k) t ≤ avg p k := by
  have h : mass p k * t - total p k ≤ ∑' i, gap p t i := by
    refine le_trans ?_ ((gap_summable hn hs t).sum_le_tsum (range k)
      (fun i _ => mul_nonneg (hn i) (le_max_right _ _)))
    unfold mass total
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hn i)
  change t - (∑' i, gap p t i) / mass p k ≤ total p k / mass p k
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm, mul_comm]
  linarith

/- 取前 k 项中最后一个正原子。即使 k 已经超过支撑大小，阈值也总是有限的。 -/
lemma threshold (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hk : 0 < k) :
    ∃ t : ℝ, (∃ j < k, 0 < p j ∧ info p j = t) ∧
      (∀ i < k, 0 < p i → info p i ≤ t) ∧
      (∀ i ≥ k, 0 < p i → t ≤ info p i) := by
  let s := (range k).filter (fun i => 0 < p i)
  have hne : s.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hk, first_pos hp hn hs⟩⟩
  let j := s.max' hne
  obtain ⟨hjk, hj⟩ := mem_filter.mp (show j ∈ s from max'_mem s hne)
  refine ⟨info p j, ⟨j, mem_range.mp hjk, hj, rfl⟩, ?_, ?_⟩
  · intro i hi hpi
    have hij : i ≤ j := le_max' s i (mem_filter.mpr ⟨mem_range.mpr hi, hpi⟩)
    exact neg_le_neg (Real.log_le_log hj (hp hij))
  · intro i hi hpi
    exact neg_le_neg (Real.log_le_log hpi (hp ((mem_range.mp hjk).le.trans hi)))

lemma gap_eq (hn : ∀ i, 0 ≤ p i) {t : ℝ}
    (hl : ∀ i < k, 0 < p i → info p i ≤ t)
    (hu : ∀ i ≥ k, 0 < p i → t ≤ info p i) :
    HasSum (gap p t) (mass p k * t - total p k) := by
  have hsum : mass p k * t - total p k = ∑ i ∈ range k, gap p t i := by
    unfold mass total
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    unfold gap
    rcases (hn i).eq_or_lt with h | h
    · simp [← h]
    · rw [max_eq_left (sub_nonneg.mpr (hl i (mem_range.mp hi) h)), mul_sub]
  rw [hsum]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  unfold gap
  rcases (hn i).eq_or_lt with h | h
  · simp [← h]
  · rw [max_eq_right (sub_nonpos.mpr (hu i (le_of_not_gt (mt mem_range.mpr hi)) h)), mul_zero]

/- 严格低于阈值的总质量小于 α，算入整个并列组后至少为 α。
   在并列组上统一随机化，恰好留下 α 的质量。 -/
lemma retain_mass (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) {t : ℝ}
    (hj : ∃ j < k, 0 < p j ∧ info p j = t)
    (hl : ∀ i < k, 0 < p i → info p i ≤ t)
    (hu : ∀ i ≥ k, 0 < p i → t ≤ info p i) :
    ∃ r ∈ Set.Ioc (0 : ℝ) 1, HasSum (retained p (info p) t r) (mass p k) := by
  let low := fun i => if info p i < t then p i else 0
  let atom := fun i => if info p i = t then p i else 0
  let a := ∑ i ∈ range k, low i
  let b := ∑' i, atom i
  have hlow : HasSum low a := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rcases (hn i).eq_or_lt with h | h
    · simp [low, ← h]
    · exact if_neg (not_lt.mpr (hu i (le_of_not_gt (mt mem_range.mpr hi)) h))
  have ha : a < mass p k := by
    apply sum_lt_sum
    · intro i _
      unfold low
      split <;> first | exact le_rfl | exact hn i
    · obtain ⟨j, hjk, hpj, he⟩ := hj
      exact ⟨j, mem_range.mpr hjk, by simpa [low, he] using hpj⟩
  have hatom : HasSum atom b := by
    have hab : Summable atom := by
      refine Summable.of_nonneg_of_le ?_ ?_ hs.summable
      · intro i
        unfold atom
        split <;> first | exact le_rfl | exact hn i
      · intro i
        unfold atom
        split <;> first | exact le_rfl | exact hn i
    exact hab.hasSum
  have hab : mass p k ≤ a + b := by
    have h := (hlow.add hatom).summable.sum_le_tsum (range k) (by
      intro i _
      change 0 ≤ low i + atom i
      unfold low atom
      apply add_nonneg <;> split <;> first | exact le_rfl | exact hn i)
    rw [(hlow.add hatom).tsum_eq] at h
    refine le_trans (sum_le_sum ?_) h
    intro i hi
    change p i ≤ low i + atom i
    rcases (hn i).eq_or_lt with h0 | h0
    · simp [low, atom, ← h0]
    rcases (hl i (mem_range.mp hi) h0).eq_or_lt with he | he
    · simp [low, atom, he]
    · simp [low, atom, he, he.ne]
  have hb : 0 < b := by linarith
  let r := (mass p k - a) / b
  refine ⟨r, ⟨div_pos (sub_pos.mpr ha) hb, (div_le_iff₀ hb).mpr (by linarith)⟩, ?_⟩
  have he : a + r * b = mass p k := by
    dsimp [r]
    rw [div_mul_cancel₀ _ hb.ne']
    ring
  have h := hlow.add (hatom.mul_left r)
  rw [he] at h
  apply h.congr_fun
  intro i
  change retained p (info p) t r i = low i + r * atom i
  by_cases hi : info p i < t
  · simp [retained, low, atom, hi, hi.ne]
  · simp [retained, low, atom, hi, mul_ite]

lemma representations (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hk : 0 < k) :
    IsGreatest (Set.range (tailScore p (info p) (mass p k))) (avg p k) ∧
    IsCutoffExpectation p (info p) (1 - mass p k) (mass p k * avg p k) := by
  have hm := (mass_bounds hp hn hs hk).1
  obtain ⟨t, hj, hl, hu⟩ := threshold hp hn hs hk
  have hg := gap_eq hn hl hu
  constructor
  · constructor
    · refine ⟨t, ?_⟩
      change t - (∑' i, gap p t i) / mass p k = total p k / mass p k
      rw [hg.tsum_eq, sub_div, mul_div_cancel_left₀ _ hm.ne']
      ring
    · rintro _ ⟨s, rfl⟩
      exact score_le hn hs hm s
  · obtain ⟨r, hr, hw⟩ := retain_mass hn hs hj hl hu
    refine ⟨t, r, hr, by simpa using hw, ?_⟩
    have h := (hw.mul_right t).sub hg
    rw [sub_sub_cancel] at h
    unfold avg
    rw [mul_div_cancel₀ _ hm.ne']
    apply h.congr_fun
    intro i
    change retained p (info p) t r i * info p i =
      retained p (info p) t r i * t - gap p t i
    rcases lt_trichotomy (info p i) t with hi | hi | hi
    · simp only [retained, if_pos hi, gap, max_eq_left (sub_nonneg.mpr hi.le)]
      ring
    · simp [gap, hi]
    · simp [retained, hi.not_gt, hi.ne', gap, max_eq_right (sub_nonpos.mpr hi.le)]

lemma monotone_avg (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1) :
    MonotoneOn (avg p) (Set.Ici 1) := by
  intro k hk l hl hkl
  have hk' : 0 < k := hk
  have hl' : 0 < l := hl
  have hmk := (mass_bounds hp hn hs hk').1
  have hml := (mass_bounds hp hn hs hl').1
  have hmass : mass p k ≤ mass p l :=
    sum_le_sum_of_subset_of_nonneg (range_mono hkl) (fun i _ _ => hn i)
  obtain ⟨t, ht⟩ := (representations hp hn hs hk').1.1
  rw [← ht]
  refine le_trans ?_ (score_le hn hs hml t)
  unfold tailScore
  exact sub_le_sub_left (div_le_div_of_nonneg_left
    (tsum_nonneg (fun i => mul_nonneg (hn i) (le_max_right _ _))) hmk hmass) _

lemma finite_end (hs : HasSum p 1) (hz : ∀ i ≥ k, p i = 0) :
    avg p k = ∑' i, p i * info p i := by
  have hm : HasSum p (mass p k) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => hz i (le_of_not_gt (mt mem_range.mpr hi)))
  have ht : HasSum (fun i => p i * info p i) (total p k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [hz i (le_of_not_gt (mt mem_range.mpr hi)), zero_mul]
  rw [avg, hm.unique hs, div_one, ht.tsum_eq]

lemma infinite_end (hp : Antitone p) (hn : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hd : ¬ Summable (fun i => p i * info p i)) : Tendsto (avg p) atTop atTop := by
  have hnn : ∀ i, 0 ≤ p i * info p i := fun i => mul_nonneg (hn i) (info_nonneg hn hs i)
  have ht : Tendsto (total p) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hd
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨hm, hm'⟩ := mass_bounds hp hn hs (show 0 < k from hk)
  have ht' : 0 ≤ total p k := sum_nonneg (fun i _ => hnn i)
  exact (le_div_iff₀ hm).mpr (mul_le_of_le_one_right ht' hm')

end TopInformation

open TopInformation

theorem OMA.solution : type_of% @OMA.S_mo_432471_c2.main := by
  refine ⟨avg, ?_⟩
  intro p hp hn hs
  refine ⟨?_, monotone_avg hp hn hs, ?_, ?_, ?_, infinite_end hp hn hs⟩
  · intro k hk
    obtain ⟨hm, hc⟩ := representations hp hn hs hk
    refine ⟨mass_bounds hp hn hs hk, hm, hc, rfl, ?_⟩
    intro q he
    have hm' : mass p k = mass q k := sum_congr rfl (fun i hi => he i (mem_range.mp hi))
    have ht : total p k = total q k := by
      apply sum_congr rfl
      intro i hi
      simp only [info, he i (mem_range.mp hi)]
    rw [avg, avg, ht, hm']
  · have h0 := first_pos hp hn hs
    change avg p 1 = info p 0
    simp only [avg, total, mass, sum_range_one, mul_div_cancel_left₀ _ h0.ne']
  · intro n hz
    exact finite_end hs hz
  · intro h hh
    have ht := hh.tendsto_sum_nat.div hs.tendsto_sum_nat one_ne_zero
    rw [div_one] at ht
    exact ht
