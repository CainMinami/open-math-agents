import OMAStatements.S_mo_298209_c2

open MeasureTheory Set Filter Topology
open OMA.S_mo_298209_c2

namespace MO298209

private lemma slope {α : ℝ → ℝ} {t z d : ℝ}
    (hz : responds payoff α t z) (hp : 0 < z) (hl : z < 1)
    (hd : HasDerivAt α d z) : d = max 1 (2 * t) := by
  have hmax : IsLocalMax (fun y => payoff t y - α y) z := by
    filter_upwards [Ioo_mem_nhds hp hl] with y hy
    have h := hz.2 y ⟨hy.1.le, hy.2.le⟩
    simpa only [if_neg hy.1.ne', if_neg hp.ne'] using h
  have hF : HasDerivAt (payoff t) (max 1 (2 * t)) z := by
    have hdF := (((hasDerivAt_id' z).const_mul (max 1 (2 * t))).const_add t)
    rw [mul_one] at hdF
    exact hdF
  have h := hmax.deriv_eq_zero
  rw [(hF.fun_sub hd).deriv] at h
  linarith

private lemma above_zero {α : ℝ → ℝ} {t z : ℝ}
    (hz : responds payoff α t z) (hp : α 1 < max 1 (2 * t)) : 0 < z := by
  apply lt_of_le_of_ne hz.1.1
  intro he
  have h := hz.2 1 ⟨zero_le_one, le_rfl⟩
  rw [← he] at h
  simp [payoff] at h
  exact hp.not_ge (max_le h.1 h.2)

private lemma interior {α : ℝ → ℝ} (ha : control 1 α)
    {z : ℝ} (hp : 0 < z) (hl : z < 1) :
    ∃ d, HasDerivAt α d z ∧ |d| ≤ 1 := by
  obtain ⟨d, hd, hb⟩ := (ha z ⟨hp.le, hl.le⟩).2
  exact ⟨d, hd.hasDerivAt (Icc_mem_nhds hp hl), hb⟩

-- 后半段的收益斜率大于 1，控制的导数上界排除了所有内部响应。
private lemma right {α : ℝ → ℝ} (ha : control 1 α)
    {t z : ℝ} (ht : 1 / 2 < t) (hz : responds payoff α t z) : z = 1 := by
  have hp := above_zero hz (lt_of_le_of_lt (ha 1 ⟨zero_le_one, le_rfl⟩).1.2
    (lt_of_lt_of_le (by linarith : 1 < 2 * t) (le_max_right _ _)))
  by_contra hn
  have hl := lt_of_le_of_ne hz.1.2 hn
  obtain ⟨d, hd, hb⟩ := interior ha hp hl
  linarith [slope hz hp hl hd, (abs_le.mp hb).2, le_max_right (1 : ℝ) (2 * t)]

private lemma left {α : ℝ → ℝ} (ha : control 1 α)
    {A t z : ℝ} (hA : 0 < A) (hA' : A < 1 / 2) (hb : α 1 ≤ 2 * A)
    (ht : t ≤ 1 / 2) (hz : responds payoff α t z) :
    t + (1 - 2 * A) < payoff t z := by
  have hm : max 1 (2 * t) = 1 := max_eq_left (by linarith)
  have hp := above_zero hz (by rw [hm]; linarith)
  rw [payoff, hm, one_mul]
  rcases hz.1.2.eq_or_lt with he | hl
  · linarith
  have hpos : 0 < α z := by
    by_contra! h
    have hmin : IsLocalMin α z := by
      filter_upwards [Icc_mem_nhds hp hl] with y hy
      exact h.trans (ha y hy).1.1
    obtain ⟨d, hd, _⟩ := interior ha hp hl
    linarith [slope hz hp hl hd, hd.deriv, hmin.deriv_eq_zero]
  have h := hz.2 1 ⟨zero_le_one, le_rfl⟩
  simp only [payoff, hm, one_mul, if_neg hp.ne', if_neg one_ne_zero] at h
  linarith

private lemma halves {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable f volume 0 (1 / 2) ∧ IntervalIntegrable f volume (1 / 2) 1 :=
  (IntervalIntegrable.trans_iff (by norm_num [Set.uIcc] :
    (1 / 2 : ℝ) ∈ uIcc 0 1)).mp h

private lemma firstIntegral (c : ℝ) :
    (∫ t in (0 : ℝ)..(1 / 2), t + c) = 1 / 8 + c / 2 := by
  rw [intervalIntegral.integral_add (continuous_id'.intervalIntegrable _ _)
    intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma secondIntegral : (∫ t in (1 / 2 : ℝ)..1, 3 * t) = 9 / 8 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num

private lemma bounds {A v : ℝ} (hA : 0 < A) (hA' : A < 1 / 2)
    (hv : v ∈ costs payoff 1 A) : v ∈ Ioc (7 / 4 - A) (7 / 4) := by
  obtain ⟨α, x, ha, hx, hi, hb, hj, rfl⟩ := hv
  have hr : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, x t = 1 :=
    fun t ht => right ha ht.1 (hx t ⟨by linarith [ht.1], ht.2.le⟩)
  obtain ⟨hi₁, hi₂⟩ := halves hi
  have hp : α 1 ≤ 2 * A := by
    have h0 : (∫ _t in (0 : ℝ)..(1 / 2), (0 : ℝ)) ≤ ∫ t in (0 : ℝ)..(1 / 2), α (x t) := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hi₁
      intro t ht
      exact (ha _ (hx t ⟨ht.1, by linarith [ht.2]⟩).1).1.1
    have he : (∫ t in (1 / 2 : ℝ)..1, α (x t)) = ∫ _t in (1 / 2 : ℝ)..1, α 1 :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        (fun t ht => congrArg α (hr t ht))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, he,
      intervalIntegral.integral_const, smul_eq_mul] at hb
    rw [intervalIntegral.integral_const, smul_eq_mul] at h0
    linarith
  obtain ⟨hj₁, hj₂⟩ := halves hj
  have he : (∫ t in (1 / 2 : ℝ)..1, payoff t (x t)) = 9 / 8 := by
    rw [← secondIntegral]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    change payoff t (x t) = 3 * t
    rw [payoff, hr t ht, max_eq_right (by linarith [ht.1] : 1 ≤ 2 * t)]
    ring
  have hc : IntervalIntegrable (fun t => t + (1 - 2 * A)) volume 0 (1 / 2) :=
    (continuous_id'.add continuous_const).intervalIntegrable _ _
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (hj₁.sub hc)
    (fun t ht => sub_pos.mpr (left ha hA hA' hp ht.2.le
      (hx t ⟨ht.1.le, by linarith [ht.2]⟩))) (by norm_num)
  change 0 < ∫ t in (0 : ℝ)..(1 / 2), payoff t (x t) - (t + (1 - 2 * A)) at hpos
  rw [intervalIntegral.integral_sub hj₁ hc, firstIntegral] at hpos
  have hup : (∫ t in (0 : ℝ)..(1 / 2), payoff t (x t)) ≤
      ∫ t in (0 : ℝ)..(1 / 2), t + 1 := by
    apply intervalIntegral.integral_mono_on (by norm_num) hj₁
      ((continuous_id'.add continuous_const).intervalIntegrable _ _)
    intro t ht
    rw [payoff, max_eq_left (by linarith [ht.2] : 2 * t ≤ 1), one_mul]
    exact add_le_add_right (hx t ⟨ht.1, by linarith [ht.2]⟩).1.2 t
  rw [firstIntegral] at hup
  rw [← intervalIntegral.integral_add_adjacent_intervals hj₁ hj₂, he]
  constructor <;> linarith

-- 用两个平移后的正部平方之差，把导数从 0 连续地升到 1。
private def sqPlus (b y : ℝ) := (max 0 (y - b)) ^ 2

private lemma sqDeriv (b y : ℝ) : HasDerivAt (sqPlus b) (2 * max 0 (y - b)) y := by
  have hpoly (x : ℝ) : HasDerivAt (fun z => (z - b) ^ 2) (2 * (x - b)) x := by
    have h := ((hasDerivAt_id' x).sub_const b).pow 2
    norm_num at h
    exact h
  rcases lt_trichotomy y b with h | rfl | h
  · rw [max_eq_left (by linarith : y - b ≤ 0), mul_zero]
    apply (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    simp [sqPlus, max_eq_left (by linarith : z - b ≤ 0)]
  · simp only [sub_self, max_self, mul_zero]
    have hl : HasDerivWithinAt (sqPlus y) 0 (Iic y) y := by
      apply (hasDerivAt_const y (0 : ℝ)).hasDerivWithinAt.congr
      · intro z hz
        simp [sqPlus, max_eq_left (sub_nonpos.mpr (mem_Iic.mp hz))]
      · simp [sqPlus]
    have hr : HasDerivWithinAt (sqPlus y) 0 (Ici y) y := by
      have hh := hpoly y
      rw [sub_self, mul_zero] at hh
      apply hh.hasDerivWithinAt.congr
      · intro z hz
        simp [sqPlus, max_eq_right (sub_nonneg.mpr (mem_Ici.mp hz))]
      · simp [sqPlus]
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
    apply (hpoly y).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    simp [sqPlus, max_eq_right (sub_nonneg.mpr hz.le)]

private noncomputable def ramp (b e y : ℝ) := (sqPlus b y - sqPlus (b + 2 * e) y) / (4 * e)

private lemma rampTail {b e y : ℝ} (he : 0 < e) (hy : b + 2 * e ≤ y) :
    ramp b e y = y - b - e := by
  unfold ramp sqPlus
  rw [max_eq_right (sub_nonneg.mpr (show b ≤ y by linarith)),
    max_eq_right (sub_nonneg.mpr hy)]
  field_simp
  ring

private lemma rampBounds {b e y : ℝ} (hb : 0 < b) (he : 0 < e)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    ramp b e y ∈ Icc (0 : ℝ) 1 ∧ y - b - e ≤ ramp b e y := by
  rcases le_total (b + 2 * e) y with h | h
  · rw [rampTail he h]
    exact ⟨⟨by linarith, by linarith [hy.2]⟩, le_rfl⟩
  unfold ramp sqPlus
  rw [max_eq_left (sub_nonpos.mpr h)]
  rcases le_total y b with hm | hm
  · rw [max_eq_left (sub_nonpos.mpr hm)]
    norm_num
    linarith
  rw [max_eq_right (sub_nonneg.mpr hm)]
  have hd : 0 < 4 * e := by positivity
  refine ⟨⟨(le_div_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_⟩, (le_div_iff₀ hd).mpr ?_⟩
  · nlinarith [sq_nonneg (y - b)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h),
      mul_nonneg he.le (sub_nonneg.mpr hy.2), mul_nonneg he.le hb.le]
  · nlinarith [sq_nonneg (y - b - 2 * e)]

private lemma rampControl {b e : ℝ} (hb : 0 < b) (he : 0 < e) :
    control 1 (ramp b e) := by
  intro y hy
  have hd := ((sqDeriv b y).fun_sub (sqDeriv (b + 2 * e) y)).div_const (4 * e)
  refine ⟨(rampBounds hb he hy).1, _, hd.hasDerivWithinAt, ?_⟩
  have hp : 0 < 4 * e := by positivity
  rw [abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
  have h0 : max 0 (y - (b + 2 * e)) ≤ max 0 (y - b) :=
    max_le_max le_rfl (by linarith)
  have h1 : max 0 (y - b) ≤ max 0 (y - (b + 2 * e)) + 2 * e :=
    max_le (by linarith [le_max_left (0 : ℝ) (y - (b + 2 * e))])
      (by linarith [le_max_right (0 : ℝ) (y - (b + 2 * e))])
  constructor <;> linarith

private noncomputable def choiceAt (b e t : ℝ) : ℝ := if t ≤ 1 / 2 then b + 2 * e else 1

private lemma optimalResponse {b e : ℝ} (hb : 0 < b) (he : 0 < e)
    (hs : b + 2 * e ≤ 1) (t : ℝ) :
    responds payoff (ramp b e) t (choiceAt b e t) := by
  have hz : choiceAt b e t ∈ Icc (0 : ℝ) 1 ∧ b + 2 * e ≤ choiceAt b e t := by
    unfold choiceAt
    split
    · exact ⟨⟨by positivity, hs⟩, le_rfl⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  refine ⟨hz.1, ?_⟩
  intro y hy
  have hn : choiceAt b e t ≠ 0 := by linarith [hz.2]
  have hl : y - b - e ≤ (if y = 0 then 0 else ramp b e y) := by
    split
    · linarith
    · exact (rampBounds hb he hy).2
  rw [if_neg hn, rampTail he hz.2, payoff, payoff]
  by_cases ht : t ≤ 1 / 2
  · rw [choiceAt, if_pos ht, max_eq_left (by linarith : 2 * t ≤ 1)]
    linarith
  · rw [choiceAt, if_neg ht]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left (1 : ℝ) (2 * t)))
      (sub_nonneg.mpr hy.2)]

private lemma integratePieces {f g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 (1 / 2))
    (hh : IntervalIntegrable h volume (1 / 2) 1)
    (hl : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), f t = g t)
    (hr : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, f t = h t) :
    IntervalIntegrable f volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, f t) = (∫ t in (0 : ℝ)..(1 / 2), g t) +
        ∫ t in (1 / 2 : ℝ)..1, h t := by
  have hi : IntervalIntegrable f volume 0 (1 / 2) := by
    apply hg.congr_uIoo
    rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact fun t ht => (hl t ht).symm
  have hj : IntervalIntegrable f volume (1 / 2) 1 := by
    apply hh.congr_uIoo
    rw [uIoo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact fun t ht => (hr t ht).symm
  refine ⟨hi.trans hj, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (show EqOn f g (Ioo 0 (1 / 2)) from hl),
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (show EqOn f h (Ioo (1 / 2) 1) from hr)]

-- 前半段在直线段起点响应，后半段在 1 响应。两段费用的平均值恰为 A。
private lemma approx {A e : ℝ} (hA' : A < 1 / 2) (he : 0 < e) (he' : e ≤ A) :
    7 / 4 - A + e ∈ costs payoff 1 A := by
  let b := 1 - 2 * A
  have hb : 0 < b := by dsimp [b]; linarith
  have hs : b + 2 * e ≤ 1 := by dsimp [b]; linarith
  have hi := integratePieces (f := fun t => ramp b e (choiceAt b e t))
    (g := fun _ => e) (h := fun _ => 1 - b - e)
    intervalIntegrable_const intervalIntegrable_const
    (by
      intro t ht
      rw [choiceAt, if_pos ht.2.le, rampTail he le_rfl]
      ring)
    (by
      intro t ht
      rw [choiceAt, if_neg (not_le.mpr ht.1), rampTail he hs])
  have hj := integratePieces (f := fun t => payoff t (choiceAt b e t))
    (g := fun t => t + (b + 2 * e)) (h := fun t => 3 * t)
    ((continuous_id'.add continuous_const).intervalIntegrable _ _)
    ((continuous_const.mul continuous_id').intervalIntegrable _ _)
    (by
      intro t ht
      rw [choiceAt, if_pos ht.2.le, payoff, max_eq_left (by linarith [ht.2] : 2 * t ≤ 1), one_mul])
    (by
      intro t ht
      rw [choiceAt, if_neg (not_le.mpr ht.1), payoff,
        max_eq_right (by linarith [ht.1] : 1 ≤ 2 * t)]
      ring)
  refine ⟨ramp b e, choiceAt b e, rampControl hb he, fun t _ => optimalResponse hb he hs t,
    hi.1, ?_, hj.1, ?_⟩
  · rw [hi.2, intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    dsimp [b]
    linarith
  · rw [hj.2, firstIntegral, secondIntegral]
    dsimp [b]
    ring

end MO298209

open MO298209

theorem OMA.solution : type_of% @OMA.S_mo_298209_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    unfold Function.uncurry payoff
    fun_prop
  · intro y hy s _ t _ hst
    exact add_lt_add_of_lt_of_le hst (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (by linarith : 2 * s ≤ 2 * t)) hy.1)
  · intro t _
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ a b _ _ hab
    simp only [payoff, smul_eq_mul]
    apply le_of_eq
    linear_combination -t * hab
  · intro A hA hA'
    have eq : costs payoff 1 A = Ioc (7 / 4 - A) (7 / 4) := by
      apply Set.Subset.antisymm
      · exact fun _ hv => bounds hA hA' hv
      intro v hv
      have he := approx hA' (sub_pos.mpr hv.1)
        (show v - (7 / 4 - A) ≤ A by linarith [hv.2])
      rwa [show 7 / 4 - A + (v - (7 / 4 - A)) = v by ring] at he
    refine ⟨eq, ?_⟩
    rw [eq]
    exact ⟨isGLB_Ioc (by linarith), fun h => lt_irrefl _ h.1⟩

