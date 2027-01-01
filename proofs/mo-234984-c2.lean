import OMAStatements.S_mo_234984_c2

open Set Filter Topology MeasureTheory OMA.S_mo_234984_c2

namespace PicardODE

private def J (a : ℝ) := Icc (a - 1/4) (a + 1/4)

private def Good (a : ℝ) (f : ℝ → ℝ) : Prop :=
  f a = a ∧ MapsTo f (J a) (J a) ∧
  ∀ x ∈ J a, ∀ y ∈ J a, |f x - f y| ≤ |x - y|

private noncomputable def step (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  a + ∫ t in a..x, f (f t)

variable {a x y : ℝ} {f g : ℝ → ℝ}

private lemma center (a : ℝ) : a ∈ J a := by
  constructor <;> linarith

private lemma radius (hx : x ∈ J a) : |x - a| ≤ 1/4 := by
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma Good.cont (hf : Good a f) : ContinuousOn (fun t => f (f t)) (J a) := by
  have hl : LipschitzOnWith 1 f (J a) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simpa [Real.dist_eq] using hf.2.2 u hu v hv
  exact hl.continuousOn.comp hl.continuousOn hf.2.1

private lemma Good.intg (hf : Good a f) (hx : x ∈ J a) :
    IntervalIntegrable (fun t => f (f t)) volume a x :=
  (hf.cont.mono (uIcc_subset_Icc (center a) hx)).intervalIntegrable

private lemma step_good (ha : a ∈ Icc (1/4 : ℝ) (1/2)) (hf : Good a f) :
    Good a (step a f) := by
  have he : step a f a = a := by simp [step]
  have hl : ∀ u ∈ J a, ∀ v ∈ J a, |step a f u - step a f v| ≤ |u - v| := by
    intro u hu v hv
    unfold step
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
      (hf.intg hu) (hf.intg hv), ← Real.norm_eq_abs]
    apply le_trans (b := (1 : ℝ) * |u - v|) _ (one_mul _).le
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ J a := uIcc_subset_Icc hv hu (uIoc_subset_uIcc ht)
    have hb := hf.2.1 (hf.2.1 ht')
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hb.1, ha.1], by linarith [hb.2, ha.2]⟩
  refine ⟨he, ?_, hl⟩
  intro u hu
  have h := (hl u hu a (center a)).trans (radius hu)
  rw [he, abs_le] at h
  constructor <;> linarith [h.1, h.2]

private lemma contract (hf : Good a f) (hg : Good a g) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ u ∈ J a, |f u - g u| ≤ d) (hx : x ∈ J a) :
    |step a f x - step a g x| ≤ d * (1/2) := by
  unfold step
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hf.intg hx) (hg.intg hx),
    ← Real.norm_eq_abs]
  refine le_trans (b := (d + d) * |x - a|) ?_ (by nlinarith [radius hx])
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht' : t ∈ J a := uIcc_subset_Icc (center a) hx (uIoc_subset_uIcc ht)
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (f (g t)) _).trans (add_le_add
    ((hf.2.2 _ (hf.2.1 ht') _ (hg.2.1 ht')).trans (h _ ht')) (h _ (hg.2.1 ht')))

private lemma iter_good (ha : a ∈ Icc (1/4 : ℝ) (1/2)) (n : ℕ) :
    Good a (picard a n) := by
  induction n with
  | zero =>
    rw [picard]
    exact ⟨rfl, fun _ _ => center a, fun _ _ _ _ => by simp⟩
  | succ n ih =>
    rw [picard]
    exact step_good ha ih

private lemma tail_bound (ha : a ∈ Icc (1/4 : ℝ) (1/2)) (k n m : ℕ)
    (hn : k ≤ n) (hm : k ≤ m) (hx : x ∈ J a) :
    |picard a n x - picard a m x| ≤ (1/2 : ℝ)^k := by
  induction k generalizing n m x with
  | zero =>
    have h := (iter_good ha n).2.1 hx
    have g := (iter_good ha m).2.1 hx
    rw [pow_zero, abs_le]
    constructor <;> linarith [h.1, h.2, g.1, g.2]
  | succ k ih =>
    obtain _ | n := n
    · omega
    obtain _ | m := m
    · omega
    rw [picard, picard, pow_succ]
    exact contract (iter_good ha n) (iter_good ha m) (by positivity)
      (fun _ hu => ih n m (by omega) (by omega) hu) hx

end PicardODE

open PicardODE

theorem OMA.solution : type_of% @OMA.S_mo_234984_c2.main := by
  intro a ha
  have hz : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lim : ∀ x ∈ J a, ∃ y, Tendsto (fun n => picard a n x) atTop (𝓝 y) := by
    intro x hx
    apply cauchySeq_tendsto_of_complete
    refine cauchySeq_of_le_tendsto_0 _ ?_ hz
    intro n m k hn hm
    rw [Real.dist_eq]
    exact tail_bound ha k n m hn hm hx
  choose! f hf using lim
  have good : Good a f := by
    refine ⟨?_, ?_, ?_⟩
    · apply tendsto_nhds_unique (hf a (center a))
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (iter_good ha n).1.symm)
    · intro x hx
      exact isClosed_Icc.mem_of_tendsto (hf x hx)
        (Eventually.of_forall fun n => (iter_good ha n).2.1 hx)
    · intro x hx y hy
      exact le_of_tendsto ((hf x hx).sub (hf y hy)).abs
        (Eventually.of_forall fun n => (iter_good ha n).2.2 x hx y hy)
  have err : ∀ n : ℕ, ∀ x ∈ J a, |picard a n x - f x| ≤ (1/2 : ℝ)^n := by
    intro n x hx
    refine le_of_tendsto (tendsto_const_nhds.sub (hf x hx)).abs ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact tail_bound ha n n m le_rfl hm hx
  have fixed : ∀ x ∈ J a, f x = step a f x := by
    intro x hx
    have h : |f x - step a f x| ≤ 0 * (1/2 : ℝ) := by
      refine le_of_tendsto_of_tendsto
        (((hf x hx).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).abs
        (hz.mul_const _) (Eventually.of_forall ?_)
      intro n
      change |picard a (n+1) x - step a f x| ≤ (1/2 : ℝ)^n * (1/2)
      rw [picard]
      exact contract (iter_good ha n) good (by positivity) (err n) hx
    rw [zero_mul] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  refine ⟨f, good.1, ?_, err⟩
  intro x hx
  have hx' : x ∈ J a := Ioo_subset_Icc_self hx
  have h := good.2.2 x hx' a (center a)
  rw [good.1] at h
  have hb := abs_lt.mp (h.trans_lt (show |x - a| < 1/4 from
    abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  refine ⟨by linarith [hb.1, ha.1], ⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_⟩
  have hc := good.cont.mono Ioo_subset_Icc_self
  have hd := intervalIntegral.integral_hasDerivAt_right (good.intg hx')
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
  apply (hd.const_add a).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact fixed y (Ioo_subset_Icc_self hy)
