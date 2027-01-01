import OMAStatements.S_mo_422025_c2

open MeasureTheory Set OMA.S_mo_422025_c2
open scoped ENNReal
noncomputable section
namespace Overlap

variable {v b h : ℝ} {R : C(ℝ, ℝ)} {P : Measure Path}

def hit (v b h : ℝ) (k : ℕ) : Set Path :=
  {x | mass v 1 x (k * h) < b ∧ b < mass v 1 x ((k + 1 : ℕ) * h)}

lemma wc (v q : ℝ) (x : Path) : Continuous (weight v q x) := by
  unfold weight
  fun_prop

lemma wx (v q t : ℝ) : Continuous (fun x : Path => weight v q x t) := by
  unfold weight
  fun_prop

lemma mc (v q t : ℝ) : Continuous (fun x : Path => mass v q x t) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := weight v q) _ 0 t
  unfold Function.uncurry weight
  fun_prop

lemma wp (v q : ℝ) (x : Path) (s : ℝ) : 0 ≤ weight v q x s :=
  (Real.exp_pos _).le

lemma mm (v q : ℝ) (x : Path) : Monotone (mass v q x) := by
  intro r s hrs
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((wc v q x).intervalIntegrable 0 r) ((wc v q x).intervalIntegrable r s)
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hrs (wp v q x)
  unfold mass
  linarith

lemma mp (v q : ℝ) (x : Path) (hh : 0 ≤ h) : 0 ≤ mass v q x h :=
  intervalIntegral.integral_nonneg_of_forall hh (wp v q x)

lemma rev (v t u : ℝ) (x : Path) :
    mass v 1 (reflect t x) u = mass v 1 x t - mass v 1 x (t - u) := by
  change (∫ s in (0 : ℝ)..u, weight v 1 x (t - s)) = _
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((wc v 1 x).intervalIntegrable 0 (t-u)) ((wc v 1 x).intervalIntegrable (t-u) t)
  unfold mass
  linarith

lemma rev_end (v t : ℝ) (x : Path) : mass v 1 (reflect t x) t = mass v 1 x t := by
  rw [rev, sub_self]
  simp [mass]

def front (v h : ℝ) (x : Path) := Real.exp (2*v) * mass v (-1) x h / (2*h)
def rate (v h : ℝ) (x : Path) := weight v 2 x 0 / (2*h)

-- 在第一个网格区间上积分算术几何平均不等式。
lemma charge (v t : ℝ) (hh : 0 < h) (x : Path) :
    weight v 1 x t ≤ front v h x + weight v 2 x t / (2*h) * mass v 1 x h := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hh.le
    (f := fun _ => 2 * weight v 1 x t)
    (g := fun s => Real.exp (2*v) * weight v (-1) x s + weight v 2 x t * weight v 1 x s)
    (continuous_const.intervalIntegrable _ _)
    (((continuous_const.mul (wc v (-1) x)).add
      (continuous_const.mul (wc v 1 x))).intervalIntegrable _ _) (by
      intro s _
      have he : (Real.exp (2*v) * weight v (-1) x s) *
          (weight v 2 x t * weight v 1 x s) = weight v 1 x t ^ 2 := by
        unfold weight
        rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hp := wp v 1 x t
      have ha := mul_nonneg (Real.exp_pos (2*v)).le (wp v (-1) x s)
      have hb := mul_nonneg (wp v 2 x t) (wp v 1 x s)
      nlinarith [sq_nonneg (Real.exp (2*v) * weight v (-1) x s - weight v 2 x t * weight v 1 x s)])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_add (f := fun s => Real.exp (2*v) * weight v (-1) x s)
        (g := fun s => weight v 2 x t * weight v 1 x s) ((continuous_const.mul (wc v (-1) x)).intervalIntegrable _ _)
        ((continuous_const.mul (wc v 1 x)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  unfold front mass
  field_simp
  linarith

lemma moment [IsProbabilityMeasure P] (hg : StationaryGaussian P R) (q t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (weight (R 0) q x t) ∂P) = 1 := by
  simpa using (hg.1 t q (fun _ => 1) measurable_const).symm

lemma meanMass [IsProbabilityMeasure P] (hg : StationaryGaussian P R) (q : ℝ) (hh : 0 < h) :
    (∫⁻ x, ENNReal.ofReal (mass (R 0) q x h) ∂P) = ENNReal.ofReal h := by
  have he (x : Path) : ENNReal.ofReal (mass (R 0) q x h) =
      ∫⁻ s in Ioc 0 h, ENNReal.ofReal (weight (R 0) q x s) := by
    rw [mass, intervalIntegral.integral_of_le hh.le]
    exact ofReal_integral_eq_lintegral_ofReal ((wc _ _ x).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall (wp _ _ x))
  simp_rw [he]
  rw [lintegral_lintegral_swap]
  · simp [moment hg, Real.volume_Ioc]
  · have hc : Continuous (Function.uncurry (weight (R 0) q)) := by
      unfold Function.uncurry weight
      fun_prop
    exact hc.measurable.ennreal_ofReal.aemeasurable

lemma meanProduct [IsProbabilityMeasure P] (hg : StationaryGaussian P R)
    (hr : ∀ r : ℝ, 0 ≤ r → R r ≤ R 0) (hh : 0 < h) :
    (∫⁻ x, ENNReal.ofReal (weight (R 0) 2 x 0) * ENNReal.ofReal (mass (R 0) 1 x h) ∂P) ≤
      ENNReal.ofReal (Real.exp (2*R 0)) * ENNReal.ofReal h := by
  rw [← hg.1 0 2 (fun x => ENNReal.ofReal (mass (R 0) 1 x h))
    (mc _ _ _).measurable.ennreal_ofReal, ← meanMass hg 1 hh,
    ← lintegral_const_mul _ (mc _ _ _).measurable.ennreal_ofReal]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold mass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hh.le ((wc _ _ _).intervalIntegrable _ _)
    ((continuous_const.mul (wc _ _ _)).intervalIntegrable _ _)
  intro s _
  unfold weight
  simp only [Pi.mul_apply]
  rw [← Real.exp_add, Real.exp_le_exp]
  change 1 * (x s + 2 * R |0 - s|) - _ ≤ _
  linarith [hr |0 - s| (abs_nonneg _)]

-- 正向累计质量首次越过 b 时，计入一次 front。
-- 反向首次越过 b 时，计入零点的权重。后续命中落在宽度为 mass v 1 x h
-- 的质量窗口中，按 rate 乘以窗口内的质量增量计入。
def left (v b h : ℝ) (k : ℕ) (x : Path) :=
  if b < mass v 1 x (k*h) then front v h x else 0

def right (v b h : ℝ) (k : ℕ) (x : Path) :=
  if b < mass v 1 x (k*h) then
    weight v 1 x 0 + rate v h x * min (mass v 1 x h) (mass v 1 x (k*h) - b)
  else 0

def inc (F : ℕ → Path → ℝ) (k : ℕ) (x : Path) := ENNReal.ofReal (F (k+1) x - F k x)

lemma lm (v b h : ℝ) (k : ℕ) : Measurable (left v b h k) := by
  unfold left front
  exact Measurable.ite (measurableSet_lt measurable_const (mc _ _ _).measurable)
    ((measurable_const.mul (mc _ _ _).measurable).div_const _) measurable_const

lemma rm (v b h : ℝ) (k : ℕ) : Measurable (right v b h k) := by
  unfold right rate
  exact Measurable.ite (measurableSet_lt measurable_const (mc _ _ _).measurable)
    ((wx _ _ _).measurable.add (((wx _ _ _).measurable.div_const _).mul
      ((mc _ _ _).measurable.min ((mc _ _ _).measurable.sub_const _)))) measurable_const

lemma im {F : ℕ → Path → ℝ} (hf : ∀ k, Measurable (F k)) (k : ℕ) :
    Measurable (inc F k) :=
  ((hf _).sub (hf _)).ennreal_ofReal

lemma fp (v : ℝ) (hh : 0 < h) (x : Path) : 0 ≤ front v h x :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (mp _ _ _ hh.le)) (by positivity)

lemma rp (v : ℝ) (hh : 0 < h) (x : Path) : 0 ≤ rate v h x :=
  div_nonneg (wp _ _ _ _) (by positivity)

lemma grid (v : ℝ) (hh : 0 < h) (x : Path) (k : ℕ) :
    mass v 1 x (k*h) ≤ mass v 1 x ((k+1 : ℕ)*h) :=
  mm _ _ _ (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh.le)

lemma left_mono (v b : ℝ) (hh : 0 < h) (x : Path) (k : ℕ) :
    left v b h k x ≤ left v b h (k+1) x := by
  unfold left
  have := grid v hh x k
  split_ifs <;> first | exact le_rfl | exact fp v hh x | linarith

lemma right_mono (v b : ℝ) (hh : 0 < h) (x : Path) (k : ℕ) :
    right v b h k x ≤ right v b h (k+1) x := by
  unfold right
  have hm := grid v hh x k
  split_ifs with ha hb hc
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (sub_le_sub_right hm _)) (rp _ hh x))
  · linarith
  · exact add_nonneg (wp _ _ _ _) (mul_nonneg (rp _ hh x)
      (le_min (mp _ _ _ hh.le) (sub_nonneg.mpr hc.le)))
  · exact le_rfl

lemma sum_inc (F : ℕ → Path → ℝ) (x : Path) (N : ℕ) (hm : ∀ k, F k x ≤ F (k+1) x)
    {c : ℝ} (h0 : 0 ≤ F 0 x) (hc : F N x ≤ c) :
    ∑ k ∈ Finset.range N, inc F k x ≤ ENNReal.ofReal c := by
  unfold inc
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => sub_nonneg.mpr (hm k)),
      Finset.sum_range_sub (fun i => F i x)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma pay (v b : ℝ) (hh : 0 < h) (k : ℕ) (x : Path) (hx : x ∈ hit v b h k) :
    ENNReal.ofReal (weight v 1 x ((k+1 : ℕ)*h)) ≤
      inc (left v b h) k x + inc (right v b h) k (reflect ((k+1 : ℕ)*h) x) := by
  let t : ℝ := (k+1 : ℕ)*h
  let y := reflect t x
  obtain ⟨hl, hu⟩ := hx
  change b < mass v 1 x t at hu
  have he : mass v 1 y t = mass v 1 x t := rev_end _ _ _
  have hp : mass v 1 y (k*h) = mass v 1 x t - mass v 1 x h := by
    rw [show y = reflect t x from rfl, rev, show t - k*h = h by unfold t; push_cast; ring]
  have hd : mass v 1 y h = mass v 1 x t - mass v 1 x (k*h) := by
    rw [show y = reflect t x from rfl, rev, show t - h = k*h by unfold t; push_cast; ring]
  have hw (q : ℝ) : weight v q y 0 = weight v q x t := by
    simp [weight, y, reflect]
  unfold inc
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (left_mono v b hh x k))
      (sub_nonneg.mpr (right_mono v b hh y k))]
  apply ENNReal.ofReal_le_ofReal
  change weight v 1 x t ≤ left v b h (k+1) x - left v b h k x +
    (right v b h (k+1) y - right v b h k y)
  unfold left right
  change weight v 1 x t ≤ (if b < mass v 1 x t then _ else _) - _ +
    ((if b < mass v 1 y t then weight v 1 y 0 +
        rate v h y * min (mass v 1 y h) (mass v 1 y t - b) else 0) - _)
  rw [if_pos hu, if_neg (not_lt.mpr hl.le), he, if_pos hu, hp, hd,
    min_eq_right (by linarith), hw, sub_zero]
  split_ifs with hprev
  · rw [min_eq_right (by linarith [mp v 1 x hh.le]), rate, hw]
    have hi := charge v t hh x
    linarith
  · have hc := mul_nonneg (rp v hh y) (sub_nonneg.mpr hu.le)
    linarith [fp v hh x]

lemma oneStep (hg : StationaryGaussian P R) (b : ℝ) (hh : 0 < h) (k : ℕ) :
    P {x | shift R ((k+1 : ℕ)*h) 1 x ∈ hit (R 0) b h k} ≤
      (∫⁻ x, inc (left (R 0) b h) k x ∂P) +
      ∫⁻ x, inc (right (R 0) b h) k x ∂P := by
  let t : ℝ := (k+1 : ℕ)*h
  let E := hit (R 0) b h k
  have hm : MeasurableSet E := (measurableSet_lt (mc _ _ _).measurable measurable_const).inter
    (measurableSet_lt measurable_const (mc _ _ _).measurable)
  have hs : Continuous (shift R t 1) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [shift, ContinuousMap.coe_mk]
    fun_prop
  have hprob : P {x | shift R t 1 x ∈ E} =
      ∫⁻ x, E.indicator (fun _ => (1 : ℝ≥0∞)) (shift R t 1 x) ∂P := by
    change P (shift R t 1 ⁻¹' E) =
      ∫⁻ x, (shift R t 1 ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) x ∂P
    rw [lintegral_indicator (hm.preimage hs.measurable)]
    simp
  rw [hprob, hg.1 t 1 _ (measurable_const.indicator hm),
      hg.2 t _ (im (rm _ _ _) k), ← lintegral_add_left (im (lm _ _ _) k)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, mul_one]
    exact pay _ _ hh k x hx
  · rw [Set.indicator_of_notMem hx, mul_zero]
    exact bot_le

lemma totalPay (v b : ℝ) (hh : 0 < h) (hb : 0 ≤ b) (x : Path) (N : ℕ) :
    (∑ k ∈ Finset.range N, inc (left v b h) k x) +
      (∑ k ∈ Finset.range N, inc (right v b h) k x) ≤
      ENNReal.ofReal (front v h x) +
        (ENNReal.ofReal (weight v 1 x 0) + ENNReal.ofReal (rate v h x * mass v 1 x h)) := by
  rw [← ENNReal.ofReal_add (wp _ _ _ _) (mul_nonneg (rp _ hh _) (mp _ _ _ hh.le))]
  apply add_le_add
  · apply sum_inc _ x N (left_mono v b hh x)
    · simp [left, mass, not_lt.mpr hb]
    · unfold left
      split
      · exact le_rfl
      · exact fp v hh x
  · apply sum_inc _ x N (right_mono v b hh x)
    · simp [right, mass, not_lt.mpr hb]
    · unfold right
      split
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) (rp _ hh x))
      · exact add_nonneg (wp _ _ _ _) (mul_nonneg (rp _ hh x) (mp _ _ _ hh.le))

lemma meanFront [IsProbabilityMeasure P] (hg : StationaryGaussian P R) (hh : 0 < h) :
    (∫⁻ x, ENNReal.ofReal (front (R 0) h x) ∂P) =
      ENNReal.ofReal (Real.exp (2*R 0) / 2) := by
  have he (x : Path) : front (R 0) h x =
      (Real.exp (2*R 0) / (2*h)) * mass (R 0) (-1) x h := by unfold front; ring
  simp_rw [he, ENNReal.ofReal_mul (show 0 ≤ Real.exp (2*R 0) / (2*h) by positivity)]
  rw [lintegral_const_mul _ (mc _ _ _).measurable.ennreal_ofReal, meanMass hg _ hh,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

lemma meanRight [IsProbabilityMeasure P] (hg : StationaryGaussian P R)
    (hr : ∀ r : ℝ, 0 ≤ r → R r ≤ R 0) (hh : 0 < h) :
    (∫⁻ x, ENNReal.ofReal (rate (R 0) h x * mass (R 0) 1 x h) ∂P) ≤
      ENNReal.ofReal (Real.exp (2*R 0) / 2) := by
  have he (x : Path) : rate (R 0) h x * mass (R 0) 1 x h =
      1 / (2*h) * (weight (R 0) 2 x 0 * mass (R 0) 1 x h) := by unfold rate; ring
  have hn : 0 ≤ 1 / (2*h) := by positivity
  simp_rw [he, ENNReal.ofReal_mul hn, ENNReal.ofReal_mul (wp _ _ _ _)]
  rw [lintegral_const_mul (f := fun x => ENNReal.ofReal (weight (R 0) 2 x 0) *
      ENNReal.ofReal (mass (R 0) 1 x h)) _ ((wx _ _ _).measurable.ennreal_ofReal.mul
    (mc _ _ _).measurable.ennreal_ofReal)]
  refine le_trans (mul_le_mul_of_nonneg_left (meanProduct hg hr hh) (zero_le)) ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hn]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp)

lemma overlap [IsProbabilityMeasure P] (hg : StationaryGaussian P R)
    (hr : ∀ r : ℝ, 0 ≤ r → R r ≤ R 0) (hh : 0 < h) (hb : 0 ≤ b) :
    (∑' k : ℕ, P {x | shift R ((k+1 : ℕ)*h) 1 x ∈ hit (R 0) b h k}) ≤
      ENNReal.ofReal (1 + Real.exp (2 * R 0)) := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  have hl := im (lm (R 0) b h)
  have hu := im (rm (R 0) b h)
  refine le_trans (Finset.sum_le_sum (s := Finset.range N)
    (fun k _ => oneStep hg b hh k)) ?_
  rw [Finset.sum_add_distrib,
      ← lintegral_finsetSum _ (fun k _ => hl k),
      ← lintegral_finsetSum _ (fun k _ => hu k),
      ← lintegral_add_left (Finset.measurable_fun_sum _ (fun k _ => hl k))]
  refine le_trans (lintegral_mono (μ := P) (fun x => totalPay (R 0) b hh hb x N)) ?_
  have hf : Measurable (fun x => ENNReal.ofReal (front (R 0) h x)) :=
    ((measurable_const.mul (mc _ _ _).measurable).div_const _).ennreal_ofReal
  rw [lintegral_add_left hf, lintegral_add_left (wx _ _ _).measurable.ennreal_ofReal,
      meanFront hg hh, moment hg]
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl (meanRight hg hr hh))) ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

lemma normalize (ε : ℝ) (R : C(ℝ, ℝ)) (x : Path) (t u : ℝ) :
    Real.exp ((Real.log (1 / ε) - R 0) / 2) * endpoint ε R x t u =
      mass (R 0) 1 (shift R t 1 x) u := by
  unfold endpoint mass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [weight, shift, ContinuousMap.coe_mk, ← Real.exp_add]
  congr 1
  ring

lemma events (ε a h : ℝ) (R : C(ℝ, ℝ)) (k : ℕ) :
    {x | let t := (k + 1 : ℕ) * h
         endpoint ε R x t (k * h) < a ∧ a < endpoint ε R x t t} =
    {x | shift R ((k + 1 : ℕ) * h) 1 x ∈
      hit (R 0) (Real.exp ((Real.log (1 / ε) - R 0) / 2) * a) h k} := by
  ext x
  simp only [hit, mem_ofPred_eq, ← normalize ε, mul_lt_mul_iff_right₀ (Real.exp_pos _)]

end Overlap

theorem OMA.solution : type_of% @OMA.S_mo_422025_c2.main := by
  intro ε δ hε hδ R hlog hr P hP hg a ha n hn
  dsimp only
  simp_rw [Overlap.events]
  exact Overlap.overlap hg hr (by positivity) (by positivity)
