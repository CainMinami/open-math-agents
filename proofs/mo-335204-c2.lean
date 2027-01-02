import OMAStatements.S_mo_335204_c2

open MeasureTheory ProbabilityTheory Finset Set Real Filter Topology
open OMA.S_mo_335204_c2
noncomputable section

namespace GaussianGrid

private theorem weighted {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun z => density z * f z) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  simpa only [toReal_gaussianPDF, smul_eq_mul, density] using hf

private theorem idLp : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' _ (by norm_num)

private theorem sqMoment : (∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1)) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

private theorem density_eq (z : ℝ) :
    density z = (√(2 * π))⁻¹ * exp (-(z ^ 2) / 2) := by
  simp [density, gaussianPDFReal]

private theorem density_pos (z : ℝ) : 0 < density z :=
  gaussianPDFReal_pos _ _ _ one_ne_zero

private theorem phi_cont : Continuous phi := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h (a : ℝ) : ContinuousOn phi (Iic a) := by
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Iic a) (gaussianReal 0 1) :=
      (integrable_const _).integrableOn
    unfold phi
    simpa [setIntegral_const, smul_eq_mul] using hi.continuousOn_Iic_primitive_Iic
  exact continuous_iff_continuousAt.mpr fun x =>
    (h (x+1)).continuousAt (Iic_mem_nhds (by linarith))

private def H (t : ℝ) := (Ioi t).indicator (fun _ => (1 : ℝ))

private theorem hLp (t : ℝ) : MemLp (H t) 2 (gaussianReal 0 1) :=
  memLp_indicator_const _ measurableSet_Ioi _ (Or.inr (measure_ne_top _ _))

private theorem hInt (t : ℝ) : Integrable (H t) (gaussianReal 0 1) :=
  (hLp t).integrable (by norm_num)

private theorem hMean (t : ℝ) : (∫ z, H t z ∂(gaussianReal 0 1)) = phi (-t) := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  unfold H
  rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_congr Ioi_ae_eq_Ici]
  have h : Measure.map (fun z : ℝ => -z) (gaussianReal 0 1) = (gaussianReal 0 1) := by rw [gaussianReal_map_neg, neg_zero]
  unfold phi Measure.real
  conv_rhs => rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have e : (fun z : ℝ => -z) ⁻¹' Iic (-t) = Ici t := by ext; simp
  rw [e]

private theorem phi_neg (t : ℝ) : phi (-t) = 1 - phi t := by
  rw [← hMean]
  unfold H phi
  rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private theorem hFirst (t : ℝ) : (∫ z, z * H t z ∂(gaussianReal 0 1)) = density t := by
  have hd (z : ℝ) : HasDerivAt (fun u => -density u) (density z * z) z := by
    simp only [density_eq]
    have hd := ((((hasDerivAt_id' z).pow 2).neg.div_const 2).exp.const_mul
      (√(2 * π))⁻¹).neg
    convert! hd using 1
    norm_num
    ring
  have ht : Tendsto (fun z => -density z) atTop (𝓝 0) := by
    have h : Tendsto (fun z : ℝ => -(z^2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have h' := tendsto_exp_atBot.comp (h.atBot_div_const (by norm_num : (0:ℝ) < 2))
    simpa [Function.comp_def, density_eq] using (h'.const_mul (√(2*π))⁻¹).neg
  have hi := (weighted (idLp.integrable (by norm_num))).integrableOn (s := Ioi t)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => hd z) hi ht
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun z => gaussianPDFReal 0 1 z • (z * H t z)) =
      (Ioi t).indicator (fun z => density z * z) := by
    ext z
    by_cases hz : t < z <;> simp [H, indicator, hz, density]
  rw [e, integral_indicator measurableSet_Ioi, h, sub_neg_eq_add, zero_add]

private def count (n : ℕ) (x z : ℝ) : ℝ := ∑ i ∈ range n, H (threshold n x i) z
private def avg (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range n, phi (-threshold n x i)

variable (n : ℕ) (x : ℝ)

private theorem countLp : MemLp (count n x) 2 (gaussianReal 0 1) :=
  memLp_finsetSum _ fun _ _ => hLp _

private theorem countMean : (∫ z, count n x z ∂(gaussianReal 0 1)) = avg n x := by
  unfold count
  rw [integral_finsetSum _ (fun _ _ => hInt _)]
  simp only [hMean, avg]

private theorem countFirst : (∫ z, z * count n x z ∂(gaussianReal 0 1)) = numeratorRoot n x := by
  simp only [count, Finset.mul_sum]
  rw [integral_finsetSum]
  all_goals try exact fun i _ => idLp.integrable_mul (hLp (threshold n x i))
  simp only [hFirst, numeratorRoot]

private theorem pair (hx : 0 < x) (i j : ℕ) :
    (∫ z, H (threshold n x i) z * H (threshold n x j) z ∂(gaussianReal 0 1)) =
      phi (-threshold n x (max i j)) * phi (threshold n x (min i j)) +
      phi (-threshold n x i) * phi (-threshold n x j) := by
  have hmono : Monotone (threshold n x) := fun a b hab =>
    mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hab) _) hx.le
  have h (z : ℝ) :
      H (threshold n x i) z * H (threshold n x j) z = H (threshold n x (max i j)) z := by
    rw [hmono.map_max]
    by_cases hi : threshold n x i < z <;> by_cases hj : threshold n x j < z <;>
      simp [H, indicator, hi, hj]
  simp_rw [h, hMean]
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij, min_eq_left hij, phi_neg (threshold n x i)]
    ring
  · rw [max_eq_left hij, min_eq_right hij, phi_neg (threshold n x j)]
    ring

private theorem countSq (hx : 0 < x) :
    (∫ z, (count n x z)^2 ∂(gaussianReal 0 1)) = denominator n x + (avg n x)^2 := by
  have hi (i j : ℕ) : Integrable (fun z =>
      H (threshold n x i) z * H (threshold n x j) z) (gaussianReal 0 1) :=
    (hLp _).integrable_mul (hLp _)
  simp only [count, avg, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j),
    pair n x hx, Finset.sum_add_distrib]
  rfl


/- 对计数函数作仿射回归。非对称网格下截距是独立的参数。 -/
private def loss (g b z : ℝ) : ℝ := density z * (z - g * count n x z + b)^2

private theorem lossInt (g b : ℝ) : Integrable (loss n x g b) :=
  weighted ((idLp.sub ((countLp n x).const_mul g)).add (memLp_const b)).integrable_sq

private theorem lossNN (g b z : ℝ) : 0 ≤ loss n x g b z :=
  mul_nonneg (density_pos z).le (sq_nonneg _)

private theorem regression (hx : 0 < x) (g b : ℝ) :
    (∫ z, loss n x g b z) = 1 - 2 * g * numeratorRoot n x +
      g^2 * denominator n x + (b - g * avg n x)^2 := by
  have hz : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := idLp.integrable (by norm_num)
  have hc := (countLp n x).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hzc : Integrable (fun z => z * count n x z) (gaussianReal 0 1) := idLp.integrable_mul (countLp n x)
  have h1 := idLp.integrable_sq.sub (hzc.const_mul (2*g))
  have h2 := h1.add ((countLp n x).integrable_sq.const_mul (g^2))
  have h3 := h2.add (hz.const_mul (2*b))
  have h4 := h3.sub (hc.const_mul (2*b*g))
  have e (z : ℝ) : (z - g * count n x z + b)^2 =
      z^2 - (2*g) * (z * count n x z) + g^2 * (count n x z)^2 +
        (2*b)*z - (2*b*g) * count n x z + b^2 := by ring
  have hw := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
    (f := fun z => (z - g * count n x z + b)^2) one_ne_zero
  change _ = ∫ z, loss n x g b z at hw
  rw [← hw]
  simp_rw [e]
  erw [integral_add h4 (integrable_const _), integral_sub h3 (hc.const_mul _),
      integral_add h2 (hz.const_mul _), integral_add h1 ((countLp n x).integrable_sq.const_mul _),
      integral_sub idLp.integrable_sq (hzc.const_mul _)]
  have hz0 : (∫ z : ℝ, 2*b*z ∂(gaussianReal 0 1)) = 0 := by
    rw [integral_const_mul (2*b) (fun z : ℝ => z), integral_id_gaussianReal, mul_zero]
  rw [hz0]
  simp only [integral_const_mul, sqMoment, countFirst, countSq n x hx, countMean,
    integral_const, probReal_univ, smul_eq_mul]
  ring

private theorem denPos (hn : 0 < n) (hx : 0 < x) :
    0 < denominator n x := by
  have hp : 0 < numeratorRoot n x :=
    Finset.sum_pos (fun _ _ => density_pos _) (Finset.nonempty_range_iff.mpr hn.ne')
  let g := (numeratorRoot n x)⁻¹
  have h : 0 ≤ ∫ z, loss n x g (g * avg n x) z :=
    integral_nonneg (fun z => lossNN n x _ _ z)
  rw [regression n x hx, sub_self, mul_assoc 2, show g * numeratorRoot n x = 1 from
    inv_mul_cancel₀ hp.ne'] at h
  by_contra! he
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) he]

private theorem optimum (hn : 0 < n) (hx : 0 < x) :
    (∃ g b : ℝ, (∫ z, loss n x g b z) = 1 - chi n x) ∧
    ∀ g b : ℝ, 1 - chi n x ≤ ∫ z, loss n x g b z := by
  have hp := denPos n x hn hx
  unfold chi
  constructor
  · refine ⟨numeratorRoot n x / denominator n x, numeratorRoot n x / denominator n x * avg n x, ?_⟩
    rw [regression n x hx, sub_self]
    field_simp
    ring
  · intro g b
    rw [regression n x hx, sub_div' hp.ne']
    apply (div_le_iff₀ hp).mpr
    nlinarith only [sq_nonneg (numeratorRoot n x - g * denominator n x),
      mul_nonneg (sq_nonneg (b - g * avg n x)) hp.le]

private theorem chiCont (hn : 0 < n) : ContinuousOn (chi n) (Set.Ioi 0) := by
  have hc : Continuous density := by
    simp_rw [show density = fun z => (√(2 * π))⁻¹ * exp (-(z ^ 2) / 2) from funext density_eq]
    fun_prop
  have hφ := phi_cont
  unfold chi
  apply ContinuousOn.div
  · unfold numeratorRoot threshold
    fun_prop
  · unfold denominator threshold
    fun_prop
  · exact fun y hy => (denPos n y hn hy).ne'


/- 若计数在两个点间变化，则中间必有一个阈值。 -/
private theorem crossing {u v : ℝ} (huv : u ≤ v)
    (hne : count n x u ≠ count n x v) :
    ∃ i ∈ Finset.range n, u ≤ threshold n x i ∧ threshold n x i < v := by
  by_contra! h
  apply hne
  apply Finset.sum_congr rfl
  intro i hi
  by_cases ht : threshold n x i < u
  · simp [H, indicator, ht, ht.trans_le huv]
  · simp [H, indicator, ht, not_lt.mpr (h i hi (le_of_not_gt ht))]

private theorem adjacent (hx : 0 < x) {t : ℝ} (ht : 0 < t) (hs : 2*t < x) (z : ℝ) :
    count n x z = count n x (z+t) ∨ count n x (z+t) = count n x (z+2*t) := by
  by_contra! h
  obtain ⟨i, _, hi, hi'⟩ := crossing n x (by linarith : z ≤ z+t) h.1
  obtain ⟨j, _, hj, hj'⟩ := crossing n x (by linarith : z+t ≤ z+2*t) h.2
  have hij : i < j := by
    by_contra! hji
    have hle : threshold n x j ≤ threshold n x i :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hji) _) hx.le
    linarith
  have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  unfold threshold at *
  linarith [mul_le_mul_of_nonneg_right hc hx.le]

private theorem flatTail (hx : 0 < x) {a : ℝ} (ha : n*x ≤ 2*a)
    {z : ℝ} (hz : a ≤ z) : count n x z = n := by
  have h (i : ℕ) (hi : i ∈ Finset.range n) : H (threshold n x i) z = 1 := by
    have hi' := Nat.cast_lt (α := ℝ) |>.mpr (Finset.mem_range.mp hi)
    have ht : threshold n x i < z := by
      unfold threshold
      linarith [mul_lt_mul_of_pos_right hi' hx]
    simp [H, indicator, ht]
  unfold count
  rw [Finset.sum_congr rfl h]
  simp

private theorem sameCell (g b u v w : ℝ) (hcu : count n x u = count n x v)
    (hwu : w ≤ density u) (hwv : w ≤ density v) (hw : 0 ≤ w) :
    w * (v-u)^2 ≤ 2 * (loss n x g b u + loss n x g b v) := by
  unfold loss
  rw [hcu]
  have hs : (v-u)^2 ≤ 2 * ((u - g * count n x v + b)^2 +
      (v - g * count n x v + b)^2) := by
    nlinarith [sq_nonneg ((u - g * count n x v + b) + (v - g * count n x v + b))]
  linarith only [mul_le_mul_of_nonneg_left hs hw,
    mul_le_mul_of_nonneg_right hwu (sq_nonneg (u - g * count n x v + b)),
    mul_le_mul_of_nonneg_right hwv (sq_nonneg (v - g * count n x v + b))]

/- 在长为 1 的区间上积分。三个平移点中有一对落入同一格，
   所以无论斜率和截距如何选取，都会留下与间距平方成比例的误差。 -/
private theorem threePoints (g b a t w : ℝ) (ht : 0 < t) (hw : 0 ≤ w)
    (hd : ∀ z : ℝ, a ≤ z → z ≤ a+1+2*t → w ≤ density z)
    (hc : ∀ z : ℝ, a ≤ z →
      count n x z = count n x (z+t) ∨ count n x (z+t) = count n x (z+2*t)) :
    w * t^2 ≤ 6 * ∫ z, loss n x g b z := by
  let f := loss n x g b
  have hf : Integrable f := lossInt n x g b
  have hfn : ∀ z, 0 ≤ f z := lossNN n x g b
  have htr (s : ℝ) : Integrable (fun z => f (z+s)) :=
    (measurePreserving_add_right volume s).integrable_comp_of_integrable hf
  let F := fun z => f z + f (z+t) + f (z+2*t)
  have hi : Integrable F := (hf.add (htr t)).add (htr _)
  have he : (∫ z, F z) = 3 * ∫ z, f z := by
    unfold F
    erw [integral_add (hf.add (htr t)) (htr _), integral_add hf (htr t),
      integral_add_right_eq_self, integral_add_right_eq_self]
    ring
  have hm : (∫ _ : ℝ in Set.Icc a (a+1), w * t^2) ≤ ∫ z, 2 * F z := by
    refine le_trans (setIntegral_mono_on ?_ (hi.const_mul 2).integrableOn
      measurableSet_Icc ?_) (setIntegral_le_integral (hi.const_mul 2) ?_)
    · exact continuous_const.integrableOn_Icc
    · rintro z ⟨hz, hz'⟩
      have h0 := hd z hz (by linarith)
      have h1 := hd (z+t) (by linarith) (by linarith)
      have h2 := hd (z+2*t) (by linarith) (by linarith)
      change _ ≤ 2 * (f z + f (z+t) + f (z+2*t))
      rcases hc z hz with h | h
      · have hs := sameCell n x g b z (z+t) w h h0 h1 hw
        rw [show z+t-z = t by ring] at hs
        exact hs.trans (by change 2 * (f z + f (z+t)) ≤ _; linarith [hfn (z+2*t)])
      · have hs := sameCell n x g b (z+t) (z+2*t) w h h1 h2 hw
        rw [show z+2*t-(z+t) = t by ring] at hs
        exact hs.trans (by change 2 * (f (z+t) + f (z+2*t)) ≤ _; linarith [hfn z])
    · exact ae_of_all _ fun z => mul_nonneg (by norm_num)
        (add_nonneg (add_nonneg (hfn z) (hfn _)) (hfn _))
  rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
    show a + 1 - a = 1 by ring, max_eq_left (by norm_num), one_mul,
    integral_const_mul, he] at hm
  change w * t ^ 2 ≤ 6 * ∫ z, f z
  linarith

private def weight : ℝ := density 2 / 54

private theorem weightPos : 0 < weight := div_pos (density_pos _) (by norm_num)

private theorem meshLower (hn : 0 < n) (hx : 0 < x) :
    weight * (min x 1)^2 ≤ 1 - chi n x := by
  obtain ⟨g,b,he⟩ := (optimum n x hn hx).1
  have ht : 0 < min x 1 / 3 := by positivity
  have hd (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 0 + 1 + 2 * (min x 1 / 3)) :
      density 2 ≤ density z := by
    rw [density_eq, density_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have : z ≤ 2 := by linarith [min_le_right x 1]
    nlinarith
  have h := threePoints n x g b 0 _ _ ht (density_pos 2).le hd
    (fun z _ => adjacent n x hx ht (by linarith [min_le_left x 1]) z)
  rw [he] at h
  unfold weight
  linarith

private theorem tailLower (hn : 0 < n) (hx : 0 < x) (l : ℝ) (hl : 6 ≤ l)
    (hlg : l^2 = log n) (hsmall : n*x ≤ l) :
    weight / n ≤ 1 - chi n x := by
  obtain ⟨g,b,he⟩ := (optimum n x hn hx).1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd (z : ℝ) (hz : l/2 ≤ z) (hz' : z ≤ l/2 + 1 + 2*1) :
      density 2 / n ≤ density z := by
    have hlog : (n : ℝ)⁻¹ = exp (-log n) := by rw [exp_neg, exp_log hn']
    rw [density_eq, density_eq, mul_div_assoc, div_eq_mul_inv _ (n:ℝ), hlog,
      ← exp_add, ← hlg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have : z ≤ l := by linarith
    nlinarith
  have h := threePoints n x g b (l/2) 1 (density 2 / n) one_pos
    (div_nonneg (density_pos _).le hn'.le) hd (fun z hz => Or.inl (by
      rw [flatTail n x hx (a := l/2) (by linarith) hz,
        flatTail n x hx (a := l/2) (by linarith) (by linarith : l/2 ≤ z+1)]))
  rw [he, one_pow, mul_one] at h
  have hp := div_nonneg (density_pos 2).le hn'.le
  unfold weight
  rw [div_right_comm]
  linarith


/- 截断网格上的试探解。落在网格内时舍入误差至多为 x，
   超过网格时误差至多为 |z|。 -/
private theorem rounding (hx : 0 < x) (z : ℝ) :
    (z - x * count n x z + n*x/2)^2 ≤ x^2 ∨
      ((n*x/2)^2 ≤ z^2 ∧ (z - x * count n x z + n*x/2)^2 ≤ z^2) := by
  let S (k : ℕ) := ∑ i ∈ Finset.range k, H (threshold n x i) z
  have h (k : ℕ) :
      (S k = 0 ∨ x * (S k - 1) ≤ z + n*x/2) ∧
      (S k = k ∨ z + n*x/2 ≤ x * S k) := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      by_cases ht : threshold n x k < z
      · have e : S (k+1) = ((k+1 : ℕ) : ℝ) := by
          have h1 (i : ℕ) (hi : i ∈ Finset.range (k+1)) : H (threshold n x i) z = 1 := by
            have hle : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
            have hil : threshold n x i ≤ threshold n x k :=
              mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hle) _) hx.le
            simp [H, indicator, hil.trans_lt ht]
          unfold S
          rw [Finset.sum_congr rfl h1]
          simp
        refine ⟨Or.inr ?_, Or.inl e⟩
        rw [e, Nat.cast_succ, add_sub_cancel_right]
        unfold threshold at ht
        linarith
      · have e : S (k+1) = S k := by
          unfold S
          rw [Finset.sum_range_succ]
          simp [H, indicator, ht]
        rw [e]
        refine ⟨ih.1, Or.inr ?_⟩
        rcases ih.2 with he | he
        · rw [he]
          unfold threshold at ht
          linarith
        · exact he
  have hn : 0 ≤ (n : ℝ)*x/2 := by positivity
  change (z - x * S n + n*x/2)^2 ≤ x^2 ∨
    ((n*x/2)^2 ≤ z^2 ∧ (z - x * S n + n*x/2)^2 ≤ z^2)
  obtain ⟨h1,h2⟩ := h n
  by_cases hl : z + n*x/2 < x * (S n - 1)
  · have he := h1.resolve_right (not_le.mpr hl)
    rw [he] at hl ⊢
    right
    have hz : z ≤ -(n*x/2) := by linarith
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : z+n*x/2 ≤ 0) hn]
  by_cases hr : x * S n < z + n*x/2
  · have he := h2.resolve_right (not_le.mpr hr)
    rw [he] at hr ⊢
    right
    have hz : n*x/2 ≤ z := by linarith
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hz) hn]
  left
  exact sq_le_sq' (by linarith) (by linarith)

private def envelope (z : ℝ) := (√(2 * π))⁻¹ * (z^2 * exp (-(1/4) * z^2))

private theorem envInt : Integrable envelope := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (-1:ℝ) < 2)
  unfold envelope
  simpa only [Real.rpow_two] using hi.const_mul (√(2 * π))⁻¹

private theorem envNN (z : ℝ) : 0 ≤ envelope z := by unfold envelope; positivity

private def budget : ℝ := 64 + ∫ z, envelope z

private theorem budget_ge : 64 ≤ budget :=
  le_add_of_nonneg_right (integral_nonneg envNN)

private theorem trialPoint (hn : 0 < n) (hx : 0 < x) (hwide : 8 * log n ≤ (n*x/2)^2)
    (z : ℝ) : loss n x x (n*x/2) z ≤ density z * x^2 + envelope z / (n:ℝ)^2 := by
  unfold loss
  rcases rounding n x hx z with h | ⟨ht, h⟩
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (density_pos _).le)
      (div_nonneg (envNN _) (sq_nonneg _))
  refine le_add_of_nonneg_of_le (mul_nonneg (density_pos _).le (sq_nonneg _))
    ((mul_le_mul_of_nonneg_left h (density_pos _).le).trans ?_)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : exp (-(z^2) / 4) ≤ ((n : ℝ)^2)⁻¹ := by
    rw [← exp_log (pow_pos hn' 2), ← exp_neg, log_pow]
    apply exp_le_exp.mpr
    norm_num
    linarith
  calc
    density z * z^2 = envelope z * exp (-(z^2)/4) := by
      rw [density_eq]
      unfold envelope
      rw [show -(z^2)/2 = -(1/4)*z^2 + -(z^2)/4 by ring, exp_add]
      ring
    _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left he (envNN z)

private theorem trial (hn : 0 < n) (hl : 1 ≤ log n) :
    ∃ x : ℝ, 0 < x ∧ 1 - chi n x ≤ budget * log n / (n : ℝ)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl' : 0 < log n := by linarith
  let x : ℝ := 8 * √(log n) / n
  have hx : 0 < x := by unfold x; positivity
  have hwide : 8 * log n ≤ (n*x/2)^2 := by
    rw [show n*x = 8 * √(log n) by unfold x; field_simp]
    nlinarith [sq_sqrt hl'.le]
  refine ⟨x, hx, ((optimum n x hn hx).2 x (n*x/2)).trans ?_⟩
  have hi : Integrable density := integrable_gaussianPDFReal _ _
  have hw : (∫ z, density z) = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero
  have he : 0 ≤ ∫ z, envelope z := integral_nonneg envNN
  have h := integral_mono (lossInt n x x (n*x/2))
    ((hi.mul_const (x^2)).add (envInt.div_const ((n:ℝ)^2))) (trialPoint n x hn hx hwide)
  refine h.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.mul_const _) (envInt.div_const _),
    integral_mul_const, hw, one_mul, integral_div]
  unfold x budget
  rw [div_pow, ← add_div, mul_pow, sq_sqrt hl'.le]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)


/- 只要误差优于试探解，步长就必在一个紧区间内。 -/
private theorem localize (hn : 0 < n) (hl : 36 ≤ log n)
    (hsmall : budget * log n < weight * n)
    (hx : 0 < x) (he : 1 - chi n x ≤ budget * log n / (n : ℝ)^2) :
    x ∈ Set.Icc (√(log n) / n) 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : budget * log n / (n : ℝ)^2 < weight / n := by
    rw [sq, ← div_div]
    exact div_lt_div_of_pos_right ((div_lt_iff₀ hn').mpr hsmall) hn'
  have hsq := sq_sqrt (by linarith : 0 ≤ log n)
  constructor
  · rw [div_le_iff₀ hn']
    by_contra! h
    have h6 : 6 ≤ √(log n) := by nlinarith [sqrt_nonneg (log n)]
    exact (he.trans_lt hh).not_ge (tailLower n x hn hx _ h6 hsq (by linarith))
  · by_contra! h
    have hm := meshLower n x hn hx
    rw [min_eq_right h.le, one_pow, mul_one] at hm
    have hw : weight / n ≤ weight := div_le_self weightPos.le hn1
    exact (he.trans_lt hh).not_ge (hw.trans hm)

private theorem existence (hn : 0 < n) (hl : 36 ≤ log n)
    (hsmall : budget * log n < weight * n) :
    ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, 0 < y → chi n y ≤ chi n d := by
  obtain ⟨u,hu,heu⟩ := trial n hn (by linarith)
  have hu' := localize n u hn hl hsmall hu heu
  have hp : 0 < √(log n) / n := by
    have : 0 < log n := by linarith
    positivity
  have hs : Set.Icc (√(log n) / n) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ hy => hp.trans_le hy.1
  obtain ⟨d, hd, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, hu'⟩ ((chiCont n hn).mono hs)
  refine ⟨d, hs hd, fun y hy => ?_⟩
  rcases le_total (chi n y) (chi n u) with h | h
  · exact h.trans (hmax hu')
  · exact hmax (localize n y hn hl hsmall hy (by linarith))

private theorem estimates (hn : 0 < n) (hl : 36 ≤ log n)
    (hsmall : budget * log n < weight * n)
    (C : ℝ) (hp : 0 < C) (hb : budget ≤ C) (hc : budget ≤ weight * C^2)
    (hx : 0 < x) (hm : ∀ y : ℝ, 0 < y → chi n y ≤ chi n x) :
    min weight 1 * √(log n) / n ≤ x ∧ x ≤ C * √(log n) / n ∧
    min weight 1 * log n / (n:ℝ)^2 ≤ 1 - chi n x ∧
    1 - chi n x ≤ C * log n / (n:ℝ)^2 := by
  obtain ⟨u,hu,heu⟩ := trial n hn (by linarith)
  have he : 1 - chi n x ≤ budget * log n / (n:ℝ)^2 := (sub_le_sub_left (hm u hu) _).trans heu
  obtain ⟨hlo,hhi⟩ := localize n x hn hl hsmall hx he
  have hw := meshLower n x hn hx
  rw [min_eq_left hhi] at hw
  have hl' : 0 < log n := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc]
    exact le_trans (mul_le_of_le_one_left (by positivity) (min_le_right _ _)) hlo
  · apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ weightPos
    rw [div_pow, mul_pow, sq_sqrt hl'.le]
    refine (hw.trans he).trans ?_
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl'.le) (sq_nonneg _)
  · refine le_trans ?_ hw
    have hs : (√(log n) / n)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity) hlo _
    rw [div_pow, sq_sqrt hl'.le] at hs
    rw [mul_div_assoc]
    exact mul_le_mul (min_le_left _ _) hs (by positivity) weightPos.le
  · exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hl'.le)
      (sq_nonneg _))

private theorem eventualSmall :
    ∀ᶠ k : ℕ in atTop, budget * log k < weight * k := by
  have hb : 0 < budget := by linarith [budget_ge]
  have hw := weightPos
  have hh := Real.isLittleO_log_id_atTop.bound (show 0 < weight / (2*budget) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh, eventually_gt_atTop 0] with k hk hk'
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk'
  simp only [id, Real.norm_eq_abs, abs_of_pos hk0] at hk
  have h := (le_abs_self (log k)).trans hk
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  nlinarith [mul_pos hw hk0]

end GaussianGrid
open GaussianGrid

theorem OMA.solution : type_of% @OMA.S_mo_335204_c2.main := by
  have hw := weightPos
  have hb : 0 < budget := by linarith [budget_ge]
  let C := max budget (budget / weight)
  have hC : budget ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := by linarith [budget_ge]
  have hC2 : budget ≤ weight * C^2 := by
    have h : budget / weight ≤ C := le_max_right _ _
    have h' := (div_le_iff₀ hw).mp h
    rw [mul_comm C weight] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (by nlinarith) hw.le)
  have hc := hb.trans_le hC
  refine ⟨min weight 1, C, by positivity, hc, ?_⟩
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 36),
    eventualSmall] with n hn hl hs
  exact ⟨existence n hn hl hs, fun d => estimates n d hn hl hs C hc hC hC2⟩

end

