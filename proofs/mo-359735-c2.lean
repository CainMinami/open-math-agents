import OMAStatements.S_mo_359735_c2

open MeasureTheory Filter Topology MvPolynomial Set
open OMA.S_mo_359735_c2
noncomputable section

private def box (r : ℝ) := Icc (-r) r ×ˢ Icc (-r) r
private def ev (p : Pt) := MvPolynomial.eval (fun b : Bool => if b then p.1 else p.2)

private lemma expandP (q : Poly) (p : Pt) :
    ev p q = ∑ d ∈ q.support, coeff d q * (p.1 ^ d true * p.2 ^ d false) := by
  rw [ev, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finsupp.prod, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_bool]
  simp

private lemma contP (q : Poly) : Continuous (fun p => ev p q) := by
  simp only [expandP]
  fun_prop

private lemma moment_eq (r : ℝ) (hr : 0 ≤ r) (i : ℕ) :
    (∫ x in Icc (-r) r, x^i) = moment r i := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    integral_pow]
  rfl

private lemma sum_eq (r : ℝ) (hr : 0 ≤ r) (q : Poly) :
    (∫ p in box r, ev p q) = sumP r q := by
  simp only [expandP, sumP]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro d _
    rw [integral_const_mul, box, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (fun x : ℝ => x ^ d true) (fun y : ℝ => y ^ d false),
      moment_eq r hr, moment_eq r hr]
  · intro d _
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact Continuous.continuousOn (by fun_prop)

private lemma norm_input {r : ℝ} (hr : 0 ≤ r) (q : Poly) {p : Pt} (hp : p ∈ box r) :
    |(scaleP r q)⁻¹ * ev p q| ≤ 1 := by
  have h : |ev p q| ≤ scaleP r q - 1 := by
    rw [expandP, scaleP, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp.1) _)
        (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp.2) _) (by positivity) (by positivity))
      (abs_nonneg _)
  have hs : 0 < scaleP r q := by linarith [abs_nonneg (ev p q)]
  rw [abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
  linarith

private def seqZ (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => let z := seqZ t n
           z + 1/2*t*(1-z^2)

private lemma seq_eval (q : Poly) (p : Pt) (n : ℕ) :
    ev p (iterP q n) = seqZ (ev p q) n := by
  induction n with
  | zero => simp [iterP, seqZ]
  | succ n ih =>
    simp only [iterP, seqZ, map_add, map_mul, map_sub, map_pow, map_one, ih]
    simp [ev]

private lemma seq_neg (t : ℝ) (n : ℕ) : seqZ (-t) n = -seqZ t n := by
  induction n with
  | zero => simp [seqZ]
  | succ n ih => simp only [seqZ, ih]; ring

private lemma seq_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    0 ≤ seqZ t n ∧ seqZ t n ≤ 1 := by
  induction n with
  | zero => norm_num [seqZ]
  | succ n ih =>
    have h : 0 ≤ 1 - seqZ t n ^ 2 := by nlinarith [ih.1, ih.2]
    rw [seqZ]
    constructor
    · exact add_nonneg ih.1 (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_right hu h, sq_nonneg (1 - seqZ t n)]

private lemma seq_limit {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    Tendsto (seqZ t) atTop (𝓝 1) := by
  have hb := seq_bounds ht.le hu
  have hm : Monotone (seqZ t) := by
    apply monotone_nat_of_le_succ
    intro n
    have h : 0 ≤ 1 - seqZ t n ^ 2 := by nlinarith [(hb n).1, (hb n).2]
    rw [seqZ]
    exact le_add_of_nonneg_right (by positivity)
  let L := ⨆ i, seqZ t i
  have hL : Tendsto (seqZ t) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hm ⟨1, by rintro _ ⟨n,rfl⟩; exact (hb n).2⟩
  have hn : 0 ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds hL
    (Eventually.of_forall fun n => (hb n).1)
  have he : L = L + 1/2*t*(1-L^2) := by
    apply tendsto_nhds_unique (hL.comp (tendsto_add_atTop_nat 1))
    change Tendsto (fun n => seqZ t (n+1)) _ _
    simp only [seqZ]
    exact hL.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub (hL.pow 2)))
  have he' : 1-L^2 = 0 := (mul_eq_zero.mp
    (show 1/2*t*(1-L^2) = 0 by linarith)).resolve_left (by positivity)
  have : L = 1 := by nlinarith
  rwa [this] at hL

private def outZ (t : ℝ) (n : ℕ) :=
  1 + 1/2 * (seqZ t n - seqZ t n ^ 2)

private lemma out_bound {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) : |outZ t n| ≤ 2 := by
  have hz : -1 ≤ seqZ t n ∧ seqZ t n ≤ 1 := by
    rcases le_total 0 t with hp | hp
    · obtain ⟨h,k⟩ := seq_bounds hp (abs_le.mp ht).2 n
      exact ⟨by linarith,k⟩
    · obtain ⟨h,k⟩ := seq_bounds (neg_nonneg.mpr hp) (by linarith [(abs_le.mp ht).1]) n
      rw [seq_neg] at h k
      constructor <;> linarith
  unfold outZ
  rw [abs_le]
  constructor <;> nlinarith [hz.1, hz.2, sq_nonneg (seqZ t n)]

private lemma out_limit {t : ℝ} (ht : |t| ≤ 1) :
    Tendsto (outZ t) atTop (𝓝 (if 0 ≤ t then 1 else 0)) := by
  have aux {l : ℝ} (h : Tendsto (seqZ t) atTop (𝓝 l)) :
      Tendsto (outZ t) atTop (𝓝 (1 + 1/2 * (l-l^2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (h.sub (h.pow 2)))
  rcases lt_trichotomy t 0 with h|h|h
  · have hn := (seq_limit (neg_pos.mpr h) (by linarith [(abs_le.mp ht).1])).neg
    have he : (fun n => -seqZ (-t) n) = seqZ t := by funext n; simp [seq_neg]
    rw [he] at hn
    have hh := aux hn
    norm_num [not_le.mpr h] at hh ⊢
    exact hh
  · subst t
    have he : ∀ n, seqZ 0 n = 0 := by
      intro n
      induction n <;> simp_all [seqZ]
    unfold outZ
    simp [he]
  · simpa [h.le] using aux (seq_limit h (abs_le.mp ht).2)

private lemma gate_eval (r : ℝ) (n : ℕ) (q : Poly) (p : Pt) :
    ev p (gate r n q) = outZ ((scaleP r q)⁻¹ * ev p q) n := by
  simp only [gate, map_add, map_mul, map_one, map_sub, map_pow, seq_eval, outZ]
  simp [ev]

private lemma gate_bound {r : ℝ} (hr : 0 ≤ r) {p : Pt} (hp : p ∈ box r)
    (q : Poly) (n : ℕ) : |ev p (gate r n q)| ≤ 2 := by
  rw [gate_eval]
  exact out_bound (norm_input hr q hp) n

private lemma gate_lim {r : ℝ} (hr : 0 ≤ r) {p : Pt} (hp : p ∈ box r)
    (q : Poly) :
    Tendsto (fun n => ev p (gate r n q)) atTop (𝓝 (if 0 ≤ ev p q then 1 else 0)) := by
  have hs : 0 < scaleP r q := by unfold scaleP; positivity
  have he : 0 ≤ (scaleP r q)⁻¹ * ev p q ↔ 0 ≤ ev p q :=
    mul_nonneg_iff_of_pos_left (inv_pos.mpr hs)
  simp only [gate_eval]
  simpa only [he] using out_limit (norm_input hr q hp)

private lemma quad_eval (u p : Pt) : ev p (quad u) = radiusTo u p ^ 2 := by
  unfold radiusTo
  rw [Real.sq_sqrt (by positivity)]
  simp [ev, quad]

private lemma two_tests {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ l) :
    (0 ≤ l^2-x^2-y^2 ∧ 0 ≤ (l^2-x^2-y^2)^2 - 4*x^2*y^2) ↔ x+y ≤ l := by
  let s := l^2-x^2-y^2
  have he : 4*x^2*y^2 = (2*x*y)^2 := by ring
  rw [he]
  have hxy : 0 ≤ 2*x*y := by positivity
  constructor
  · rintro ⟨hs, h⟩
    have hk : 2*x*y ≤ s := le_of_sq_le_sq (sub_nonneg.mp h) hs
    apply le_of_sq_le_sq _ hl
    unfold s at hk
    nlinarith
  · intro h
    have hk : 2*x*y ≤ s := by
      unfold s
      nlinarith [sq_le_sq' (by linarith : -l ≤ x+y) h]
    exact ⟨hxy.trans hk, sub_nonneg.mpr (pow_le_pow_left₀ hxy hk 2)⟩

private lemma factor_bound {r : ℝ} (hr : 0 ≤ r) {p : Pt} (hp : p ∈ box r)
    (u v : Pt) (l : ℝ) (n : ℕ) : |ev p (factorP r n u v l)| ≤ 4 := by
  unfold factorP
  rw [map_mul, abs_mul]
  exact (mul_le_mul (gate_bound hr hp _ n) (gate_bound hr hp _ n)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

private lemma factor_lim {r : ℝ} (hr : 0 ≤ r) {p : Pt} (hp : p ∈ box r)
    (u v : Pt) {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun n => ev p (factorP r n u v l)) atTop
      (𝓝 ((ellipse u v l).indicator (1 : Pt → ℝ) p)) := by
  let s := C (l^2) - quad u - quad v
  let w := s^2 - 4 * quad u * quad v
  have he : (0 ≤ ev p s ∧ 0 ≤ ev p w) ↔ p ∈ ellipse u v l := by
    have hc : ev p (C l) = l := by simp [ev]
    simp only [w, s, map_sub, map_pow, map_mul, map_ofNat, hc, quad_eval]
    exact two_tests (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hl
  have eq : (ellipse u v l).indicator (1 : Pt → ℝ) p =
      (if 0 ≤ ev p s then 1 else 0) * (if 0 ≤ ev p w then 1 else 0) := by
    classical
    by_cases h : 0 ≤ ev p s <;> by_cases k : 0 ≤ ev p w <;>
      simp [Set.indicator, ← he, h, k]
  rw [eq]
  simp only [factorP, map_mul]
  exact (gate_lim hr hp s).mul (gate_lim hr hp w)

private lemma meas_ellipse (u v : Pt) (l : ℝ) : MeasurableSet (ellipse u v l) := by
  unfold ellipse radiusTo
  exact isClosed_le (by fun_prop) continuous_const |>.measurableSet

private lemma inside_box (a b c : ℝ) : region a b c ⊆ box (a+b) := by
  intro p hp
  have h : radiusTo (0,0) p + radiusTo (c,0) p ≤ a+b := hp.1.1
  have hk : radiusTo (0,0) p ≤ a+b :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h
  simp only [radiusTo, sub_zero] at hk
  constructor
  · apply abs_le.mp
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans hk
  · apply abs_le.mp
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans hk

private lemma ind_mul (s t : Set Pt) (p : Pt) :
    (s ∩ t).indicator (1 : Pt → ℝ) p =
      s.indicator (1 : Pt → ℝ) p * t.indicator (1 : Pt → ℝ) p := by
  classical
  by_cases h : p ∈ s <;> by_cases k : p ∈ t <;> simp [Set.indicator, h, k]

private lemma area_limit (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (areaTerm a b c) atTop (𝓝 (volume.real (region a b c))) := by
  let r := a+b
  have hr : 0 ≤ r := by unfold r; positivity
  let q := fun n => factorP r n (0,0) (c,0) (a+b) *
    factorP r n (c,0) (apex a b c) (b+c) * factorP r n (apex a b c) (0,0) (c+a)
  have hm : MeasurableSet (region a b c) :=
    ((meas_ellipse _ _ _).inter (meas_ellipse _ _ _)).inter (meas_ellipse _ _ _)
  have he : (∫ p in box r, (region a b c).indicator (1 : Pt → ℝ) p) =
      volume.real (region a b c) := by
    rw [integral_indicator_one hm, Measure.real, Measure.restrict_apply hm,
      inter_eq_self_of_subset_left (inside_box a b c)]
    rfl
  have hf : areaTerm a b c = fun n => ∫ p in box r, ev p (q n) := by
    funext n
    exact (sum_eq r hr (q n)).symm
  rw [hf, ← he]
  apply tendsto_integral_of_dominated_convergence (fun _ => (64 : ℝ))
  · exact fun n => (contP (q n)).aestronglyMeasurable
  · exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      continuous_const.continuousOn
  · intro n
    filter_upwards [ae_restrict_mem (show MeasurableSet (box r) from
      measurableSet_Icc.prod measurableSet_Icc)] with p hp
    simp only [q, Real.norm_eq_abs, map_mul, abs_mul]
    have hh := factor_bound hr hp
    apply le_trans _ (show (4:ℝ)*4*4 ≤ 64 by norm_num)
    exact mul_le_mul (mul_le_mul (hh _ _ _ n) (hh _ _ _ n) (abs_nonneg _) (by norm_num))
      (hh _ _ _ n) (abs_nonneg _) (by norm_num)
  · filter_upwards [ae_restrict_mem (show MeasurableSet (box r) from
      measurableSet_Icc.prod measurableSet_Icc)] with p hp
    simp only [q, map_mul, region, ind_mul]
    exact ((factor_lim hr hp _ _ (show 0 ≤ a+b by positivity)).mul
      (factor_lim hr hp _ _ (show 0 ≤ b+c by positivity))).mul
      (factor_lim hr hp _ _ (show 0 ≤ c+a by positivity))

theorem OMA.solution : type_of% @OMA.S_mo_359735_c2.main := by
  intro a b c ha hb hc hc' ha' hb'
  let x := (b^2+c^2-a^2)/(2*c)
  have hx : 2*c*x = b^2+c^2-a^2 := by
    unfold x
    field_simp
  have h₁ : -b < x := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*c by positivity)
    nlinarith [mul_pos (show 0 < b+c-a by linarith) (show 0 < b+c+a by positivity)]
  have h₂ : x < b := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*c by positivity)
    nlinarith [mul_pos (show 0 < a+b-c by linarith) (show 0 < a+c-b by linarith)]
  have hy : 0 < b^2-x^2 := by nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < b+x by linarith)]
  refine ⟨Real.sqrt_pos.mpr hy, ?_, ?_, ?_, area_limit a b c ha hb hc⟩
  · change Real.sqrt ((x-c)^2 + (Real.sqrt (b^2-x^2)-0)^2) = a
    rw [sub_zero, Real.sq_sqrt hy.le, show (x-c)^2 + (b^2-x^2) = a^2 by nlinarith,
      Real.sqrt_sq ha.le]
  · change Real.sqrt ((x-0)^2 + (Real.sqrt (b^2-x^2)-0)^2) = b
    rw [sub_zero, sub_zero, Real.sq_sqrt hy.le, show x^2 + (b^2-x^2) = b^2 by ring, Real.sqrt_sq hb.le]
  · simp [radiusTo, Real.sqrt_sq hc.le]
