import OMAStatements.S_mo_392271_c2
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace OMA.S_mo_392271_c2

open scoped InnerProductSpace

private def profile (γ t : ℝ) := Real.exp (-((2 - 2*t) ^ (γ/2)))

private lemma profile_cont {γ : ℝ} (h : 0 < γ) : Continuous (profile γ) := by
  unfold profile
  exact ((continuous_const.sub (continuous_const.mul continuous_id')).rpow_const
    (fun _ => Or.inr (by positivity : 0 ≤ γ / 2))).neg.rexp

/- The two divided differences extend across zero by analyticity there.
Only continuity is needed at the endpoints, including the Laplace cusp. -/
set_option maxHeartbeats 800000 in
private lemma estimates {γ : ℝ} (h : 0 < γ) :
    ∃ c C m : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      (c * t^2 ≤ (profile γ t - profile γ 0)*t ∧
       (profile γ t - profile γ 0)*t ≤ C * t^2) ∧
      |profile γ t - profile γ 0 - m*t| ≤ C*t^2 := by
  let F := profile γ
  have hp : 0 < γ/2 := by positivity
  have ha : AnalyticAt ℝ F 0 := by
    have hlin : AnalyticAt ℝ (fun t : ℝ => 2 - 2*t) 0 :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    apply ((((hlin.log (by norm_num)).mul (analyticAt_const (v := γ/2))).rexp').neg.rexp').congr
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    simp only [Pi.neg_apply, Pi.mul_apply, F, profile, Real.rpow_def_of_pos (by linarith : 0 < 2 - 2*t)]
  have hd : 0 < deriv F 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 2 - 2*t) (-2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 2
    have he := (hlin.rpow_const (p := γ/2) (Or.inl (by norm_num))).neg.exp
    simp only [Pi.neg_apply] at he
    unfold F profile
    rw [he.deriv]
    norm_num
    positivity
  let L := dslope F 0
  let R := dslope L 0
  have hpos (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < L t := by
    rcases lt_trichotomy t 0 with hn | he | hp'
    · unfold L
      rw [dslope_of_ne F hn.ne, slope_def_field, sub_zero]
      apply div_pos_of_neg_of_neg _ hn
      apply sub_neg.mpr
      exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.rpow_lt_rpow (by norm_num)
        (by linarith) hp))
    · simpa [L, he] using hd
    · unfold L
      rw [dslope_of_ne F hp'.ne', slope_def_field, sub_zero]
      apply div_pos _ hp'
      apply sub_pos.mpr
      exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.rpow_lt_rpow (by linarith [ht.2])
        (by linarith) hp))
  have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hL : ContinuousOn L (Icc (-1) 1) :=
    (continuousOn_dslope hI).mpr ⟨(profile_cont h).continuousOn, ha.differentiableAt⟩
  obtain ⟨p, hpF⟩ := ha
  have hR : ContinuousOn R (Icc (-1) 1) :=
    (continuousOn_dslope hI).mpr ⟨hL, hpF.has_fpower_series_dslope_fslope.differentiableAt⟩
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hL
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hL
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  refine ⟨L u, max (L v) B, L 0, hpos u hu, lt_max_of_lt_left (hpos v hv), ?_⟩
  intro t ht
  have e : t * L t = F t - F 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope F 0 t
  have e' : t * R t = L t - L 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope L 0 t
  change (_ ≤ (F t - F 0)*t ∧ (F t - F 0)*t ≤ _) ∧ |F t - F 0 - L 0*t| ≤ _
  rw [← e, show t * L t * t = L t * t^2 by ring,
    show t * L t - L 0 * t = R t * t^2 by linear_combination -t * e',
    abs_mul, abs_of_nonneg (sq_nonneg t)]
  exact ⟨⟨mul_le_mul_of_nonneg_right (hmin ht) (sq_nonneg t),
    mul_le_mul_of_nonneg_right ((hmax ht).trans (le_max_left _ _)) (sq_nonneg t)⟩,
    mul_le_mul_of_nonneg_right ((show |R t| ≤ B by simpa using hB t ht).trans
      (le_max_right _ _)) (sq_nonneg t)⟩

variable {d : ℕ} {μ : Measure (S d)} {γ : ℝ}

private lemma unit_norm (x : S d) : ‖x.val‖ = 1 := by
  simp

private def dotS (x y : S d) := ⟪x.val, y.val⟫_ℝ

private lemma dot_cont (x : S d) : Continuous (dotS x) :=
  continuous_const.inner continuous_subtype_val

private lemma dot_range (x y : S d) : dotS x y ∈ Icc (-1 : ℝ) 1 :=
  real_inner_mem_Icc_of_norm_eq_one (unit_norm x) (unit_norm y)

private lemma op_eq (f : S d → ℝ) (x : S d) :
    T μ γ f x = ∫ y, profile γ (dotS x y) * f y ∂μ := by
  unfold T
  apply integral_congr_ae
  filter_upwards with y
  have hn : ‖x.val - y.val‖ ^ 2 = 2 - 2 * dotS x y := by
    rw [norm_sub_sq_real, unit_norm, unit_norm]
    unfold dotS
    ring
  unfold profile
  rw [← hn, ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num [show 2 * (γ / 2) = γ by ring]

private lemma row (hμ : Uniform μ) (g : ℝ → ℝ) (x z : S d) :
    (∫ y, g (dotS x y) ∂μ) = ∫ y, g (dotS z y) ∂μ := by
  let U := (ℝ ∙ (x.val - z.val))ᗮ.reflection
  have he : U x.val = z.val := Submodule.reflection_sub ((unit_norm x).trans (unit_norm z).symm)
  refine Eq.trans ?_ (hμ U (fun w => g ⟪z.val, w⟫_ℝ))
  simp only [← he, U.inner_map_map, dotS]

variable [IsProbabilityMeasure μ]

private lemma integ {f : S d → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsProbabilityMeasure μ] in
private lemma mean_zero (hμ : Uniform μ) (x : S d) : (∫ y, dotS x y ∂μ) = 0 := by
  have e := hμ (LinearIsometryEquiv.neg ℝ) (fun w => ⟪x.val, w⟫_ℝ)
  change (∫ y : S d, ⟪x.val, -y.val⟫_ℝ ∂μ) = _ at e
  simp only [inner_neg_right, integral_neg] at e
  unfold dotS
  linarith

private def axis (i : Fin d) : S d :=
  ⟨EuclideanSpace.basisFun (Fin d) ℝ i, by simp⟩

private lemma moment (hd : 0 < (d : ℝ)) (hμ : Uniform μ) (x : S d) :
    (∫ y, dotS x y ^ 2 ∂μ) = 1 / (d : ℝ) := by
  apply (eq_div_iff hd.ne').mpr
  calc
    _ = ∑ _i : Fin d, ∫ y, dotS x y ^ 2 ∂μ := by simp [mul_comm]
    _ = ∑ i : Fin d, ∫ y, dotS (axis i) y ^ 2 ∂μ := by
      exact Finset.sum_congr rfl fun i _ => row hμ (fun t => t^2) x (axis i)
    _ = ∫ y, ∑ i : Fin d, dotS (axis i) y ^ 2 ∂μ :=
      (integral_finsetSum _ fun i _ => integ ((dot_cont (axis i)).pow 2)).symm
    _ = 1 := by
      simp only [dotS, axis, OrthonormalBasis.sum_sq_inner_right, unit_norm]
      simp

private def avg (μ : Measure (S d)) (γ : ℝ) (z : S d) :=
  ∫ y, profile γ (dotS z y) ∂μ

private def lin (μ : Measure (S d)) (γ : ℝ) (z : S d) :=
  ∫ y, profile γ (dotS z y) * dotS z y ∂μ

omit [IsProbabilityMeasure μ] in
private lemma const_eig (hμ : Uniform μ) (z x : S d) :
    T μ γ (fun _ => 1) x = avg μ γ z := by
  rw [op_eq]
  simp only [mul_one]
  exact row hμ (profile γ) x z

/- Reflection in the line through x fixes the zonal weight and reverses
the transverse component of y. -/
set_option maxHeartbeats 800000 in
private lemma linear_eig (h : 0 < γ) (hμ : Uniform μ) (z v x : S d) :
    T μ γ (dotS v) x = lin μ γ z * dotS v x := by
  rw [op_eq]
  have hrow : lin μ γ z = ∫ y, profile γ (dotS x y) * dotS x y ∂μ :=
    row hμ (fun t => profile γ t * t) z x
  rw [hrow, ← integral_mul_const]
  let U := (ℝ ∙ x.val).reflection
  have hx : U x.val = x.val :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have h1 (y : S d) : ⟪x.val, U y.val⟫_ℝ = dotS x y := by
    have e := U.inner_map_map x.val y.val
    rwa [hx] at e
  have h2 (y : S d) : ⟪v.val, U y.val⟫_ℝ = 2 * dotS x y * dotS v x - dotS v y := by
    unfold U dotS
    rw [Submodule.reflection_singleton_apply, two_smul, inner_sub_right,
      inner_add_right, real_inner_smul_right, unit_norm]
    simp
    ring
  have e := hμ U (fun w => profile γ ⟪x.val, w⟫_ℝ * ⟪v.val, w⟫_ℝ)
  have hi := (profile_cont h).comp (dot_cont x)
  have eq : (∫ y, 2 * (profile γ (dotS x y) * dotS x y * dotS v x) -
          profile γ (dotS x y) * dotS v y ∂μ) =
        ∫ y, profile γ (dotS x y) * dotS v y ∂μ := by
    refine Eq.trans ?_ e
    apply integral_congr_ae
    filter_upwards with y
    rw [h1, h2]
    ring
  have ha : Integrable (fun y => 2 * (profile γ (dotS x y) * dotS x y * dotS v x)) μ :=
    integ (continuous_const.mul ((hi.mul (dot_cont x)).mul continuous_const))
  have hb : Integrable (fun y => profile γ (dotS x y) * dotS v y) μ :=
    integ (hi.mul (dot_cont v))
  rw [integral_sub ha hb, integral_const_mul] at eq
  linarith

private lemma lin_bounds {c C : ℝ} (h : 0 < γ) (hd : 0 < (d : ℝ)) (hμ : Uniform μ)
    (hs : ∀ t ∈ Icc (-1 : ℝ) 1, c*t^2 ≤ (profile γ t - profile γ 0)*t ∧
      (profile γ t - profile γ 0)*t ≤ C*t^2) (z : S d) :
    c / d ≤ lin μ γ z ∧ lin μ γ z ≤ C / d := by
  have hp := (profile_cont h).comp (dot_cont z)
  have hf := dot_cont z
  have eq : (∫ y, (profile γ (dotS z y) - profile γ 0)*dotS z y ∂μ) = lin μ γ z := by
    simp only [sub_mul]
    have ha : Integrable (fun y => profile γ (dotS z y) * dotS z y) μ := integ (hp.mul hf)
    have hb : Integrable (fun y => profile γ 0 * dotS z y) μ := integ (continuous_const.mul hf)
    rw [integral_sub ha hb,
      integral_const_mul, mean_zero hμ, mul_zero, sub_zero]
    rfl
  have hi : Integrable (fun y => (profile γ (dotS z y) - profile γ 0)*dotS z y) μ :=
    integ ((hp.sub continuous_const).mul hf)
  have hb (r : ℝ) : Integrable (fun y => r * dotS z y ^ 2) μ :=
    integ (continuous_const.mul (hf.pow 2))
  have lo := integral_mono (hb c) hi (fun y => (hs _ (dot_range z y)).1)
  have up := integral_mono hi (hb C) (fun y => (hs _ (dot_range z y)).2)
  rw [eq, integral_const_mul, moment hd hμ, ← mul_div_assoc, mul_one] at lo up
  exact ⟨lo, up⟩

set_option maxHeartbeats 800000 in
private lemma remainder {C m : ℝ} (h : 0 < γ) (hd : 0 < (d : ℝ)) (hμ : Uniform μ)
    (hs : ∀ t ∈ Icc (-1 : ℝ) 1, |profile γ t - profile γ 0 - m*t| ≤ C*t^2)
    {f : S d → ℝ} (hf : Continuous f) {M : ℝ} (hb : ∀ y, |f y| ≤ M) (x : S d) :
    |T μ γ f x - profile γ 0 * (∫ y, f y ∂μ) - m * (∫ y, dotS x y * f y ∂μ)| ≤
      C / d * M := by
  let g := fun y => (profile γ (dotS x y) - profile γ 0 - m*dotS x y)*f y
  have ht := dot_cont x
  have hp := (profile_cont h).comp ht
  have hg : Continuous g :=
    ((hp.sub continuous_const).sub (continuous_const.mul ht)).mul hf
  have eq : (∫ y, g y ∂μ) =
      T μ γ f x - profile γ 0 * (∫ y, f y ∂μ) - m * (∫ y, dotS x y * f y ∂μ) := by
    rw [op_eq]
    simp only [g, sub_mul, mul_assoc]
    have h1 : Integrable (fun y => profile γ (dotS x y)*f y) μ := integ (hp.mul hf)
    have h2 : Integrable (fun y => profile γ 0*f y) μ := integ (continuous_const.mul hf)
    have h3 : Integrable (fun y => profile γ (dotS x y)*f y - profile γ 0*f y) μ := h1.sub h2
    have h4 : Integrable (fun y => m * (dotS x y * f y)) μ := integ (continuous_const.mul (ht.mul hf))
    rw [integral_sub h3 h4,
      integral_sub h1 h2, integral_const_mul, integral_const_mul]
  rw [← eq]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ y, C * (dotS x y)^2 * M ∂μ := by
      apply integral_mono (integ hg.abs) (integ ((continuous_const.mul (ht.pow 2)).mul continuous_const))
      intro y
      dsimp [g]
      rw [abs_mul]
      have hi := hs _ (dot_range x y)
      exact mul_le_mul hi (hb y) (abs_nonneg _) ((abs_nonneg _).trans hi)
    _ = _ := by rw [integral_mul_const, integral_const_mul, moment hd hμ]; ring


/- Symmetry of the kernel transfers an eigenvalue across the integral pairing. -/
set_option maxHeartbeats 800000 in
private lemma pairing (h : 0 < γ) {f g : S d → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (ha : ∀ x, T μ γ f x = a*f x) (hb : ∀ x, T μ γ g x = b*g x) :
    a * (∫ x, g x * f x ∂μ) = b * (∫ x, g x * f x ∂μ) := by
  let H := fun x y => g x * (profile γ (dotS x y) * f y)
  have hi : Integrable (Function.uncurry H) (μ.prod μ) := by
    have hc : Continuous (fun p : S d × S d => dotS p.1 p.2) :=
      (continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)
    have hh : Continuous (Function.uncurry H) :=
      (hg.comp continuous_fst).mul (((profile_cont h).comp hc).mul (hf.comp continuous_snd))
    exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ← integral_const_mul]
  refine Eq.trans ?_ ((integral_integral_swap (f := H) hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    unfold H
    rw [integral_const_mul, ← op_eq, ha]
    ring
  · apply integral_congr_ae
    filter_upwards with y
    calc
      _ = (∫ x, profile γ (dotS y x) * g x ∂μ) * f y := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with x
        unfold H dotS
        rw [real_inner_comm x.val y.val]
        ring
      _ = _ := by rw [← op_eq, hb]; ring

private lemma centered (h : 0 < γ) (hμ : Uniform μ) (z : S d)
    {f : S d → ℝ} (hf : Continuous f) {a : ℝ} (ha : ∀ x, T μ γ f x = a*f x)
    (x : S d) :
    T μ γ (fun y => f y - ∫ w, f w ∂μ) x = a * (f x - ∫ w, f w ∂μ) := by
  have hc : ∀ y, T μ γ (fun _ => 1) y = avg μ γ z * 1 := by
    intro y
    rw [const_eig hμ z, mul_one]
  have e := pairing h hf continuous_const ha hc
  simp only [one_mul] at e
  have hi : Integrable (fun y => profile γ (dotS x y)) μ :=
    integ ((profile_cont h).comp (dot_cont x))
  have hj : Integrable (fun y => profile γ (dotS x y)*f y) μ :=
    integ (((profile_cont h).comp (dot_cont x)).mul hf)
  have hk : Integrable (fun y => profile γ (dotS x y)*(∫ w, f w ∂μ)) μ :=
    hi.mul_const _
  rw [op_eq]
  simp only [mul_sub]
  rw [integral_sub hj hk, integral_mul_const, ← op_eq, ha, e, row hμ (profile γ) x z]
  rfl

set_option maxHeartbeats 800000 in
private lemma large_constant {C m : ℝ} (h : 0 < γ) (hd : 0 < (d : ℝ)) (hμ : Uniform μ)
    (hs : ∀ t ∈ Icc (-1 : ℝ) 1, |profile γ t - profile γ 0 - m*t| ≤ C*t^2)
    (z : S d) (hl : lin μ γ z ≤ C / d)
    {f : S d → ℝ} (hf : Continuous f) {a : ℝ} (ha : ∀ x, T μ γ f x = a*f x)
    (hbig : C / d < a) : ∀ y, f y = ∫ w, f w ∂μ := by
  let g := fun y => f y - ∫ w, f w ∂μ
  have hg : Continuous g := hf.sub continuous_const
  have he : ∀ x, T μ γ g x = a*g x := centered h hμ z hf ha
  have hz : (∫ y, g y ∂μ) = 0 := by
    unfold g
    rw [integral_sub (integ hf) (integrable_const _)]
    simp
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨z, mem_univ z⟩
    hg.abs.continuousOn
  have hb : ∀ y, |g y| ≤ |g x| := fun y => hx (mem_univ y)
  have ep := pairing h hg (dot_cont x) he (linear_eig h hμ z x)
  have hzero : (∫ y, dotS x y * g y ∂μ) = 0 := by
    apply (mul_eq_zero.mp (show (a - lin μ γ z) * (∫ y, dotS x y * g y ∂μ) = 0 by
      rw [sub_mul, ep, sub_self])).resolve_left
    exact sub_ne_zero.mpr (hl.trans_lt hbig).ne'
  have hh := remainder h hd hμ hs hg hb x
  rw [he, hz, hzero, mul_zero, mul_zero, sub_zero, sub_zero, abs_mul] at hh
  have hmax : |g x| ≤ 0 := by
    by_contra! hn
    exact (not_lt.mpr hh) (mul_lt_mul_of_pos_right (hbig.trans_le (le_abs_self a)) hn)
  intro y
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((hb y).trans hmax))


private def modes (d : ℕ) : Fin (d+1) → S d → ℝ :=
  Fin.cons (fun _ => 1) (fun i => dotS (axis i))

set_option maxHeartbeats 800000 in
private lemma independent_modes (hd : 0 < d) : LinearIndependent ℝ (modes d) := by
  rw [Fintype.linearIndependent_iff]
  intro g he
  have ev (x : S d) : g 0 + ∑ i : Fin d, g i.succ * dotS (axis i) x = 0 := by
    have e := congrFun he x
    simpa only [Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, modes, Fin.cons_zero,
      Fin.cons_succ, smul_eq_mul, mul_one, Pi.zero_apply] using e
  have ortho (i j : Fin d) : dotS (axis i) (axis j) = if i = j then 1 else 0 :=
    (EuclideanSpace.basisFun (Fin d) ℝ).inner_eq_ite i j
  have ep (j : Fin d) : g 0 + g j.succ = 0 := by
    simpa [ortho] using ev (axis j)
  let k : Fin d := ⟨0,hd⟩
  have en : g 0 + -g k.succ = 0 := by
    let x : S d := ⟨-(axis k).val, by simp⟩
    have neg_dot (i : Fin d) : dotS (axis i) x = -dotS (axis i) (axis k) :=
      inner_neg_right _ _
    simpa [neg_dot, ortho] using ev x
  have e0 : g 0 = 0 := by linarith [ep k]
  intro i
  refine Fin.cases e0 (fun j => ?_) i
  linarith [ep j]

omit [IsProbabilityMeasure μ] in
private lemma restrict_count {n j : ℕ} {r : ℝ} (hj : j ≤ n)
    (h : AtLeast μ γ n r) : AtLeast μ γ j r := by
  obtain ⟨f, hi, he⟩ := h
  let u := Fin.castLEEmb hj
  exact ⟨f ∘ u, hi.comp u u.injective, fun i => he (u i)⟩

private lemma lower_count (h : 0 < γ) (hd : 0 < d) (hμ : Uniform μ) (z : S d)
    {r : ℝ} (ha : r ≤ avg μ γ z) (hb : r ≤ lin μ γ z) :
    AtLeast μ γ (d+1) r := by
  refine ⟨modes d, independent_modes hd, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [modes, Fin.cons_zero, mul_one]
    exact ⟨continuous_const, avg μ γ z, ha, const_eig hμ z⟩
  | succ j =>
    simp only [modes, Fin.cons_succ]
    exact ⟨dot_cont _, lin μ γ z, hb, linear_eig h hμ z (axis j)⟩

omit [IsProbabilityMeasure μ] in
private lemma upper_count {B : ℝ}
    (large : ∀ {f : S d → ℝ}, Continuous f → ∀ {a : ℝ}, (∀ x, T μ γ f x = a*f x) →
      B < a → ∀ y, f y = ∫ w, f w ∂μ)
    {r : ℝ} (hc : AtLeast μ γ 2 r) : r ≤ B := by
  by_contra! hr
  obtain ⟨f, hi, he⟩ := hc
  let v (i : Fin 2) := ∫ w, f i w ∂μ
  have heq (i : Fin 2) (y : S d) : f i y = v i := by
    obtain ⟨hf, a, ha, heig⟩ := he i
    exact large hf heig (hr.trans_le ha) y
  have ez : ∑ i : Fin 2, (![v 1, -v 0] i) • f i = 0 := by
    funext y
    simp [Fin.sum_univ_two, heq]
    ring
  have ev : v 1 = 0 := (Fintype.linearIndependent_iff.mp hi _ ez 0)
  apply hi.ne_zero 1
  funext y
  exact (heq 1 y).trans ev

private lemma top_count (h : 0 < γ) (hμ : Uniform μ) (z : S d) {B : ℝ}
    (hB : B ≤ avg μ γ z)
    (large : ∀ {f : S d → ℝ}, Continuous f → ∀ {a : ℝ}, (∀ x, T μ γ f x = a*f x) →
      B < a → ∀ y, f y = ∫ w, f w ∂μ)
    {r : ℝ} (hc : AtLeast μ γ 1 r) : r ≤ avg μ γ z := by
  by_contra! hr
  obtain ⟨f, hi, he⟩ := hc
  obtain ⟨hf, a, ha, heig⟩ := he 0
  have hc' : ∀ y, T μ γ (fun _ => 1) y = avg μ γ z * 1 := by
    intro y
    rw [const_eig hμ z, mul_one]
  have e := pairing h hf continuous_const heig hc'
  simp only [one_mul] at e
  have hn : a ≠ avg μ γ z := (hr.trans_le ha).ne'
  have hv : (∫ w, f 0 w ∂μ) = 0 :=
    (mul_eq_zero.mp (show (a - avg μ γ z) * (∫ w, f 0 w ∂μ) = 0 by
      rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hn)
  apply hi.ne_zero 0
  funext y
  exact (large hf heig (hB.trans_lt (hr.trans_le ha)) y).trans hv

end OMA.S_mo_392271_c2
open OMA.S_mo_392271_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_392271_c2.main := by
  intro γ h
  obtain ⟨c,C,m,hc,hC,hs⟩ := estimates h
  have hp : 0 < profile γ 0 := Real.exp_pos _
  obtain ⟨D,hD⟩ := exists_nat_gt ((2*C + c) / profile γ 0)
  refine ⟨c,C,hc,hC,D,?_⟩
  intro d hd μ _ hμ
  have hlarge := hD.trans_le (Nat.cast_le.mpr hd)
  have hd' : 0 < (d : ℝ) := lt_trans (by positivity) hlarge
  have hd0 : 0 < d := by exact_mod_cast hd'
  let z := axis (⟨0,hd0⟩ : Fin d)
  have hl := lin_bounds h hd' hμ (fun t ht => (hs t ht).1) z
  have hr : |avg μ γ z - profile γ 0| ≤ C / d := by
    have e := remainder h hd' hμ (fun t ht => (hs t ht).2)
      (f := fun _ => 1) continuous_const (M := 1) (by simp) z
    rw [const_eig hμ z] at e
    simpa [mean_zero hμ] using e
  have bound : 2 * (C / d) + c / d < profile γ 0 := by
    rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hd']
    rw [mul_comm (profile γ 0)]
    exact (div_lt_iff₀ hp).mp hlarge
  have hc' : 0 < c / d := by positivity
  have hC' : 0 < C / d := by positivity
  have h1 := (abs_le.mp hr).1
  have ha : C / d ≤ avg μ γ z := by linarith
  have hb : c / d ≤ avg μ γ z := by linarith
  have big : ∀ {f : S d → ℝ}, Continuous f → ∀ {a : ℝ}, (∀ x, T μ γ f x = a*f x) →
      C / d < a → ∀ y, f y = ∫ w, f w ∂μ :=
    fun hf _ he => large_constant h hd' hμ (fun t ht => (hs t ht).2) z hl.2 hf he
  refine ⟨avg μ γ z, hc'.trans_le hb, ?_, const_eig hμ z,
    fun _ => top_count h hμ z ha @big,
    fun _ _ hj => restrict_count hj (lower_count h hd0 hμ z hb hl.1),
    fun _ hj _ hcount => upper_count @big (restrict_count hj hcount)⟩
  simpa [profile] using hr

