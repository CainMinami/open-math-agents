import OMAStatements.S_mo_346150_c2

/-!
在穿孔平面上取光滑右端 64 / (x² + y²)² + 1 - x²。
它在单位方形 [-1,1]² 内为正，在远处取负值。
若存在经典解，则沿避开原点的每条水平或竖直截线，相应的纯二阶导数
处处非零，因而不变号。其绝对值的积分由两端的一阶导数之差控制。
这使两个纯二阶导数的绝对值在 [t,2t]² 上的积分之和至多为 C t。
另一方面，行列式方程给出的下界为 1。
-/

open MeasureTheory Set
open scoped ContDiff Topology

namespace PuncturedPlane

noncomputable section

private abbrev J := Icc (-1 : ℝ) 1
private abbrev side (t : ℝ) := Icc t (2 * t)
private abbrev box (t : ℝ) := side t ×ˢ side t

private lemma slice_estimate {g h : ℝ → ℝ} (hc : ContinuousOn h J)
    (hn : ∀ y ∈ J, h y ≠ 0) (hd : ∀ y ∈ J, HasDerivAt g (h y) y)
    {t : ℝ} (ht : 0 < t) (ht' : 2 * t ≤ 1) :
    (∫ y in side t, |h y|) ≤ |g 1 - g (-1)| := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have sub : side t ⊆ J := Icc_subset_Icc (by linarith) ht'
  have ft : (∫ y in J, h y) = g 1 - g (-1) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by rw [uIcc_of_le hab]; exact hd) (hc.intervalIntegrable_of_Icc hab)
  refine le_trans (b := ∫ y in J, |h y|)
    (setIntegral_mono_set hc.abs.integrableOn_Icc
      (ae_of_all _ fun y => abs_nonneg (h y)) sub.eventuallyLE) ?_
  rw [← ft]
  by_cases hp : ∀ y ∈ J, 0 ≤ h y
  · rw [setIntegral_congr_fun measurableSet_Icc (show EqOn (fun y => |h y|) h J from
      fun y hy => abs_of_nonneg (hp y hy))]
    exact le_abs_self _
  · push Not at hp
    obtain ⟨a, ha, hneg⟩ := hp
    have hm : ∀ y ∈ J, h y ≤ 0 := by
      intro y hy
      by_contra! hpos
      obtain ⟨z, hz, he⟩ := isPreconnected_Icc.intermediate_value ha hy hc
        (show (0 : ℝ) ∈ Icc (h a) (h y) from ⟨hneg.le, hpos.le⟩)
      exact hn z hz he
    rw [setIntegral_congr_fun measurableSet_Icc
      (show EqOn (fun y => |h y|) (fun y => -h y) J from fun y hy => abs_of_nonpos (hm y hy)),
      integral_neg]
    exact neg_le_abs _

private lemma square_estimate (g h : ℝ × ℝ → ℝ)
    (hg : ∀ y : ℝ, y ≠ 0 → ContinuousOn (fun x => g (x, y)) (Icc 0 1))
    (hc : ∀ p, 0 < p.1 → ContinuousAt h p)
    (hn : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ J, h (x, y) ≠ 0)
    (hd : ∀ x : ℝ, 0 < x → ∀ y : ℝ, HasDerivAt (fun z => g (x, z)) (h (x, y)) y) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → 2 * t ≤ 1 →
      IntegrableOn (fun p => |h p|) (box t) ∧
      (∫ p in box t, |h p|) ≤ t * C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hg 1 one_ne_zero).sub (hg (-1) (by norm_num)))
  refine ⟨C, ?_⟩
  intro t ht ht'
  have hi : IntegrableOn (fun p => |h p|) (box t) := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact fun p hp => (hc p (ht.trans_le hp.1.1)).abs.continuousWithinAt
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod, setIntegral_prod _ (μ := volume) (ν := volume) hi]
  have hi' : Integrable (fun p : ℝ × ℝ => |h p|)
      ((volume.restrict (side t)).prod (volume.restrict (side t))) := by
    rw [Measure.prod_restrict]
    exact hi
  calc
    _ ≤ ∫ _x in side t, C := by
      refine setIntegral_mono_on hi'.integral_prod_left continuousOn_const.integrableOn_Icc
        measurableSet_Icc ?_
      intro x hx
      have hxl := ht.trans_le hx.1
      have hxu := hx.2.trans ht'
      have cont : ContinuousOn (fun y => h (x, y)) J := fun y _ =>
        ((hc (x, y) hxl).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
      apply (slice_estimate cont (hn x ⟨hxl, hxu⟩) (fun y _ => hd x hxl y) ht ht').trans
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using hC x ⟨hxl.le, hxu⟩
    _ = t * C := by
      rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ 2 * t - t),
        smul_eq_mul]
      ring

private abbrev E := Fin 2 → ℝ

private def rhs (z : E) : ℝ := 64 / (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 1 - z 0 ^ 2

private lemma radius_pos {z : E} (hz : z ≠ 0) : 0 < z 0 ^ 2 + z 1 ^ 2 := by
  by_contra! he
  apply hz
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

private lemma rhs_smooth : ContDiffOn ℝ ∞ rhs {0}ᶜ := by
  have h0 : ContDiffOn ℝ ∞ (fun z : E => z 0) {0}ᶜ := (contDiff_apply ℝ ℝ 0).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun z : E => z 1) {0}ᶜ := (contDiff_apply ℝ ℝ 1).contDiffOn
  exact ((contDiffOn_const.div (((h0.pow 2).add (h1.pow 2)).pow 2)
    (fun z hz => (sq_pos_of_pos (radius_pos hz)).ne')).add contDiffOn_const).sub (h0.pow 2)

private lemma rhs_pos {z : E} (hz : z ≠ 0) (hx : z 0 ∈ J) : 0 < rhs z := by
  have hr := radius_pos hz
  unfold rhs
  have hp : 0 < 64 / (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by positivity
  nlinarith [hx.1, hx.2]

private def e (i : Fin 2) : E := Pi.single i 1

private def diag (u : E → ℝ) (i : Fin 2) (z : E) : ℝ :=
  fderiv ℝ (fderiv ℝ u) z (e i) (e i)

/- 让第二个参数沿第 i 个坐标方向变化，统一处理两种截线。 -/
private def coords (i : Fin 2) (p : ℝ × ℝ) : E :=
  if i = 0 then ![p.2, p.1] else ![p.1, p.2]

private lemma coords_cont (i : Fin 2) : Continuous (coords i) := by
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [coords] <;> fun_prop

private lemma coords_ne (i : Fin 2) {p : ℝ × ℝ} (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    coords i p ≠ 0 := by
  intro he
  have ha := congrFun he 0
  have hb := congrFun he 1
  fin_cases i <;> simp [coords] at ha hb <;> tauto

private lemma coords_deriv (i : Fin 2) (x y : ℝ) :
    HasDerivAt (fun s => coords i (x, s)) (e i) y := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [coords, e] <;>
    first | exact hasDerivAt_id' y | exact hasDerivAt_const y x

private def weight (u : E → ℝ) (i : Fin 2) (p : ℝ × ℝ) : ℝ :=
  |diag u i (coords i p)|

private lemma upper {u : E → ℝ} (hu : ∀ z ≠ 0, ContDiffAt ℝ 2 u z)
    (hprod : ∀ z ≠ 0, rhs z ≤ diag u 0 z * diag u 1 z) (i : Fin 2) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → 2 * t ≤ 1 →
      IntegrableOn (weight u i) (box t) ∧ (∫ p in box t, weight u i p) ≤ t * C := by
  have du (z : E) (hz : z ≠ 0) : ContDiffAt ℝ 1 (fderiv ℝ u) z :=
    (hu z hz).fderiv_right (by norm_num)
  apply square_estimate (fun p => fderiv ℝ u (coords i p) (e i))
    (fun p => diag u i (coords i p))
  · intro y hy x _
    have hn : coords i (x, y) ≠ 0 := coords_ne i (Or.inr hy)
    have hc := (du _ hn).continuousAt.comp (coords_cont i).continuousAt
    exact ((hc.comp (f := fun s : ℝ => (s, y))
      (continuousAt_id.prodMk_nhds continuousAt_const)).clm_apply
      continuousAt_const).continuousWithinAt
  · intro p hp
    have hn : coords i p ≠ 0 := coords_ne i (Or.inl hp.ne')
    have hh := (du _ hn).continuousAt_fderiv (by norm_num)
    exact ((hh.comp (coords_cont i).continuousAt).clm_apply continuousAt_const).clm_apply
      continuousAt_const
  · intro x hx y hy
    have hn : coords i (x, y) ≠ 0 := coords_ne i (Or.inl hx.1.ne')
    have hJ : coords i (x, y) 0 ∈ J := by
      have hx' : x ∈ J := ⟨by linarith [hx.1], hx.2⟩
      fin_cases i <;> simp [coords] <;> assumption
    have hp := (rhs_pos hn hJ).trans_le (hprod _ hn)
    intro he
    fin_cases i <;> simp at he <;> simp [he] at hp
  · intro x hx y
    have hn : coords i (x, y) ≠ 0 := coords_ne i (Or.inl hx.ne')
    have hcomp := ((du _ hn).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      (f := fun s => coords i (x, s)) y (coords_deriv i x y)
    simpa only [Function.comp_def, map_zero, add_zero, diag] using
      hcomp.clm_apply (hasDerivAt_const y (e i))

private lemma rhs_lower {t : ℝ} (ht : 0 < t) (ht' : 2 * t ≤ 1) {z : E}
    (hx : z 0 ∈ side t) (hy : z 1 ∈ side t) :
    (1 / t ^ 2) ^ 2 ≤ rhs z := by
  have hx0 := ht.trans_le hx.1
  have hy0 := ht.trans_le hy.1
  have hr : 0 < z 0 ^ 2 + z 1 ^ 2 := by positivity
  have hr' : z 0 ^ 2 + z 1 ^ 2 ≤ 8 * t ^ 2 := by
    nlinarith [pow_le_pow_left₀ hx0.le hx.2 2, pow_le_pow_left₀ hy0.le hy.2 2]
  calc
    _ ≤ 64 / (z 0 ^ 2 + z 1 ^ 2) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_left₀ hr.le hr' 2]
    _ ≤ rhs z := by
      unfold rhs
      nlinarith [pow_le_pow_left₀ hx0.le (hx.2.trans ht') 2]

private lemma lower_point {u : E → ℝ}
    (hprod : ∀ z ≠ 0, rhs z ≤ diag u 0 z * diag u 1 z)
    {t : ℝ} (ht : 0 < t) (ht' : 2 * t ≤ 1) (p : ℝ × ℝ) (hp : p ∈ box t) :
    1 / t ^ 2 ≤ weight u 0 p.swap + weight u 1 p := by
  let z := coords 1 p
  have hn : z ≠ 0 := coords_ne 1 (Or.inl (ht.trans_le hp.1.1).ne')
  have hlo : (1 / t ^ 2) ^ 2 ≤ diag u 0 z * diag u 1 z :=
    (rhs_lower ht ht' hp.1 hp.2 (z := z)).trans (hprod _ hn)
  change 1 / t ^ 2 ≤ |diag u 0 z| + |diag u 1 z|
  have hab := hlo.trans (le_abs_self _)
  rw [abs_mul] at hab
  have ha := abs_nonneg (diag u 0 z)
  have hb := abs_nonneg (diag u 1 z)
  by_contra! he
  have hsq := pow_lt_pow_left₀ he (add_nonneg ha hb) (by norm_num : (2 : ℕ) ≠ 0)
  nlinarith [mul_nonneg ha hb, sq_nonneg |diag u 0 z|, sq_nonneg |diag u 1 z|]

private lemma lower {u : E → ℝ}
    (hprod : ∀ z ≠ 0, rhs z ≤ diag u 0 z * diag u 1 z)
    {t : ℝ} (ht : 0 < t) (ht' : 2 * t ≤ 1)
    (hA : IntegrableOn (weight u 0) (box t)) (hB : IntegrableOn (weight u 1) (box t)) :
    1 ≤ (∫ p in box t, weight u 0 p) + ∫ p in box t, weight u 1 p := by
  have hswap : IntegrableOn (fun p => weight u 0 p.swap) (box t) := by
    unfold IntegrableOn box at hA ⊢
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hA ⊢
    exact hA.swap
  have area : volume.real (box t) = t * t := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    change volume.real (side t) * volume.real (side t) = _
    rw [Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ 2 * t - t)]
    ring
  calc
    1 = ∫ _p in box t, (1 / t ^ 2) := by
      rw [setIntegral_const, area, smul_eq_mul]
      field_simp
    _ ≤ ∫ p in box t, weight u 0 p.swap + weight u 1 p := by
      refine setIntegral_mono_on ?_ (hswap.add hB) (measurableSet_Icc.prod measurableSet_Icc)
        (lower_point hprod ht ht')
      exact continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    _ = _ := by
      rw [integral_add hswap hB, Measure.volume_eq_prod,
        setIntegral_prod_swap (side t) (side t) (weight u 0)]

private lemma impossible {u : E → ℝ} (hu : ∀ z ≠ 0, ContDiffAt ℝ 2 u z)
    (hprod : ∀ z ≠ 0, rhs z ≤ diag u 0 z * diag u 1 z) : False := by
  obtain ⟨A, hA⟩ := upper hu hprod 0
  obtain ⟨B, hB⟩ := upper hu hprod 1
  let t := 1 / (|A + B| + 2)
  have ht : 0 < t := by unfold t; positivity
  have he : t * (|A + B| + 2) = 1 := by unfold t; field_simp
  have ht' : 2 * t ≤ 1 := by nlinarith [mul_nonneg ht.le (abs_nonneg (A + B))]
  obtain ⟨hiA, heA⟩ := hA t ht ht'
  obtain ⟨hiB, heB⟩ := hB t ht ht'
  have hlo := (lower hprod ht ht' hiA hiB).trans (add_le_add heA heB)
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (A + B)) ht.le]

/- 同时给出右端取正值和负值的域内见证。 -/
private theorem counterexample :
    ∃ f : E → ℝ, ContDiffOn ℝ ∞ f {0}ᶜ ∧
      (∃ a : E, a ≠ 0 ∧ 0 < f a) ∧ (∃ b : E, b ≠ 0 ∧ f b < 0) ∧
      ¬ ∃ u : E → ℝ, ContDiffOn ℝ 2 u {0}ᶜ ∧ ∀ z ∈ ({0}ᶜ : Set E),
        (Matrix.of fun i j : Fin 2 => fderiv ℝ (fderiv ℝ u) z (e i) (e j)).det = f z := by
  refine ⟨rhs, rhs_smooth, ⟨![1, 0], ?_, ?_⟩, ⟨![4, 0], ?_, ?_⟩, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · norm_num [rhs]
  · intro h
    have := congrFun h 0
    norm_num at this
  · norm_num [rhs]
  rintro ⟨u, hu, hdet⟩
  have hc (z : E) (hz : z ≠ 0) : ContDiffAt ℝ 2 u z :=
    hu.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)
  apply impossible hc
  intro z hz
  have hs := (hc z hz).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    (e 1) (e 0)
  have h := hdet z hz
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.of_apply, hs] at h
  unfold diag
  rw [← h]
  exact sub_le_self _ (mul_self_nonneg _)

end

end PuncturedPlane

open PuncturedPlane in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346150_c2.main) := by
  intro h
  have hr : 1 < Module.rank ℝ E := Module.one_lt_rank_of_one_lt_finrank (by
    simp [E])
  obtain ⟨f, hf, _, _, hno⟩ := counterexample
  exact hno (h 2 le_rfl {0}ᶜ isClosed_singleton.isOpen_compl
    (isConnected_compl_singleton_of_one_lt_rank hr 0) f hf)
