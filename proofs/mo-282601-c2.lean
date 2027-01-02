import OMAStatements.S_mo_282601_c2

open OMA.S_mo_282601_c2 Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

private theorem timeDeriv (f : Tube → ℝ) (t : ℝ) (x : Plane)
    (h : ContDiffAt ℝ 1 f (t, x)) :
    HasDerivAt (fun s => f (s, x)) (fderiv ℝ f (t, x) (1, 0)) t :=
  (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

/-- 在零截面的紧片上，从局部 C¹ 正则性推出一致的时间区间和可积控制。 -/
private theorem integralVariation {s : Set Plane} (hs : MeasurableSet s)
    (hc : IsCompact (closure s)) (f : Tube → ℝ) (v : Plane → ℝ)
    (hf : ∀ x ∈ closure s, ContDiffAt ℝ 1 f (0, x))
    (hv : ∀ x ∈ closure s, HasDerivAt (fun t => f (t, x)) (v x) 0) :
    HasDerivAt (fun t => ∫ x in s, f (t, x)) (∫ x in s, v x) 0 := by
  let U := {q : Tube | ContDiffAt ℝ 1 f q}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun q hq =>
    (show ContDiffAt ℝ 1 f q from hq).eventually (by simp)
  have hsub : ({0} : Set ℝ) ×ˢ closure s ⊆ U := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain rfl : t = 0 := ht
    exact hf x hx
  obtain ⟨u, w, hu, _, hu0, hw, huw⟩ :=
    generalized_tube_lemma isCompact_singleton hc hU hsub
  obtain ⟨r, hr, hru⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (hu0 (mem_singleton (0 : ℝ))))
  let I := Metric.closedBall (0 : ℝ) r
  have hI : I ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds _ hr
  have good : ∀ q ∈ I ×ˢ closure s, ContDiffAt ℝ 1 f q :=
    fun _ hq => huw ⟨hru hq.1, hw hq.2⟩
  let d := fun q : Tube => fderiv ℝ f q (1, 0)
  have hd : ContinuousOn d (I ×ˢ closure s) := by
    intro q hq
    exact (((good q hq).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) r).prod hc).exists_bound_of_continuousOn hd
  have hi : ∀ t ∈ I, IntegrableOn (fun x => f (t, x)) s := by
    intro t ht
    have hcont : ContinuousOn (fun x => f (t, x)) (closure s) := by
      intro x hx
      exact ((good (t, x) ⟨ht, hx⟩).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact (hcont.integrableOn_compact hc).mono_set subset_closure
  have hi' : IntegrableOn (fun x => d (0, x)) s := by
    have hcont : ContinuousOn (fun x => d (0, x)) (closure s) :=
      hd.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hx => ⟨mem_of_mem_nhds hI, hx⟩)
    exact (hcont.integrableOn_compact hc).mono_set subset_closure
  have hconst : IntegrableOn (fun _ : Plane => C) s :=
    (continuousOn_const.integrableOn_compact hc).mono_set subset_closure
  have heq : (∫ x in s, v x) = ∫ x in s, d (0, x) := by
    apply setIntegral_congr_fun hs
    intro x hx
    exact (hv x (subset_closure hx)).unique (timeDeriv f 0 x (hf x (subset_closure hx)))
  rw [heq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict s) (F := fun t x => f (t, x)) (F' := fun t x => d (t, x))
    (bound := fun _ => C) hI ?_ (hi 0 (mem_of_mem_nhds hI)) hi'.aestronglyMeasurable
    ?_ hconst ?_).2
  · exact Filter.eventually_of_mem hI fun t ht => (hi t ht).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact fun t ht => hC (t, x) ⟨ht, subset_closure hx⟩
  · filter_upwards [ae_restrict_mem hs] with x hx
    exact fun t ht => timeDeriv f t x (good (t, x) ⟨ht, subset_closure hx⟩)

private theorem smoothDu {f : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (du f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem smoothDv {f : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (dv f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem smoothDet3 {a b c d e f g h i : Plane → ℝ} {x : Plane}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : ContDiffAt ℝ ∞ d x) (he : ContDiffAt ℝ ∞ e x) (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (hh : ContDiffAt ℝ ∞ h x) (hi : ContDiffAt ℝ ∞ i x) :
    ContDiffAt ℝ ∞ (fun y => det3 (a y) (b y) (c y) (d y) (e y) (f y) (g y) (h y) (i y)) x :=
  ((ha.mul ((he.mul hi).sub (hf.mul hh))).sub
    (hb.mul ((hd.mul hi).sub (hf.mul hg)))).add (hc.mul ((hd.mul hh).sub (he.mul hg)))

private theorem smoothK (P : Patch) (x : Plane) (h : P.Regular (0, x)) :
    ContDiffAt ℝ ∞ P.K x := by
  have hz : ContDiffAt ℝ ∞ (fun y : Plane => ((0 : ℝ), y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hE : ContDiffAt ℝ ∞ (fun y => P.E (0, y)) x := h.1.comp x hz
  have hF : ContDiffAt ℝ ∞ (fun y => P.F (0, y)) x := h.2.1.comp x hz
  have hG : ContDiffAt ℝ ∞ (fun y => P.G (0, y)) x := h.2.2.1.comp x hz
  have a := smoothDet3
    ((((smoothDu (smoothDv hF)).sub ((smoothDv (smoothDv hE)).div_const 2))).sub
      ((smoothDu (smoothDu hG)).div_const 2))
    ((smoothDu hE).div_const 2) ((smoothDu hF).sub ((smoothDv hE).div_const 2))
    ((smoothDv hF).sub ((smoothDu hG).div_const 2)) hE hF
    ((smoothDv hG).div_const 2) hF hG
  have b := smoothDet3 (contDiffAt_const (c := (0 : ℝ)))
    ((smoothDv hE).div_const 2) ((smoothDu hG).div_const 2)
    ((smoothDv hE).div_const 2) hE hF
    ((smoothDu hG).div_const 2) hF hG
  exact (a.sub b).div (((hE.mul hG).sub (hF.pow 2)).pow 2)
    (pow_ne_zero 2 h.2.2.2.2.ne')

private theorem smoothDensity (P : Patch) (x : Plane) (h : P.Regular (0, x))
    (V : Plane → ℝ) (hv : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ 1 (fun q : Tube => P.density V q.1 q.2) (0, x) := by
  let w : Tube → Tube := fun q => (q.1 * V q.2, q.2)
  have hs : ContDiffAt ℝ ∞ (@Prod.snd ℝ Plane) (0, x) := contDiffAt_snd
  have ht : ContDiffAt ℝ ∞ (@Prod.fst ℝ Plane) (0, x) := contDiffAt_fst
  have hw : ContDiffAt ℝ ∞ w (0, x) := (ht.mul (hv.comp _ hs)).prodMk hs
  have hw0 : w (0, x) = (0, x) := by simp [w]
  have hw' : P.Regular (w (0, x)) := hw0.symm ▸ h
  have hu := (smoothDu hv).comp _ hs
  have hv' := (smoothDv hv).comp _ hs
  have hE := (hw'.1.comp _ hw).add ((ht.pow 2).mul (hu.pow 2))
  have hG := (hw'.2.2.1.comp _ hw).add ((ht.pow 2).mul (hv'.pow 2))
  have hF := (hw'.2.1.comp _ hw).add ((ht.pow 2).mul (hu.mul hv'))
  refine (((hE.mul hG).sub (hF.pow 2)).sqrt ?_).of_le (by simp)
  simpa [Function.comp_def, w, Patch.det] using h.2.2.2.2.ne'

/-- 法向图的每个度量系数都多出二次项，该项在零时刻的导数消失。 -/
private theorem coeffVariation (f : Tube → ℝ) (x : Plane) (v c : ℝ)
    (h : ContDiffAt ℝ ∞ f (0, x)) :
    HasDerivAt (fun t => f (t * v, x) + t ^ 2 * c) (dz f x * v) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hv : HasDerivAt (fun t => t * v) v 0 := by simpa using ht.mul_const v
  have hq : HasDerivAt (fun t : ℝ => t ^ 2 * c) 0 0 := by
    simpa using (ht.fun_pow 2).mul_const c
  have hf := (timeDeriv f 0 x (h.of_le (by simp))).comp_of_eq 0 hv (by simp)
  simpa only [add_zero, Function.comp_def, dz] using hf.fun_add hq

private theorem densityVariation (P : Patch) (x : Plane) (h : P.Regular (0, x))
    (V : Plane → ℝ) :
    HasDerivAt (fun t => P.density V t x) (-(V x * P.H x * Real.sqrt (P.det (0, x)))) 0 := by
  have e := coeffVariation P.E x (V x) (du V x ^ 2) h.1
  have g := coeffVariation P.G x (V x) (dv V x ^ 2) h.2.2.1
  have f := coeffVariation P.F x (V x) (du V x * dv V x) h.2.1
  have hdet := (e.fun_mul g).fun_sub (f.fun_pow 2)
  have hp : 0 < P.det (0, x) := h.2.2.2.2
  have hd := hdet.sqrt (by simpa [Patch.det] using hp.ne')
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] at hd
  convert hd using 1
  · rfl
  unfold Patch.H
  unfold Patch.det at hp ⊢
  generalize P.E (0, x) * P.G (0, x) - P.F (0, x) ^ 2 = D at hp ⊢
  have hs := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

private theorem patchVariation (P : Patch) (s : Set Plane)
    (hs : MeasurableSet s) (hc : IsCompact (closure s))
    (h : ∀ x ∈ closure s, P.Regular (0, x)) :
    HasDerivAt (fun t => ∫ x in s, P.density P.K t x)
      (-(∫ x in s, P.K x * P.H x * Real.sqrt (P.det (0, x)))) 0 := by
  rw [← integral_neg]
  exact integralVariation hs hc (fun q => P.density P.K q.1 q.2)
    (fun x => -(P.K x * P.H x * Real.sqrt (P.det (0, x))))
    (fun x hx => smoothDensity P x (h x hx) P.K (smoothK P x (h x hx)))
    (fun x hx => densityVariation P x (h x hx) P.K)

theorem OMA.solution : type_of% @OMA.S_mo_282601_c2.main := by
  intro S _ _ _ _ _ _ g hg n D
  obtain ⟨ε, hε, hg⟩ := hg
  have h := (hg 0 (by simpa using hε)).2
  unfold graphArea integralKH
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum fun i _ =>
    patchVariation (coords g (D.chart i)) (D.piece i) (D.measurable i) (D.compact i)
      (fun x hx => h _ (D.valid i) x (D.inside i hx))

end
