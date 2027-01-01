import OMAStatements.S_mo_230748_c2
open OMA.S_mo_230748_c2 Filter Topology
noncomputable section

private def r (t : ℝ) := Real.sqrt (1 + t^4)
private theorem rn (t : ℝ) : r t ≠ 0 := by unfold r; positivity

private theorem de (t : ℝ) : HasDerivAt elliptic (1 / r t) t := by
  have hc : Continuous (fun s : ℝ => 1 / Real.sqrt (1 + s^4)) :=
    continuous_const.div (by fun_prop) (fun s => rn s)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private def g (a b t : ℝ) := a * Real.exp (1 * elliptic t) + b * Real.exp (-1 * elliptic t)
private def p (a b t : ℝ) := g a (-b) t / r t
private def q (a b t : ℝ) := (g a b t - 2*t^3*p a b t) / (1+t^4)

private theorem dg (a b t : ℝ) : HasDerivAt (g a b) (p a b t) t := by
  convert ((((de t).const_mul 1).exp.const_mul a).add
    (((de t).const_mul (-1)).exp.const_mul b)) using 1 <;> try rfl
  unfold p g
  ring

private theorem dp (a b t : ℝ) : HasDerivAt (p a b) (q a b t) t := by
  have hr : HasDerivAt r (2*t^3 / r t) t := by
    convert (((hasDerivAt_id' t).pow 4).const_add 1).sqrt (by change 1 + t^4 ≠ 0; positivity) using 1 <;> try rfl
    unfold r
    simp only [Pi.pow_apply]
    ring
  convert (dg a (-b) t).div hr (rn t) using 1 <;> try rfl
  have hs : r t ^ 2 = 1+t^4 := Real.sq_sqrt (by positivity)
  unfold q p
  rw [neg_neg, hs, div_mul_cancel₀ _ (rn t)]
  ring

private theorem dx (a b x y : ℝ) :
    HasDerivAt (fun z => g a b (z/y)) (p a b (x/y) * (1/y)) x :=
  (dg a b _).comp x ((hasDerivAt_id' x).div_const y)

private theorem dy (a b x y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun z => g a b (x/z)) (p a b (x/y) * (-x/y^2)) y := by
  have h : HasDerivAt (fun z => x/z) (-x/y^2) y := by
    convert (hasDerivAt_const y x).div (hasDerivAt_id' y) hy using 1 <;> try rfl
    ring
  exact (dg a b _).comp y h

private theorem ode (a b t : ℝ) :
    g a b t = (1+t^4)*q a b t + 2*t^3*p a b t := by
  unfold q
  rw [mul_div_cancel₀ _ (show 1+t^4 ≠ 0 by positivity)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_230748_c2.main := by
  refine ⟨?_, fun x y _ => Real.exp_pos _, ?_⟩
  · intro a b x y hy
    change DifferentiableAt ℝ (deriv (fun z => g a b (z/y))) x ∧
      DifferentiableAt ℝ (deriv (fun z => g a b (x/z))) y ∧
      g a b (x/y) = y^2 * deriv (deriv (fun z => g a b (z/y))) x +
        x^2 * deriv (deriv (fun z => g a b (x/z))) y
    have hx := (((dp a b (x/y)).comp x ((hasDerivAt_id' x).div_const y)).mul_const
      (1/y)).congr_of_eventuallyEq
        (show deriv (fun z => g a b (z/y)) =ᶠ[𝓝 x] _ from
          Eventually.of_forall fun z => (dx a b z y).deriv)
    have h : HasDerivAt (fun z => x/z) (-x/y^2) y := by
      convert (hasDerivAt_const y x).div (hasDerivAt_id' y) hy using 1 <;> try rfl
      ring
    have hh := (hasDerivAt_const y (-x)).div ((hasDerivAt_id' y).pow 2) (pow_ne_zero 2 hy)
    have hv := (((dp a b (x/y)).comp y h).mul hh).congr_of_eventuallyEq
      (show deriv (fun z => g a b (x/z)) =ᶠ[𝓝 y] _ from by
        filter_upwards [eventually_ne_nhds hy] with z hz
        exact (dy a b x z hz).deriv)
    refine ⟨hx.differentiableAt, hv.differentiableAt, ?_⟩
    rw [hx.deriv, hv.deriv, ode]
    simp only [Function.comp_apply, Pi.pow_apply, Pi.div_apply]
    field_simp
    ring
  · have h := (dx 1 0 0 1).deriv
    simpa [g, p, wave, elliptic, r] using h
