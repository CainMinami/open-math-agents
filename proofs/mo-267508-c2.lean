import OMAStatements.S_mo_267508_c2

open OMA.S_mo_267508_c2

private theorem adjust {f : ℝ → ℝ} {x y z : ℝ} (d : HasDerivAt f y x)
    (e : z = y) : HasDerivAt f z x := e.symm ▸ d

private theorem profile {ν : ℝ} (h : 0 < ν) (x : ℝ) :
    HasDerivAt (layer ν) ((layer ν x ^ 2 - 1) / (2 * ν)) x := by
  have d := ((hasDerivAt_id' x).div_const ν).exp
  have p : 1 + Real.exp (x / ν) ≠ 0 := by positivity
  unfold layer
  refine adjust ((d.const_sub 1).div (d.const_add 1) p) ?_
  field_simp
  ring

private theorem stationary {ν : ℝ} (h : 0 < ν) :
    ContDiff ℝ ⊤ (layer ν) ∧ Burgers ν (fun _ => layer ν) := by
  have smooth : ContDiff ℝ ⊤ (layer ν) := by
    unfold layer
    apply ContDiff.div
    · fun_prop
    · fun_prop
    · intro x
      positivity
  have d (x : ℝ) : HasDerivAt (layer ν) (deriv (layer ν) x) x :=
    (profile h x).differentiableAt.hasDerivAt
  have dd (x : ℝ) : HasDerivAt (deriv (layer ν))
      (layer ν x * deriv (layer ν) x / ν) x := by
    have e : deriv (layer ν) = fun y => (layer ν y ^ 2 - 1) / (2 * ν) :=
      funext fun y => (profile h y).deriv
    rw [e]
    have D := ((((profile h x).pow 2).sub_const 1).div_const (2 * ν))
    refine adjust D ?_
    field_simp; ring
  refine ⟨smooth, (show Continuous (deriv (layer ν)) from
    continuous_iff_continuousAt.mpr fun x => (dd x).continuousAt).comp continuous_snd,
    fun _ x _ => (d x).differentiableAt, fun _ _ x _ => (dd x).differentiableAt, ?_⟩
  intro t x c _
  rw [(dd (x + c * t)).deriv]
  have chain := ((d (x + c * t)).comp t (((hasDerivAt_id' t).const_mul c).const_add x))
  refine adjust chain ?_
  field_simp
  ring

private theorem characteristic {u : ℝ → ℝ → ℝ} (hu : Burgers 0 u)
    (x c : ℝ) (hc : u 0 x = c) (t : ℝ) (ht : 0 ≤ t) :
    u t (x + c * t) = c := by
  let a := fun s : ℝ => deriv (u s) (x + c * s)
  have ha : Continuous a := hu.1.comp
    (show Continuous (fun s : ℝ => (s, x + c * s)) by fun_prop)
  let A := fun s : ℝ => ∫ r in (0 : ℝ)..s, a r
  let F := fun s : ℝ => (u s (x + c * s) - c) * Real.exp (A s)
  have D (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F 0 s := by
    have H : HasDerivAt A (a s) s := intervalIntegral.integral_hasDerivAt_right
      (ha.intervalIntegrable 0 s) (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
    refine adjust (((hu.2.2.2 s x c hs).sub_const c).mul H.exp) ?_
    dsimp [a]
    ring
  have eq : F t = F 0 := by
    apply (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun s hs => (D s hs).differentiableAt.differentiableWithinAt) _ ht (show (0 : ℝ) ≤ 0 from le_rfl)
    intro s hs
    rw [(D s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Ici _ s hs)]
    simp
  simpa [F, hc, Real.exp_ne_zero, sub_eq_zero] using eq

theorem OMA.solution : type_of% @OMA.S_mo_267508_c2.main := by
  intro ν h
  refine ⟨stationary h, ?_⟩
  rintro ⟨u, h0, hu⟩
  let c := layer ν 1
  have neg : c < 0 := div_neg_of_neg_of_pos
    (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by positivity))) (by positivity)
  let t := -(1 / c)
  have ht : 0 ≤ t := neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one neg.le)
  have z := characteristic hu 0 0 (by rw [h0]; simp [layer]) t ht
  have o := characteristic hu 1 c (by rw [h0]) t ht
  have cross : 1 + c * t = 0 := by
    dsimp [t]
    have := neg.ne
    field_simp
    ring
  rw [cross] at o
  simp only [zero_mul, add_zero] at z
  exact neg.ne (o.symm.trans z)
