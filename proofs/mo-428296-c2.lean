import OMAStatements.S_mo_428296_c2

/-!
For a real vector field (U,V)/(U²+V²), measure outward flux along the
circles (X,Y) of radius r and center (w(1-r²),0). The field has zero
divergence wherever defined. In coordinates this gives ∂r P = ∂t Q
by the quotient rule and the symmetry lemma flip. Two applications of
the fundamental theorem of calculus and Fubini show that the integral
of P is independent of r, since Q is periodic in t. Divided differences
give the limiting flux density 1/(1+w) as the circles contract to (w,0).
-/

open Real Set MeasureTheory OMA.S_mo_428296_c2
noncomputable section
namespace RealFlux

def X (w r t : ℝ) := w * (1 - r^2) + r * cos t
def Y (r t : ℝ) := r * sin t
def U (a x y : ℝ) := x - a * exp (-x) * cos y
def V (a x y : ℝ) := y + a * exp (-x) * sin y
def D (a x y : ℝ) := U a x y ^ 2 + V a x y ^ 2

lemma root (a : ℝ) (ha : 0 < a) (he : a < exp 1) :
    ∃ w ∈ Ioo (0 : ℝ) 1, w * exp w = a ∧ ∀ z : ℝ, z * exp z = a → z = w := by
  obtain ⟨w, hw, eq⟩ := intermediate_value_Ioo (f := fun x : ℝ => x * exp x)
    zero_le_one (by fun_prop) (show a ∈ Ioo (0 * exp 0) (1 * exp 1) by simpa using And.intro ha he)
  refine ⟨w, hw, eq, fun z hz => ?_⟩
  change w * exp w = a at eq
  have hz' : 0 < z := pos_of_mul_pos_left (hz.symm ▸ ha : 0 < z * exp z) (exp_pos z).le
  have mono : StrictMonoOn (fun x : ℝ => x * exp x) (Ioi 0) := by
    intro x hx y hy h
    change 0 < x at hx
    change 0 < y at hy
    change x * exp x < y * exp y
    gcongr
  exact mono.injOn hz' hw.1 (hz.trans eq.symm)

variable {a w r : ℝ}

lemma regular (ha : 0 < a) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ z : ℝ, z * exp z = a → z = w) (hr : r ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    D a (X w r t) (Y r t) ≠ 0 := by
  let x := X w r t
  let y := Y r t
  intro h
  change U a x y ^ 2 + V a x y ^ 2 = 0 at h
  have h1 : U a x y = 0 := by nlinarith [sq_nonneg (V a x y)]
  have h2 : V a x y = 0 := by nlinarith [sq_nonneg (U a x y)]
  have hy : |y| ≤ 1 := by
    dsimp [y, Y]
    rw [abs_mul, abs_of_pos hr.1]
    exact mul_le_one₀ hr.2 (abs_nonneg _) (abs_sin_le_one _)
  have hy0 : y = 0 := by
    unfold V at h2
    have hp := mul_pos ha (exp_pos (-x))
    rcases lt_trichotomy y 0 with hh|hh|hh
    · have hs := sin_neg_of_neg_of_neg_pi_lt hh (by linarith [(abs_le.mp hy).1, pi_gt_three])
      linarith [mul_neg_of_pos_of_neg hp hs]
    · exact hh
    · have hs := sin_pos_of_pos_of_lt_pi hh (by linarith [(abs_le.mp hy).2, pi_gt_three])
      linarith [mul_pos hp hs]
  have hx : x = w := by
    apply hu
    simp only [U, hy0, cos_zero, mul_one, exp_neg] at h1
    rw [← div_eq_mul_inv] at h1
    exact (eq_div_iff (exp_pos x).ne').mp (sub_eq_zero.mp h1)
  have ht := (mul_eq_zero.mp hy0).resolve_left hr.1.ne'
  have hc : cos t = w * r := by
    apply mul_left_cancel₀ hr.1.ne'
    dsimp [x, X] at hx
    nlinarith
  have hp : 0 < w * r := mul_pos hw.1 hr.1
  have hl : w * r < 1 := by nlinarith [hw.1, hw.2, hr.2]
  have htr := sin_sq_add_cos_sq t
  rw [ht, hc] at htr
  nlinarith

/- The rate of change of the flux is symmetric in the two directions.
This is a polynomial calculation after the quotient rule. -/
def flux (a x y h k : ℝ) := (U a x y * k - V a x y * h) / D a x y

def rate (u v b c h k i j m n : ℝ) :=
  let du := b*i + c*j
  let dv := b*j - c*i
  ((du*k + u*n - (dv*h + v*m)) * (u^2 + v^2) -
    (u*k - v*h) * (2*u*du + 2*v*dv)) / (u^2 + v^2)^2

lemma flip (u v b c h k i j m n : ℝ) :
    rate u v b c h k i j m n = rate u v b c i j h k m n := by
  unfold rate
  ring

def changeRate (a x y h k i j m n : ℝ) :=
  rate (U a x y) (V a x y) (1 + a * exp (-x) * cos y) (a * exp (-x) * sin y)
    h k i j m n

lemma flux_deriv {x y h k : ℝ → ℝ} {s i j m n : ℝ}
    (hx : HasDerivAt x i s) (hy : HasDerivAt y j s)
    (hh : HasDerivAt h m s) (hk : HasDerivAt k n s) (hd : D a (x s) (y s) ≠ 0) :
    HasDerivAt (fun t => flux a (x t) (y t) (h t) (k t))
      (changeRate a (x s) (y s) (h s) (k s) i j m n) s := by
  have he := hx.neg.exp.const_mul a
  have hu := hx.fun_sub (he.fun_mul hy.cos)
  have hv := hy.fun_add (he.fun_mul hy.sin)
  have H := ((hu.fun_mul hk).fun_sub (hv.fun_mul hh)).fun_div
    ((hu.fun_pow 2).fun_add (hv.fun_pow 2)) hd
  unfold flux changeRate rate D U V
  convert H using 1
  all_goals first | rfl | (simp only [Pi.neg_apply]; ring)

def P (a w r t : ℝ) := flux a (X w r t) (Y r t) (r * -sin t) (r * cos t)
def Q (a w r t : ℝ) := flux a (X w r t) (Y r t) (cos t - 2*w*r) (sin t)
def R (a w r t : ℝ) := changeRate a (X w r t) (Y r t)
  (r * -sin t) (r * cos t) (cos t - 2*w*r) (sin t) (-sin t) (cos t)

lemma drP (t : ℝ) (hd : D a (X w r t) (Y r t) ≠ 0) :
    HasDerivAt (fun s => P a w s t) (R a w r t) r := by
  have hx : HasDerivAt (fun s => X w s t) (cos t - 2*w*r) r := by
    unfold X
    convert ((((hasDerivAt_id' r).fun_pow 2).const_sub 1).const_mul w).fun_add
      ((hasDerivAt_id' r).mul_const (cos t)) using 1
    all_goals first | rfl | ring
  have hm (b : ℝ) : HasDerivAt (fun s => s*b) b r := by
    simpa using (hasDerivAt_id' r).mul_const b
  exact flux_deriv hx (hm (sin t)) (hm (-sin t)) (hm (cos t)) hd

lemma dtQ (t : ℝ) (hd : D a (X w r t) (Y r t) ≠ 0) :
    HasDerivAt (Q a w r) (R a w r t) t := by
  unfold R changeRate
  rw [flip]
  exact flux_deriv (((hasDerivAt_cos t).const_mul r).const_add (w * (1 - r^2)))
    ((hasDerivAt_sin t).const_mul r) ((hasDerivAt_cos t).sub_const (2*w*r))
    (hasDerivAt_sin t) hd

lemma swap (f : ℝ → ℝ → ℝ) {l b : ℝ} (hl : l ≤ 1) (hb : 0 ≤ b)
    (hc : ContinuousOn (Function.uncurry f) (Icc l 1 ×ˢ Icc 0 b)) :
    (∫ t in (0 : ℝ)..b, ∫ s in l..1, f s t) =
    ∫ s in l..1, ∫ t in (0 : ℝ)..b, f s t := by
  simp only [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hb,
    ← integral_Icc_eq_integral_Ioc]
  symm
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma contP (hd : ∀ t, D a (X w r t) (Y r t) ≠ 0) : Continuous (P a w r) := by
  rw [continuous_iff_continuousAt]
  intro t
  unfold P flux
  exact ContinuousAt.div (by unfold U V X Y; fun_prop) (by unfold D U V X Y; fun_prop) (hd t)

lemma contR {T : Type} [TopologicalSpace T] {s t : T → ℝ} {z : T}
    (hs : ContinuousAt s z) (ht : ContinuousAt t z)
    (hd : D a (X w (s z) (t z)) (Y (s z) (t z)) ≠ 0) :
    ContinuousAt (fun u => R a w (s u) (t u)) z := by
  unfold R changeRate rate
  dsimp only
  apply ContinuousAt.div
  · unfold U V X Y
    fun_prop
  · unfold U V X Y
    fun_prop
  · exact pow_ne_zero 2 hd

lemma invariant (hd : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t, D a (X w s t) (Y s t) ≠ 0)
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..2*π, P a w r t) = ∫ t in (0 : ℝ)..2*π, P a w 1 t := by
  have hb : (0 : ℝ) ≤ 2*π := by positivity
  have hs (s : ℝ) (h : s ∈ Icc r 1) := hd s ⟨hr.1.trans_le h.1, h.2⟩
  have h1 := hs 1 (right_mem_Icc.mpr hr.2)
  have e := swap (R a w) hr.2 hb (by
    intro p hp
    exact (contR (s := Prod.fst) (t := Prod.snd) (by fun_prop) (by fun_prop)
      (hs p.1 hp.1 p.2)).continuousWithinAt)
  have L (t : ℝ) : (∫ s in r..1, R a w s t) = P a w 1 t - P a w r t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => P a w s t) ?_ ?_
    · rw [uIcc_of_le hr.2]
      exact fun s h => drP t (hs s h t)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2]
      intro s h
      exact (contR (s := id) (t := fun _ => t) (by fun_prop) (by fun_prop)
        (hs s h t)).continuousWithinAt
  have H (s : ℝ) (h : s ∈ uIcc r 1) : (∫ t in (0 : ℝ)..2*π, R a w s t) = 0 := by
    rw [uIcc_of_le hr.2] at h
    have hc : Continuous (R a w s) := continuous_iff_continuousAt.mpr fun t =>
      contR (s := fun _ => s) (t := id) (by fun_prop) (by fun_prop) (hs s h t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => dtQ t (hs s h t)) (hc.intervalIntegrable _ _)]
    simp [Q, X, Y]
  simp_rw [L] at e
  rw [intervalIntegral.integral_sub ((contP h1).intervalIntegrable _ _)
    ((contP (hd r hr)).intervalIntegrable _ _),
    intervalIntegral.integral_congr (g := fun _ => 0) H] at e
  simpa using (sub_eq_zero.mp (by simpa using e :
    (∫ t in (0 : ℝ)..2*π, P a w 1 t) - (∫ t in (0 : ℝ)..2*π, P a w r t) = 0)).symm

/- Divide both components by the radius using continuous divided differences.
At radius zero the two components become (1+w) times the unit vector. -/
def F (a x : ℝ) := x - a * exp (-x)
def A (a w r t : ℝ) :=
  (cos t - w*r) * dslope (F a) w (X w r t) -
  a * exp (-X w r t) * (sin t * dslope cos 0 (Y r t))
def B (a w r t : ℝ) :=
  sin t + a * exp (-X w r t) * (sin t * dslope sin 0 (Y r t))
def J (a w r t : ℝ) :=
  (A a w r t * cos t + B a w r t * sin t) / (A a w r t ^ 2 + B a w r t ^ 2)

lemma scale (e : a * exp (-w) = w) (r t : ℝ) :
    r * A a w r t = U a (X w r t) (Y r t) ∧
    r * B a w r t = V a (X w r t) (Y r t) := by
  have hF := sub_smul_dslope (F a) w (X w r t)
  have hc := sub_smul_dslope cos 0 (Y r t)
  have hs := sub_smul_dslope sin 0 (Y r t)
  simp only [smul_eq_mul, sub_zero, cos_zero, sin_zero] at hc hs
  have hX : X w r t - w = r * (cos t - w*r) := by unfold X; ring
  rw [smul_eq_mul, hX] at hF
  have h0 : F a w = 0 := sub_eq_zero.mpr e.symm
  rw [h0, sub_zero] at hF
  unfold A B U V
  constructor
  · rw [mul_sub, ← mul_assoc, hF]
    unfold F
    unfold Y at *
    linear_combination -a * exp (-X w r t) * hc
  · unfold Y at *
    linear_combination a * exp (-X w r t) * hs

lemma center (e : a * exp (-w) = w) (t : ℝ) :
    A a w 0 t = (1+w)*cos t ∧ B a w 0 t = (1+w)*sin t := by
  have df : HasDerivAt (F a) (1+w) w := by
    have g := hasDerivAt_id' w
    convert g.fun_sub (g.neg.exp.const_mul a) using 1
    all_goals first | rfl | (simp only [Pi.neg_apply]; linarith)
  simp [A, B, X, Y, df.deriv, (hasDerivAt_cos 0).deriv, (hasDerivAt_sin 0).deriv, e]
  constructor <;> ring

lemma norm_center (e : a * exp (-w) = w) (t : ℝ) :
    A a w 0 t ^ 2 + B a w 0 t ^ 2 = (1+w)^2 := by
  rw [(center e t).1, (center e t).2, mul_pow, mul_pow, ← mul_add,
    add_comm (cos t ^ 2), sin_sq_add_cos_sq, mul_one]

lemma Jpos (e : a * exp (-w) = w) (hr : 0 < r) (t : ℝ) :
    J a w r t = P a w r t := by
  obtain ⟨hu,hv⟩ := scale e r t
  unfold P flux D
  rw [← hu, ← hv]
  have h : r * A a w r t * (r * cos t) - r * B a w r t * (r * -sin t) =
      r^2 * (A a w r t * cos t + B a w r t * sin t) := by ring
  rw [h, mul_pow, mul_pow, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]
  rfl

lemma cds {f : ℝ → ℝ} (hf : Differentiable ℝ f) (z : ℝ) :
    Continuous (dslope f z) := by
  rw [continuous_iff_continuousAt]
  intro b
  rcases eq_or_ne b z with rfl|h
  · exact continuousAt_dslope_same.mpr (hf _)
  · exact (continuousAt_dslope_of_ne h).mpr (hf _).continuousAt

lemma continuousJ (e : a * exp (-w) = w) (hw : 0 < w)
    (hd : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t, D a (X w s t) (Y s t) ≠ 0) :
    ContinuousOn (fun s => ∫ t in (0 : ℝ)..2*π, J a w s t) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (s : Icc (0 : ℝ) 1) t => J a w s t)
  have cf := cds (f := F a) (by unfold F; fun_prop) w
  have cc := cds (f := cos) (by fun_prop) 0
  have cs := cds (f := sin) (by fun_prop) 0
  unfold Function.uncurry J
  apply Continuous.div₀
  · unfold A B X Y
    fun_prop
  · unfold A B X Y
    fun_prop
  · rintro ⟨⟨s,hs⟩, t⟩
    change A a w s t ^ 2 + B a w s t ^ 2 ≠ 0
    rcases hs.1.eq_or_lt with h|h
    · subst s
      rw [norm_center e]
      positivity
    · have hh := hd s ⟨h, hs.2⟩ t
      unfold D at hh
      rw [← (scale e s t).1, ← (scale e s t).2, mul_pow, mul_pow, ← mul_add] at hh
      exact right_ne_zero_of_mul hh

lemma Jzero (e : a * exp (-w) = w) (hw : 0 < w) (t : ℝ) :
    J a w 0 t = 1 / (1+w) := by
  unfold J
  rw [norm_center e, (center e t).1, (center e t).2]
  have h : (1+w)*cos t*cos t + (1+w)*sin t*sin t = 1+w := by
    linear_combination (1+w) * sin_sq_add_cos_sq t
  rw [h, sq]
  field_simp

lemma boundary (a w : ℝ) : kernel a = P a w 1 := by
  funext t
  simp [kernel, P, flux, D, U, V, X, Y, sub_eq_add_neg]

end RealFlux

open RealFlux

theorem OMA.solution : type_of% @OMA.S_mo_428296_c2.main := by
  intro a ha he
  obtain ⟨w, hw, eq, hu⟩ := root a ha he
  have e : a * exp (-w) = w := by
    rw [exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_pos w).ne', eq]
  have hd (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) := regular ha hw hu hs
  refine ⟨w, hw, eq, hu, ?_, ?_⟩
  · rw [boundary a w]
    exact contP (hd 1 ⟨zero_lt_one, le_rfl⟩)
  have h : EqOn (fun s => ∫ t in (0 : ℝ)..2*π, J a w s t)
      (fun _ => ∫ t in (0 : ℝ)..2*π, P a w 1 t) (Ioc 0 1) := by
    intro s hs
    exact (intervalIntegral.integral_congr (fun t _ => Jpos e hs.1 t)).trans (invariant hd hs)
  have h0 := h.of_subset_closure (continuousJ e hw.1 hd) continuousOn_const
    Ioc_subset_Icc_self (by rw [closure_Ioc zero_ne_one]) (left_mem_Icc.mpr zero_le_one)
  rw [boundary a w]
  change (∫ t in (0 : ℝ)..2*π, J a w 0 t) = (∫ t in (0 : ℝ)..2*π, P a w 1 t) at h0
  rw [← h0]
  simp_rw [Jzero e hw.1]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring
