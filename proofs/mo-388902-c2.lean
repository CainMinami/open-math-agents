import OMAStatements.S_mo_388902_c2

open OMA.S_mo_388902_c2

private theorem touch (z w : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    tangent z w r s ↔ dist z w ^ 2 = 4 * r * s := by
  unfold tangent
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

private theorem geometry (z w u v : ℂ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (he : z = w → u = v) :
    (∀ r s : ℝ, 0 < r → 0 < s →
      (tangent z w r s ↔ tangent u v (r*p) (s*q))) ↔
    dist u v = dist z w * Real.sqrt p * Real.sqrt q := by
  have sq : (dist z w * Real.sqrt p * Real.sqrt q)^2 = dist z w ^ 2 * p * q := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  constructor
  · intro h
    by_cases e : z = w
    · simp [he e, e]
    have hd := dist_pos.mpr e
    have hr : 0 < dist z w / 2 := by positivity
    have ht := (h _ _ hr hr).mp ((touch z w hr hr).mpr (by ring))
    have hs := (touch u v (mul_pos hr hp) (mul_pos hr hq)).mp ht
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [sq, hs]
    ring
  · intro h r s hr hs
    rw [touch z w hr hs, touch u v (mul_pos hr hp) (mul_pos hs hq), h, sq,
      show 4 * (r*p) * (s*q) = 4*r*s*p*q by ring,
      mul_left_inj' hq.ne', mul_left_inj' hp.ne']

theorem OMA.solution : type_of% @OMA.S_mo_388902_c2.main := by
  intro a b c d z w det hz hw T contact
  have scale (x : ℂ) (hx : c*x+d ≠ 0) : ‖deriv T x‖ = (1 / ‖c*x+d‖)^2 := by
    have H := (((hasDerivAt_id' x).const_mul a).add_const b).div
      (((hasDerivAt_id' x).const_mul c).add_const d) hx
    have num : a * 1 * (c*x+d) - (a*x+b) * (c * 1) = 1 := by
      calc
        _ = a*d-b*c := by ring
        _ = 1 := det
    change ‖deriv ((fun y : ℂ => a*y+b) / (fun y : ℂ => c*y+d)) x‖ = _
    rw [H.deriv, num, norm_div, norm_one, norm_pow, div_pow, one_pow]
  have hz' : 0 < ‖c*z+d‖ := norm_pos_iff.mpr hz
  have hw' : 0 < ‖c*w+d‖ := norm_pos_iff.mpr hw
  have equiv := geometry z w (T z) (T w)
    (show 0 < ‖deriv T z‖ by rw [scale z hz]; positivity)
    (show 0 < ‖deriv T w‖ by rw [scale w hw]; positivity)
    (fun e => congrArg T e)
  refine ⟨equiv.mpr ?_, equiv⟩
  have diff : T z - T w = (z-w) / ((c*z+d)*(c*w+d)) := by
    unfold T
    rw [div_sub_div _ _ hz hw]
    congr 1
    calc
      _ = (a*d-b*c)*(z-w) := by ring
      _ = z-w := by rw [det, one_mul]
  rw [scale z hz, scale w hw, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
    dist_eq_norm, diff, norm_div, norm_mul, dist_eq_norm]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring
