import OMAStatements.S_mo_14898_c2
open Real OMA.S_mo_14898_c2
noncomputable section

/- Write X = sin² x and U = X(1-X)(1-mX). The first four identities
factor W² - D U into the four Legendre denominators. The next five
identify q(W U' - 2 U W') after clearing those denominators. -/
private def D (a b c : ℝ) := q a b c ^ 2 * (1-a-b+c)^2/(16*a*b*c)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff0 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 0<1-a) (i : 0<1-b) (j : a≠c) (k : b≠c) :
    2*(L a b c)-(D a b c) = -((N a b c)+(R a b c)+(N b a c)+(R b a c)) := by
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, D, q, R, N]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff1 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 0<1-a) (i : 0<1-b) (j : a≠c) (k : b≠c) :
    L a b c^2 + 2*p a b c + D a b c*(1 + M a b c) = (N a b c*R a b c + N a b c*N b a c + N a b c*R b a c +
      R a b c*N b a c + R a b c*R b a c + N b a c*R b a c) := by
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, D, q, M, R, N]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff2 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 0<1-a) (i : 0<1-b) (j : a≠c) (k : b≠c) :
    2*L a b c*p a b c-D a b c*M a b c = -(N a b c*R a b c*N b a c + N a b c*R a b c*R b a c +
      N a b c*N b a c*R b a c + R a b c*N b a c*R b a c) := by
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, D, q, M, R, N]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff3 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 0<1-a) (i : 0<1-b) (j : a≠c) (k : b≠c) :
    (p a b c)^2 = ((N a b c)*(R a b c)*(N b a c)*(R b a c)) := by
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [p, R, N]
  field_simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff4 (a b c : ℝ) (_ha : 0<a) (_hb : 0<b) (_hc : 0<c) (h : 0<1-a) (i : 0<1-b) (j : a≠c) (k : b≠c) :
    (q a b c) = ((C a b c)*(1)+(A a b c)*(1)+(B a b c)*(1)+(-(A b a c))*(1)+(-(B b a c))*(1)) := by
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [q, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff5 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 0<1-a) (i : 0<1-b) (j : a≠c) (k : b≠c) :
    q a b c*(-L a b c-2*(1 + M a b c)) = -(C a b c*(N a b c + R a b c + N b a c + R b a c) +
      A a b c*(R a b c + N b a c + R b a c) + B a b c*(N a b c + N b a c + R b a c) + (-A b a c)*(N a b c +
      R a b c + R b a c) + (-B b a c)*(N a b c + R a b c + N b a c)) := by
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, q, M, R, N, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff6 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 0<1-a) (i : 0<1-b) (j : a≠c) (k : b≠c) :
    q a b c*(3*M a b c-3*p a b c) = (C a b c*(N a b c*R a b c + N a b c*N b a c + N a b c*R b a c +
      R a b c*N b a c + R a b c*R b a c + N b a c*R b a c) + A a b c*(R a b c*N b a c + R a b c*R b a c +
      N b a c*R b a c) + B a b c*(N a b c*N b a c + N a b c*R b a c + N b a c*R b a c) +
      (-A b a c)*(N a b c*R a b c + N a b c*R b a c + R a b c*R b a c) + (-B b a c)*(N a b c*R a b c +
      N a b c*N b a c + R a b c*N b a c)) := by
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [p, q, M, R, N, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff7 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 0<1-a) (i : 0<1-b) (j : a≠c) (k : b≠c) :
    q a b c*(M a b c*L a b c + 2*(1 + M a b c)*p a b c) = -(C a b c*(N a b c*R a b c*N b a c +
      N a b c*R a b c*R b a c + N a b c*N b a c*R b a c + R a b c*N b a c*R b a c) +
      A a b c*(R a b c*N b a c*R b a c) + B a b c*(N a b c*N b a c*R b a c) +
      (-A b a c)*(N a b c*R a b c*R b a c) + (-B b a c)*(N a b c*R a b c*N b a c)) := by
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [L, E, p, q, M, R, N, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem coeff8 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 0<1-a) (i : 0<1-b) (j : a≠c) (k : b≠c) :
    -q a b c*M a b c*p a b c = (C a b c*(N a b c*R a b c*N b a c*R b a c) + A a b c*0 + B a b c*0 +
      (-A b a c)*0 + (-B b a c)*0) := by
  have hj := sub_ne_zero.mpr j
  have hk := sub_ne_zero.mpr k
  have hk' := sub_ne_zero.mpr (Ne.symm k)
  simp only [p, q, M, R, N, C, A, B]
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem combine (x n r l s u v w z m f g d t o : ℝ)
    (h0 : 2*f-d = -(n+r+l+s))
    (h1 : f^2+2*g+d*(1+m) = (n*r+n*l+n*s+r*l+r*s+l*s))
    (h2 : 2*f*g-d*m = -(n*r*l+n*r*s+n*l*s+r*l*s))
    (h3 : g^2 = (n*r*l*s))
    (h4 : t = (o*(1)+u*(1)+v*(1)+(-w)*(1)+(-z)*(1)))
    (h5 : t*(-f-2*(1+m)) = -(o*(n+r+l+s)+u*(r+l+s)+v*(n+l+s)+(-w)*(n+r+s)+(-z)*(n+r+l)))
    (h6 : t*(3*m-3*g) = (o*(n*r+n*l+n*s+r*l+r*s+l*s)+u*(r*l+r*s+l*s)+v*(n*l+n*s+l*s)+(-w)*(n*r+n*s+r*s)+(-z)*(n*r+n*l+r*l)))
    (h7 : t*(m*f+2*(1+m)*g) = -(o*(n*r*l+n*r*s+n*l*s+r*l*s)+u*(r*l*s)+v*(n*l*s)+(-w)*(n*r*s)+(-z)*(n*r*l)))
    (h8 : -t*m*g = (o*(n*r*l*s)+u*0+v*0+(-w)*0+(-z)*0))
    : (1+f*x+g*x^2)^2-d*(x*(1-x)*(1-m*x)) = (1-n*x)*(1-r*x)*(1-l*x)*(1-s*x) ∧
    t*((1+f*x+g*x^2)*(1-2*(1+m)*x+3*m*x^2)-2*(x*(1-x)*(1-m*x))*(f+2*g*x)) =
    o*((1-n*x)*(1-r*x)*(1-l*x)*(1-s*x))  +  u*((1-r*x)*(1-l*x)*(1-s*x))  +  v*((1-n*x)*(1-l*x)*(1-s*x))  +
       (-w)*((1-n*x)*(1-r*x)*(1-s*x))  +  (-z)*((1-n*x)*(1-r*x)*(1-l*x)) := by
  constructor
  · linear_combination x*h0 + x^2*h1 + x^3*h2 + x^4*h3
  · linear_combination h4 + x*h5 + x^2*h6 + x^3*h7 + x^4*h8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem rad (n x : ℝ) (hn : n < 1) : 0 < 1-n*sin x^2 := by
  have := sin_sq_add_cos_sq x
  nlinarith [sq_nonneg (cos x), mul_nonneg (sub_nonneg.mpr hn.le) (sq_nonneg (sin x)),
    mul_nonneg (sub_nonneg.mpr hn.le) (sq_nonneg (cos x))]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem dy (m x : ℝ) (hm : m < 1) :
    HasDerivAt (Y m) ((1-2*(1+m)*sin x^2+3*m*(sin x^2)^2)/√(1-m*sin x^2)) x := by
  have h := rad m x hm
  have hs := Real.sqrt_pos.mpr h
  have hd := ((hasDerivAt_sin x).mul (hasDerivAt_cos x)).mul
    ((((hasDerivAt_sin x).pow 2).const_mul m).const_sub 1 |>.sqrt h.ne')
  convert hd using 1 <;> try rfl
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, show 2-1 = (1 : ℕ) by decide, pow_one]
  field_simp
  linear_combination -(cos x ^ 2 - sin x ^ 2)*Real.sq_sqrt h.le -
    (1-2*m*sin x^2)*sin_sq_add_cos_sq x

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem dw (f g x : ℝ) :
    HasDerivAt (W f g) (2*sin x*cos x*(f+2*g*sin x^2)) x := by
  have hd := (hasDerivAt_sin x).pow 2
  convert ((hd.const_mul f).const_add 1).add ((hd.pow 2).const_mul g) using 1 <;> try rfl
  simp only [Pi.pow_apply]
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem logstep (X Z X' Z' h t : ℝ) (hh : 0 < h)
    (hp : 0 < (X+h*t*Z)*(X-h*t*Z)) :
    ((X'+h*t*Z')/(X+h*t*Z) - (X'-h*t*Z')/(X-h*t*Z))/(2*h) =
    t*(X*Z'-Z*X')/((X+h*t*Z)*(X-h*t*Z)) := by
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp.ne'
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem fractions (a b c d e o u v w z : ℝ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) :
    o*(1/e)+u*(1/(a*e))-w*(1/(c*e))+v*(1/(b*e))-z*(1/(d*e)) =
    ((o*(a*b*c*d)+u*(b*c*d)+v*(a*c*d)+(-w)*(a*b*d)+(-z)*(a*b*c))/e)/(a*b*c*d) := by
  field_simp
  ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem step (x n r l s u v w z m f g t o h : ℝ)
    (hm : m < 1) (hn : n < 1) (hr : r < 1) (hl : l < 1) (hs : s < 1) (hh : 0 < h)
    (hd : ∀ y : ℝ, (1+f*y+g*y^2)^2-(h*t)^2*(y*(1-y)*(1-m*y)) =
      (1-n*y)*(1-r*y)*(1-l*y)*(1-s*y) ∧
    t*((1+f*y+g*y^2)*(1-2*(1+m)*y+3*m*y^2)-2*(y*(1-y)*(1-m*y))*(f+2*g*y)) =
      o*((1-n*y)*(1-r*y)*(1-l*y)*(1-s*y)) + u*((1-r*y)*(1-l*y)*(1-s*y)) +
      v*((1-n*y)*(1-l*y)*(1-s*y)) + (-w)*((1-n*y)*(1-r*y)*(1-s*y)) +
      (-z)*((1-n*y)*(1-r*y)*(1-l*y))) :
    HasDerivAt (primitive m f g t h)
      (o*F 0 m x + u*F n m x - w*F l m x + v*F r m x - z*F s m x) x := by
  obtain ⟨hD,hN⟩ := hd (sin x^2)
  have hx := rad m x hm
  have hroot := Real.sqrt_pos.mpr hx
  have h₁ := rad n x hn
  have h₂ := rad r x hr
  have h₃ := rad l x hl
  have h₄ := rad s x hs
  have he : (W f g x+h*t*Y m x)*(W f g x-h*t*Y m x) =
      (1-n*sin x^2)*(1-r*sin x^2)*(1-l*sin x^2)*(1-s*sin x^2) := by
    rw [← hD, ← sq_sub_sq, mul_pow]
    unfold W Y
    simp only [mul_pow, Real.sq_sqrt hx.le, show cos x ^ 2 = 1-sin x^2 by linarith [sin_sq_add_cos_sq x]]

  have hp := he.symm ▸ mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (ne_of_gt hp)
  have dW := dw f g x
  have dY := (dy m x hm).const_mul (h*t)
  convert ((((dW.add dY).log ha).sub ((dW.sub dY).log hb)).div_const (2*h)) using 1 <;> try rfl
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [logstep _ _ _ _ _ _ hh hp, he]
  have num : t*(W f g x*((1-2*(1+m)*sin x^2+3*m*(sin x^2)^2)/√(1-m*sin x^2)) -
      Y m x*(2*sin x*cos x*(f+2*g*sin x^2))) =
      (o*((1-n*sin x^2)*(1-r*sin x^2)*(1-l*sin x^2)*(1-s*sin x^2)) +
      u*((1-r*sin x^2)*(1-l*sin x^2)*(1-s*sin x^2)) +
      v*((1-n*sin x^2)*(1-l*sin x^2)*(1-s*sin x^2)) +
      (-w)*((1-n*sin x^2)*(1-r*sin x^2)*(1-s*sin x^2)) +
      (-z)*((1-n*sin x^2)*(1-r*sin x^2)*(1-l*sin x^2)))/√(1-m*sin x^2) := by
    rw [← hN]
    unfold W Y
    rw [eq_div_iff hroot.ne', mul_assoc t, sub_mul, mul_assoc (1+f*sin x^2+g*(sin x^2)^2), div_mul_cancel₀ _ hroot.ne']
    linear_combination -2*t*sin x^2*cos x^2*(f+2*g*sin x^2)*Real.sq_sqrt hx.le -
      2*t*sin x^2*(1-m*sin x^2)*(f+2*g*sin x^2)*sin_sq_add_cos_sq x
  rw [num]
  simp only [F, zero_mul, sub_zero, one_mul]
  exact fractions _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ hroot

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem bounds (a b c : ℝ) (hb : 0<b) (hc : 0<c)
    (u : a+c < 1+b) (v : a+b < 1+c) : N a b c < 1 ∧ R a b c < 1 := by
  have e : (b-c)^2 < (1-a)^2 := by
    nlinarith [mul_pos (show 0 < 1+b-a-c by linarith) (show 0 < 1+c-a-b by linarith)]
  have hn : N a b c < 1 := by
    unfold N
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨hn, ?_⟩
  unfold R
  rw [div_lt_iff₀ (lt_of_le_of_lt (sq_nonneg _) e)]
  linarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg (b-c))]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem intF (y n m : ℝ) (hn : n < 1) (hm : m < 1) :
    IntervalIntegrable (F n m) MeasureTheory.volume 0 y := by
  apply Continuous.intervalIntegrable
  unfold F
  apply Continuous.div continuous_const (by fun_prop)
  intro x
  exact mul_ne_zero (rad n x hn).ne' (Real.sqrt_pos.mpr (rad m x hm)).ne'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_14898_c2.main := by
  intro a b c ha hb hc hu hv hw hj hk
  have h : 0 < 1-a := by linarith
  have i : 0 < 1-b := by linarith
  have hm : M a b c < 1 := by
    unfold M
    rw [div_lt_iff₀ (by positivity)]
    have he := mul_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv))
      (mul_pos (sub_pos.mpr hw) (show 0 < 1+a+b+c by positivity))
    linarith only [he]
  obtain ⟨hn,hr⟩ := bounds a b c hb hc hv hw
  obtain ⟨hl,hs⟩ := bounds b a c ha hc hu (by linarith)
  let H := √((1-a-b+c)^2/(16*a*b*c))
  have hw' : 0 < 1-a-b+c := by linarith
  have hh : 0 < H := by unfold H; positivity
  have he : (H*q a b c)^2 = D a b c := by
    unfold H D
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hd := fun x => step x (N a b c) (R a b c) (N b a c) (R b a c)
    (A a b c) (B a b c) (A b a c) (B b a c) (M a b c) (L a b c) (p a b c)
    (q a b c) (C a b c) H hm hn hr hl hs hh (by
      intro y
      rw [he]
      exact combine y _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (coeff0 a b c ha hb hc h i hj hk)
        (coeff1 a b c ha hb hc h i hj hk)
        (coeff2 a b c ha hb hc h i hj hk)
        (coeff3 a b c ha hb hc h i hj hk)
        (coeff4 a b c ha hb hc h i hj hk)
        (coeff5 a b c ha hb hc h i hj hk)
        (coeff6 a b c ha hb hc h i hj hk)
        (coeff7 a b c ha hb hc h i hj hk)
        (coeff8 a b c ha hb hc h i hj hk)
      )
  suffices tr : ∀ y : ℝ, C a b c * I 0 (M a b c) y + A a b c * I (N a b c) (M a b c) y
      - A b a c * I (N b a c) (M a b c) y + B a b c * I (R a b c) (M a b c) y
      - B b a c * I (R b a c) (M a b c) y = T a b c y by
    refine ⟨?_, tr⟩
    unfold P
    rw [tr]
    simp [T, primitive, Y]
  intro y
  have i₀ := (intF y 0 _ zero_lt_one hm).const_mul (C a b c)
  have i₁ := (intF y _ _ hn hm).const_mul (A a b c)
  have i₂ := (intF y _ _ hl hm).const_mul (A b a c)
  have i₃ := (intF y _ _ hr hm).const_mul (B a b c)
  have i₄ := (intF y _ _ hs hm).const_mul (B b a c)
  have res := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((((i₀.add i₁).sub i₂).add i₃).sub i₄)
  rw [intervalIntegral.integral_sub (((i₀.add i₁).sub i₂).add i₃) i₄,
    intervalIntegral.integral_add ((i₀.add i₁).sub i₂) i₃,
    intervalIntegral.integral_sub (i₀.add i₁) i₂, intervalIntegral.integral_add i₀ i₁] at res
  simp only [intervalIntegral.integral_const_mul] at res
  have zero : primitive (M a b c) (L a b c) (p a b c) (q a b c) H 0 = 0 := by
    simp [primitive, Y]
  rw [zero, sub_zero] at res
  exact res

end
