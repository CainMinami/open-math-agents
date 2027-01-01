import OMAStatements.S_oeis_a009843
namespace Claude009843
open PowerSeries

lemma coeff_cos_even (q : ℕ) : coeff (2 * q) (cos ℚ) = (-1) ^ q / ((2 * q).factorial : ℚ) := by
  simp [cos]

lemma coeff_cos_odd (q : ℕ) : coeff (2 * q + 1) (cos ℚ) = 0 := by
  simp [cos]

lemma coeff_sin_even (q : ℕ) : coeff (2 * q) (sin ℚ) = 0 := by
  simp [sin]

lemma coeff_sin_odd (q : ℕ) :
    coeff (2 * q + 1) (sin ℚ) = (-1) ^ q / ((2 * q + 1).factorial : ℚ) := by
  have h2 : (2 * q + 1) / 2 = q := by omega
  simp [sin, h2]

lemma dsin : derivative ℚ (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [coeff_sin_odd, coeff_cos_even, Nat.factorial_succ]
    push_cast
    field_simp
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, coeff_sin_even, coeff_cos_odd]
    simp

lemma dcos : derivative ℚ (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative, map_neg]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [coeff_sin_even, coeff_cos_odd]
    simp
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, coeff_sin_odd, coeff_cos_even,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma cc_sin : constantCoeff (sin ℚ) = 0 := by
  have := coeff_sin_even 0
  simpa using this

lemma cc_cos : constantCoeff (cos ℚ) = 1 := by
  have := coeff_cos_even 0
  simpa using this

lemma u_mul_cos : (cos ℚ)⁻¹ * cos ℚ = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp [cc_cos])

noncomputable abbrev U := (cos ℚ)⁻¹
noncomputable abbrev T := sin ℚ * U

lemma du : derivative ℚ U = U*T := by
  rw [U,derivative_inv',dcos,T,U]
  ring

lemma dt : derivative ℚ T = 1 + T*T := by
  have h : U*cos ℚ = 1 := PowerSeries.inv_mul_cancel _ (by simp [cc_cos])
  rw [T,Derivation.leibniz,du,dsin]
  simp only [smul_eq_mul,T]
  linear_combination h

noncomputable def b (f : ℚ⟦X⟧) (i : ℕ) := (i.factorial:ℚ)*coeff i f
def good (f : ℚ⟦X⟧) (i : ℕ) := ∃ z : ℕ, b f i = z

lemma ds (f : ℚ⟦X⟧) (k) : b f (k+1) = b (d⁄dX ℚ f) k := by
  rw [b,b,coeff_derivative,Nat.factorial_succ]
  push_cast
  ring

lemma prod {f g : ℚ⟦X⟧} (n : ℕ) (hf : ∀ i ≤ n, good f i) (hg : ∀ i ≤ n, good g i) :
    good (f*g) n := by
  have e (i) (hi : i ∈ Finset.range (n+1)) :
      ∃ z : ℕ, (n.factorial:ℚ)*(coeff i f * coeff (n-i) g) = z := by
    have hi' : i ≤ n := by simpa using hi
    obtain ⟨x,hx⟩ := hf i hi'
    obtain ⟨y,hy⟩ := hg (n-i) (by omega)
    refine ⟨n.choose i*x*y,?_⟩
    rw [← Nat.choose_mul_factorial_mul_factorial hi']
    push_cast
    rw [← hx,← hy,b,b]
    ring
  choose! z hz using e
  refine ⟨∑ i ∈ Finset.range (n+1), z i,?_⟩
  rw [b,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g),Finset.mul_sum,Nat.cast_sum]
  exact Finset.sum_congr rfl hz

lemma nat (k) : good U k ∧ good T k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ⟨⟨1,by simp [b,U,cc_cos]⟩,⟨0,by simp [b,T,cc_sin]⟩⟩
    | succ k =>
      have ht (i) (h : i ≤ k) := (ih i (by omega)).2
      simp only [good,ds,du,dt]
      refine ⟨prod k (fun i h => (ih i (by omega)).1) ht,?_⟩
      obtain ⟨y,hy⟩ := prod k ht ht
      refine ⟨(if k = 0 then 1 else 0)+y,?_⟩
      rw [Nat.cast_add,← hy,b,b,map_add,coeff_one]
      split <;> simp_all

noncomputable def S (n : ℕ) := b U (2*n)

-- sec'' = sec + 2 sec tan². All three exponential series are integral.
lemma oddS (n) : ∃ z : ℕ, S n = z ∧ Odd z := by
  induction n with
  | zero => exact ⟨1,by simp [S,b,U,cc_cos],by decide⟩
  | succ n ih =>
    have e : d⁄dX ℚ (d⁄dX ℚ U) = U + 2*(U*T*T) := by
      rw [du,Derivation.leibniz,du,dt]
      simp only [smul_eq_mul]
      ring
    obtain ⟨x,hx,ho⟩ := ih
    obtain ⟨y,hy⟩ := prod (2*n) (fun i _ => prod i (fun k _ => (nat k).1) (fun k _ => (nat k).2))
      (fun k _ => (nat k).2)
    refine ⟨x+2*y,?_,by rw [Nat.odd_iff] at *; omega⟩
    rw [S,show 2*(n+1) = 2*n+1+1 by omega,ds,ds,e,Nat.cast_add,Nat.cast_mul,← hx,← hy,S,
      b,b,b,map_add,← map_ofNat (C (R := ℚ)),coeff_C_mul,Nat.cast_ofNat]
    ring

noncomputable def E (c : ℚ) : ℚ⟦X⟧ := rescale c (exp ℚ)

lemma E_add' (a b c : ℚ) (h : a + b = c) : E a * E b = E c := by
  rw [← h]
  exact exp_mul_exp_eq_exp_add a b

lemma E_zero : E 0 = 1 := by simp [E]

lemma rescale_E (a b : ℚ) : rescale a (E b) = E (b * a) := rescale_rescale _ _ _

noncomputable def F : ℚ⟦X⟧ :=
  mk fun k => (1 / (k.factorial : ℚ)) * (Polynomial.bernoulli k).eval (1 / 4)

lemma hF : F * (E 1 - 1) = X * E (1 / 4) := by
  have h := Polynomial.bernoulli_generating_function (1 / 4 : ℚ)
  have e : F = mk fun n => Polynomial.aeval (1 / 4 : ℚ)
      ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) := by
    ext n
    simp [F]
  rw [e, E, E, rescale_one, RingHom.id_apply]
  exact h

noncomputable def H : ℚ⟦X⟧ := rescale 4 F - rescale (-4) F

lemma key_Q : H * (E 1 + E (-1)) = -(C 4 * X) := by
  have h1 : rescale 4 F * (E 4 - 1) = rescale 4 X * E 1 := by
    have h := congrArg (rescale (4 : ℚ)) hF
    rw [map_mul, map_sub, map_one, map_mul, rescale_E, rescale_E,
      show (1 : ℚ) * 4 = 4 by norm_num, show (1 / 4 : ℚ) * 4 = 1 by norm_num] at h
    exact h
  have h2 : rescale (-4) F * (E (-4) - 1) = rescale (-4) X * E (-1) := by
    have h := congrArg (rescale (-1 : ℚ)) h1
    rw [map_mul, map_sub, map_one, map_mul, rescale_E, rescale_E, rescale_rescale, rescale_rescale,
      show (4 : ℚ) * -1 = -4 by norm_num, show (1 : ℚ) * -1 = -1 by norm_num] at h
    exact h
  rw [rescale_X] at h1 h2
  rw [map_neg, neg_mul] at h2
  have h44 : E (-4) * E 4 = 1 := (E_add' (-4) 4 0 (by norm_num)).trans E_zero
  have h3 : E (-1) * E 4 = E 3 := E_add' _ _ _ (by norm_num)
  have h11 : E 1 * E 1 = E 2 := E_add' _ _ _ (by norm_num)
  have hm11 : E (-1) * E 1 = 1 := (E_add' (-1) 1 0 (by norm_num)).trans E_zero
  have h13 : E 1 * E 3 = E 4 := E_add' _ _ _ (by norm_num)
  have hm13 : E (-1) * E 3 = E 2 := E_add' _ _ _ (by norm_num)
  have h2' : rescale (-4) F * (E 4 - 1) = C 4 * X * E 3 := by
    linear_combination (-(E 4)) * h2 + rescale (-4) F * h44 + (C 4 * X) * h3
  have hne : E 4 - 1 ≠ 0 := by
    intro h
    have h' := congrArg (coeff 1) h
    simp [E, coeff_rescale, coeff_one] at h'
  apply mul_right_cancel₀ hne
  unfold H
  linear_combination (E 1 + E (-1)) * h1 - (E 1 + E (-1)) * h2' + (C 4 * X) * h11
    + (C 4 * X) * hm11 - (C 4 * X) * h13 - (C 4 * X) * hm13

lemma coeff_H (m : ℕ) : coeff m H = (4 : ℚ) ^ m * ((1 / (m.factorial : ℚ)) *
    (Polynomial.bernoulli m).eval (1 / 4)) - (-4 : ℚ) ^ m * ((1 / (m.factorial : ℚ)) *
    (Polynomial.bernoulli m).eval (1 / 4)) := by
  simp only [H, F, map_sub, coeff_rescale, coeff_mk]

lemma EI : rescale Complex.I (map (algebraMap ℚ ℂ) (E 1 + E (-1))) = C 2 * cos ℂ := by
  ext k
  rcases Nat.even_or_odd' k with ⟨p, rfl | rfl⟩
  · simp [E, coeff_rescale, cos, pow_mul]
    ring
  · simp [E, coeff_rescale, cos, pow_succ, pow_mul]

lemma YI : rescale Complex.I (map (algebraMap ℚ ℂ) (-(C 4 * X))) = -(C (4 * Complex.I) * X) := by
  have hc : rescale Complex.I (C (4 : ℂ)) = C 4 := by
    ext k
    cases k with
    | zero => simp [coeff_rescale]
    | succ k => simp [coeff_rescale]
  rw [map_neg, map_neg, map_mul, map_mul, map_C, map_X, rescale_X, map_ofNat, hc, map_mul]
  ring

lemma cc_cosC : constantCoeff (cos ℂ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [cos]

lemma inv_cosC : (cos ℂ)⁻¹ = map (algebraMap ℚ ℂ) (cos ℚ)⁻¹ := by
  rw [inv_eq_iff_mul_eq_one (by simp [cc_cosC]), ← map_cos (algebraMap ℚ ℂ), ← map_mul,
    u_mul_cos, map_one]

lemma part1Q (n : ℕ) : (-1 : ℚ) ^ n * coeff (2 * n + 1) H * 2 = -4 * coeff (2 * n) (cos ℚ)⁻¹ := by
  have hD : rescale Complex.I (map (algebraMap ℚ ℂ) (H * (E 1 + E (-1))))
      = rescale Complex.I (map (algebraMap ℚ ℂ) (-(C 4 * X))) := by rw [key_Q]
  rw [YI, map_mul, map_mul, EI] at hD
  have hcu : cos ℂ * (cos ℂ)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [cc_cosC])
  have h5 : rescale Complex.I (map (algebraMap ℚ ℂ) H) * C 2 = -(C (4 * Complex.I) * X) * (cos ℂ)⁻¹ := by
    linear_combination (cos ℂ)⁻¹ * hD - (rescale Complex.I (map (algebraMap ℚ ℂ) H) * C 2) * hcu
  have h6 := congrArg (coeff (2 * n + 1)) h5
  rw [coeff_mul_C, coeff_rescale, coeff_map, neg_mul, mul_assoc (C _) X _, map_neg, coeff_C_mul,
    coeff_succ_X_mul, inv_cosC, coeff_map, pow_succ, pow_mul, Complex.I_sq] at h6
  have h7 : ((-1 : ℂ) ^ n * ((coeff (2 * n + 1) H : ℚ) : ℂ) * 2
      - -4 * ((coeff (2 * n) (cos ℚ)⁻¹ : ℚ) : ℂ)) * Complex.I = 0 := by
    simp only [eq_ratCast] at h6
    linear_combination h6
  have h8 := (mul_eq_zero.mp h7).resolve_right Complex.I_ne_zero
  have h9 := sub_eq_zero.mp h8
  exact_mod_cast h9

lemma part1 (n : ℕ) : (Polynomial.bernoulli (2 * n + 1)).eval (1 / 4 : ℚ)
    = (-(-1) ^ n) * (((2 * n + 1) * S n) / (4 : ℚ) ^ (2 * n + 1)) := by
  have h := part1Q n
  rw [coeff_H] at h
  unfold S b U
  rw [Nat.factorial_succ] at h
  have e : (-4 : ℚ) ^ (2 * n + 1) = -4 ^ (2 * n + 1) := Odd.neg_pow (odd_two_mul_add_one n) 4
  have e' : (-1 : ℚ) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  rw [e] at h
  have h1 : (-1 : ℚ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hf : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  have hn : ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at h hn
  field_simp at h
  rw [mul_div_assoc', eq_div_iff (by positivity)]
  linear_combination ((-1 : ℚ) ^ n / 4) * h
    - ((Polynomial.bernoulli (2 * n + 1)).eval (1 / 4 : ℚ) * 4 ^ (2 * n + 1)) * h1

lemma a_eq (n : ℕ) : OMA.S_oeis_a009843.a n = (2 * n + 1) * S n := by
  unfold OMA.S_oeis_a009843.a S b U
  rw [coeff_succ_X_mul, Nat.factorial_succ]
  push_cast
  ring

end Claude009843

open Claude009843 in
theorem OMA.solution : type_of% @OMA.S_oeis_a009843.main := by
  intro n
  obtain ⟨z,hz,ho⟩ := oddS n
  rw [part1,a_eq,hz,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]
  have e : ((2*(n:ℚ)+1)*z) / 4^(2*n+1) =
      (((2*(n:ℤ)+1)*z : ℤ) : ℚ)/(((4:ℤ)^(2*n+1):ℤ):ℚ) := by push_cast; rfl
  rw [e,Rat.num_div_eq_of_coprime (by positivity)]
  · push_cast
    rfl
  rw [Int.natAbs_pow,show (4:ℤ).natAbs = 2^2 by decide]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.pow_right
  exact (Int.natAbs_odd.mpr ((odd_two_mul_add_one (n:ℤ)).mul (by exact_mod_cast ho))).coprime_two_right
