import OMAStatements.S_mo_91560_c2
open Filter MeasureTheory Polynomial Polynomial.Chebyshev Real OMA.S_mo_91560_c2

private lemma ubound (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    |(U ℝ n).eval x| ≤ (3*x)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [abs_of_pos (show 0 < x by linarith)]; linarith
  | more n h g =>
    rw [Nat.cast_add, Nat.cast_ofNat, U_add_two, eval_sub, eval_mul, eval_mul,
      eval_ofNat, eval_X]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (show 0 < 2*x by linarith)]
    push_cast at g
    have e : (3*x)^n ≤ (3*x)^(n+1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    rw [show n+2 = n+1+1 by omega, pow_succ _ (n+1)]
    nlinarith [mul_le_mul_of_nonneg_left g (show 0 ≤ 2*x by linarith),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ (3*x)^(n+1) by positivity)]

private lemma primitive (p : ℝ[X]) :
    ∃ q : ℝ[X], derivative q = p ∧ q.natDegree ≤ p.natDegree + 1 := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i / (i+1 : ℝ)) * X^(i+1), ?_, ?_⟩
  · rw [derivative_sum]
    refine Eq.trans ?_ p.as_sum_range_C_mul_X_pow.symm
    apply Finset.sum_congr rfl
    intro i _
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc]
    congr 1
    rw [← map_mul, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ (by positivity)]
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact Finset.mem_range.mp hi

private lemma rightBound {n : ℕ} {q : ℝ[X]} (hd : q.natDegree ≤ n+1)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ 1) (x : ℝ) (hx : 1 ≤ x) :
    (derivative q).eval x ≤ (n+1 : ℝ) * (3*x)^n := by
  have h := eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) hx
    (degree_le_of_natDegree_le hd) hb
  simp only [Function.iterate_one, T_derivative_eq_U, eval_mul, eval_add, eval_natCast, eval_one,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Int.cast_add, Int.cast_natCast,
    Int.cast_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ubound x hx n)) (by positivity))

private lemma bothBound {n : ℕ} {q : ℝ[X]} (hd : q.natDegree ≤ n+1)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ 1) (x : ℝ) (hx : 1 ≤ |x|) :
    (derivative q).eval x ≤ (n+1 : ℝ) * (3*|x|)^n := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact rightBound hd hb x hx
  rw [abs_of_nonpos h] at hx ⊢
  have d : (-(q.comp (-X))).natDegree ≤ n+1 := by
    simpa [natDegree_comp] using hd
  have b : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(-(q.comp (-X))).eval y| ≤ 1 := by
    intro y hy
    simp only [eval_neg, eval_comp, eval_X, abs_neg]
    exact hb (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa [derivative_comp, eval_comp] using rightBound d b (-x) hx


private lemma scaled {V : ℝ → ℝ} {B : ℝ} (hB : ∀ y ∈ Set.Icc (-1 : ℝ) 1, V y ≤ B)
    {N : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ 2*N)
    (hi : Integrable (fun x => p.eval x * p.eval x * exp (-(N : ℝ)*V x)))
    (he : (∫ x, p.eval x * p.eval x * exp (-(N : ℝ)*V x)) = 1)
    (x : ℝ) (hx : 1 ≤ |x|) :
    exp (-(N : ℝ)*B) * (p.eval x)^2 ≤ ((4*N : ℕ)+1 : ℝ)*(3*|x|)^(4*N) := by
  let f := fun y => p.eval y * p.eval y * exp (-(N : ℝ)*V y)
  let r := Polynomial.C (exp (-(N : ℝ)*B)) * p^2
  obtain ⟨q, hq, dq⟩ := primitive r
  let Q := q - Polynomial.C (q.eval (-1))
  have d : Q.natDegree ≤ 4*N+1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (by simp)
    have dr : r.natDegree ≤ (p^2).natDegree := natDegree_C_mul_le _ _
    rw [natDegree_pow] at dr
    omega
  have e : derivative Q = r := by simp [Q, hq]
  have er (y : ℝ) : r.eval y = exp (-(N : ℝ)*B) * (p.eval y)^2 := by simp [r]
  have b : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q.eval y| ≤ 1 := by
    intro y hy
    have eq : (∫ t in (-1 : ℝ)..y, r.eval t) = Q.eval y := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => q.eval t) (fun t _ => by simpa only [hq] using q.hasDerivAt t)
        (r.continuous.intervalIntegrable _ _)]
      simp [Q]
    rw [← eq, intervalIntegral.integral_of_le hy.1, abs_of_nonneg]
    · calc
        _ ≤ ∫ t in Set.Ioc (-1 : ℝ) y, f t := by
          apply integral_mono_ae (r.continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            hi.integrableOn
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
          change r.eval t ≤ f t
          rw [er, mul_comm]
          unfold f
          rw [sq]
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (hB t ⟨ht.1.le, ht.2.trans hy.2⟩) (by simp)))
            (mul_self_nonneg _)
        _ ≤ ∫ t, f t := integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun t => mul_nonneg (mul_self_nonneg _) (exp_pos _).le) hi
        _ = 1 := he
    · exact integral_nonneg (fun t => by rw [er]; positivity)
  have z := bothBound d b x hx
  rwa [e, er] at z


private lemma radius {V : ℝ → ℝ}
    (hv : Tendsto (fun x => V x / log |x|) (comap abs atTop) atTop) (B : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x : ℝ, R ≤ |x| →
      2 * |x|^3 * (6*|x|)^4 ≤ exp (V x - B) := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 (eventually_comap.1 (hv.eventually (eventually_ge_atTop 8)))
  refine ⟨max 2 (max r (exp (B + log 2592))), by simp, ?_⟩
  intro x hx
  obtain ⟨h, h₁, h₂⟩ := (show 2 ≤ |x| ∧ r ≤ |x| ∧ exp (B + log 2592) ≤ |x| by
    simpa only [max_le_iff] using hx)
  have hp : 0 < |x| := by linarith
  have g : 8 * log |x| ≤ V x :=
    (le_div_iff₀ (log_pos (by linarith : 1 < |x|))).mp (hr _ h₁ x rfl)
  have l := log_le_log (exp_pos _) h₂
  rw [log_exp] at l
  calc
    _ = exp (log 2592 + (7 : ℕ) * log |x|) := by
      rw [exp_add, exp_nat_mul, exp_log hp, exp_log (by norm_num : (0 : ℝ) < 2592)]
      ring
    _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith)


private lemma tail {t B v z : ℝ} {N : ℕ} (hn : 1 ≤ N) (ht : 1 ≤ t)
    (hg : 2*t^3*(6*t)^4 ≤ exp (v-B))
    (hs : exp (-(N : ℝ)*B) * z^2 ≤ ((4*N : ℕ)+1 : ℝ)*(3*t)^(4*N)) :
    t * (z*z*exp (-(N : ℝ)*v)) ≤ (1+t^2)⁻¹ := by
  have hp : 0 < t := by linarith
  have hpow : ((4*N : ℕ)+1 : ℝ) ≤ (2:ℝ)^(4*N) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 4*N) : 4*N+1 ≤ 2^(4*N))
  have h₁ : exp (-(N : ℝ)*B) * z^2 ≤ ((6*t)^4)^N := by
    apply hs.trans
    rw [← pow_mul, show 6*t = 2*(3*t) by ring, mul_pow (2 : ℝ) (3*t)]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have h₂ : (1+t^2)*t ≤ (2*t^3)^N := by
    calc
      _ ≤ 2*t^3 := by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 2)) hp.le]
      _ = (2*t^3)^1 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith [one_le_pow₀ ht (n := 3)]) hn
  rw [← one_div, le_div_iff₀ (by positivity)]
  calc
    _ = ((1+t^2)*t) * (exp (-(N : ℝ)*B) * z^2) * exp (-(N : ℝ)*(v-B)) := by
      rw [show -(N : ℝ)*v = -(N : ℝ)*B + -(N : ℝ)*(v-B) by ring, exp_add]
      ring
    _ ≤ (2*t^3)^N * ((6*t)^4)^N * exp (-(N : ℝ)*(v-B)) := by gcongr
    _ ≤ exp (v-B)^N * exp (-(N : ℝ)*(v-B)) := by
      rw [← mul_pow]
      gcongr
    _ = 1 := by rw [← exp_nat_mul, ← exp_add, neg_mul, add_neg_cancel, exp_zero]


private lemma projection {V : ℝ → ℝ} {N : ℕ} {P : ℕ → ℝ[X]} {a b : ℕ → ℝ}
    (h : System V N P a b) (k j : ℕ) :
    Integrable (fun x => x * (P k).eval x * (P j).eval x * exp (-(N : ℝ)*V x)) ∧
    (∫ x, x * (P k).eval x * (P j).eval x * exp (-(N : ℝ)*V x)) =
      a (k+1) * (if k+1 = j then 1 else 0) + b k * (if k = j then 1 else 0) +
      a k * (if k-1 = j then 1 else 0) := by
  let f := fun i x => (P i).eval x * (P j).eval x * exp (-(N : ℝ)*V x)
  have hf (i) : Integrable (f i) := (h.2.1 i j).1
  have he (i) : (∫ x, f i x) = if i = j then 1 else 0 := (h.2.1 i j).2
  have eq : (fun x => x * (P k).eval x * (P j).eval x * exp (-(N : ℝ)*V x)) =
      fun x => a (k+1) * f (k+1) x + b k * f k x + a k * f (k-1) x := by
    funext x
    have e := congrArg (Polynomial.eval x) (h.2.2 k)
    simp only [eval_mul, eval_add, eval_X, eval_C] at e
    rw [e]
    unfold f
    ring
  rw [eq]
  have u := (hf (k+1)).const_mul (a (k+1))
  have v := (hf k).const_mul (b k)
  have w := (hf (k-1)).const_mul (a k)
  refine ⟨(u.add v).add w, ?_⟩
  have uv : Integrable (fun x => a (k+1) * f (k+1) x + b k * f k x) := u.add v
  rw [integral_add uv w, integral_add u v]
  simp only [integral_const_mul, he]


private lemma cross {x u v w A D : ℝ} (hw : 0 ≤ w)
    (hu : |x| * (u*u*w) ≤ A) (hv : |x| * (v*v*w) ≤ D) :
    |x*u*v*w| ≤ A+D := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw]
  calc
    _ = |x| * (|u| * |v|) * w := by ring
    _ ≤ |x| * (u*u+v*v) * w := by
      have : |u| * |v| ≤ u*u+v*v := by
        nlinarith [sq_nonneg (|u|-|v|), sq_abs u, sq_abs v, abs_nonneg (u*v)]
      gcongr
    _ = |x| * (u*u*w) + |x| * (v*v*w) := by ring
    _ ≤ _ := add_le_add hu hv

theorem OMA.solution : type_of% @OMA.S_mo_91560_c2.main := by
  intro V hc hv
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (-1 : ℝ) ≤ 1 by norm_num)) hc.continuousOn
  obtain ⟨R, hr, hg⟩ := radius hv (V y)
  let J : ℝ := ∫ x : ℝ, (1+x^2)⁻¹
  refine ⟨1/2, (R+J)+(R+J), by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hn
  intro P a b h k hk
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  obtain ⟨l, u⟩ := abs_le.mp hk
  have hk' : 0 < k := by
    have : (0 : ℝ) < k / (N : ℝ) := by linarith
    have : (0 : ℝ) < k := by simpa using (lt_div_iff₀ hn').mp this
    exact_mod_cast this
  have dk : k ≤ 2*N := by
    have : (k : ℝ) / N ≤ 2 := by linarith
    exact_mod_cast (div_le_iff₀ hn').mp this
  let F := fun (i : ℕ) (x : ℝ) =>
    R * ((P i).eval x * (P i).eval x * exp (-(N : ℝ)*V x)) + (1+x^2)⁻¹
  have fi (i) : Integrable (F i) :=
    ((h.2.1 i i).1.const_mul R).add integrable_inv_one_add_sq
  have fe (i) : (∫ x, F i x) = R + J := by
    unfold F
    rw [integral_add ((h.2.1 i i).1.const_mul R) integrable_inv_one_add_sq,
        integral_const_mul, (h.2.1 i i).2, if_pos rfl, mul_one]
  have fb (i : ℕ) (di : i ≤ 2*N) (x : ℝ) :
      |x| * ((P i).eval x * (P i).eval x * exp (-(N : ℝ)*V x)) ≤ F i x := by
    have pos := mul_nonneg (mul_self_nonneg ((P i).eval x)) (exp_pos (-(N : ℝ)*V x)).le
    unfold F
    rcases le_total |x| R with hx | hx
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hx pos) (by positivity)
    have s := scaled (V := V) (B := V y) (fun _ ht => hy ht)
      ((h.1 i).le.trans di) (h.2.1 i i).1 ((h.2.1 i i).2.trans (if_pos rfl)) x (hr.trans hx)
    have t := tail hn (hr.trans hx) (hg x hx) s
    rw [sq_abs] at t
    exact le_add_of_nonneg_of_le (mul_nonneg (by linarith) pos) t
  have bound (j : ℕ) (dj : j ≤ 2*N) :
      |a (k+1) * (if k+1 = j then 1 else 0) + b k * (if k = j then 1 else 0) +
        a k * (if k-1 = j then 1 else 0)| ≤ (R+J)+(R+J) := by
    obtain ⟨hi, he⟩ := projection h k j
    rw [← he]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ x, F k x + F j x := integral_mono hi.abs ((fi k).add (fi j))
        (fun x => cross (exp_pos _).le (fb k dk x) (fb j dj x))
      _ = _ := by rw [integral_add (fi k) (fi j), fe, fe]
  constructor
  · simpa [show k+1 ≠ k-1 by omega, show k ≠ k-1 by omega] using bound (k-1) (by omega)
  · simpa [show k-1 ≠ k by omega] using bound k dk

