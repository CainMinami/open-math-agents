import OMAStatements.S_mo_115992_c2

open OMA.S_mo_115992_c2
open intervalIntegral

noncomputable section

/- 同时递推多项式及其从零起算的原函数。 -/
private def leg : ℕ → ℝ → ℝ × ℝ
  | 0, t => (1, t)
  | n+1, t =>
    let z := 2*t-1
    let p := (leg n t).1
    let f := (leg n t).2
    (z*p + 2*n*f, ((z^2-1)*p + 2*n*z*f)/(2*((n:ℝ)+2)))

private abbrev P (n : ℕ) (x : ℝ) := (leg n x).1
private abbrev F (n : ℕ) (x : ℝ) := (leg n x).2

private lemma shifted_eq (n : ℕ) (x : ℝ) : shifted n x = P n x := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [shifted, P, leg]
  | more n ih ih' =>
    rw [shifted, ih, ih']
    simp only [P, leg, Nat.cast_succ]
    field_simp
    ring

private lemma derivatives (n : ℕ) (x : ℝ) :
    HasDerivAt (F n) (P n x) x ∧
    ∃ d, HasDerivAt (P n) d x ∧ ((2*x-1)^2-1)*d = 4*n*((n:ℝ)+1)*F n x := by
  induction n with
  | zero =>
    simp only [P, F, leg, Nat.cast_zero, mul_zero, zero_mul]
    exact ⟨hasDerivAt_id' x, 0, hasDerivAt_const x 1, mul_zero _⟩
  | succ n ih =>
    obtain ⟨hf,d,hp,hd⟩ := ih
    have hz := ((hasDerivAt_id' x).const_mul (2:ℝ)).sub_const 1
    have ha := (((((hz.pow 2).sub_const 1).mul hp).add
      ((hz.const_mul (2*(n:ℝ))).mul hf)).div_const (2*((n:ℝ)+2)))
    have hb := (hz.mul hp).add (hf.const_mul (2*(n:ℝ)))
    simp only [P, F, leg, Nat.cast_succ]
    constructor
    · convert ha using 1 <;> try rfl
      norm_num [Pi.pow_apply]
      field_simp
      linear_combination -hd
    · refine ⟨_, hb, ?_⟩
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      field_simp
      linear_combination 2*(2*x-1)*hd

private lemma atZero (n : ℕ) : F n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [F, leg, show (leg n 0).2 = 0 from ih]

private lemma energy (n : ℕ) (x : ℝ) :
    (1-(2*x-1)^2)*(P (n+1) x)^2 +
      (2*((n:ℝ)+2)*F (n+1) x)^2 ≤ 1-(2*x-1)^2 := by
  have step (k : ℕ) :
      (1-(2*x-1)^2)*(P (k+1) x)^2 + (2*((k:ℝ)+2)*F (k+1) x)^2 =
      (1-(2*x-1)^2)*(P k x)^2 + (2*k*F k x)^2 := by
    simp only [P, F, leg]
    rw [mul_div_cancel₀ _ (by positivity : 2*((k:ℝ)+2) ≠ 0)]
    ring
  induction n with
  | zero => rw [step]; simp [P, F, leg]
  | succ n ih =>
    rw [step, Nat.cast_succ]
    apply le_trans _ ih
    apply add_le_add_right
    simp only [mul_pow]
    gcongr
    linarith

private def q (t : ℝ) := 1/2 + 2*t - 2*t^2

private lemma envelope {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    |F n x| ≤ q x / (2*((n:ℝ)+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hw : 0 ≤ 1-(2*x-1)^2 := by nlinarith
  have he : (2*((k:ℝ)+2)*F (k+1) x)^2 ≤ 1-(2*x-1)^2 :=
    le_trans (le_add_of_nonneg_left (mul_nonneg hw (sq_nonneg (P (k+1) x)))) (energy k x)
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos
    (by positivity : 0 < 2*((↑(k+1):ℝ)+1)), ← abs_mul]
  rw [Nat.cast_succ, add_assoc, show (1:ℝ)+1=2 by norm_num]
  apply le_of_sq_le_sq
  · rw [sq_abs]
    apply he.trans
    unfold q
    nlinarith [sq_nonneg ((2*x-1)^2)]
  · unfold q
    nlinarith

private def D (m : ℕ) (t : ℝ) := (m:ℝ)*t^(m-1)

private lemma moment (m : ℕ) :
    (∫ t in (0:ℝ)..1, D m t * q t) ≤ 1/2 + 2*(m:ℝ)/((m+1)*(m+2)) := by
  cases m with
  | zero => norm_num [D]
  | succ k =>
    have e : (fun t => D (k+1) t * q t) =
        (fun t : ℝ => ((k:ℝ)+1) * ((1/2)*t^k + 2*t^(k+1) - 2*t^(k+2))) := by
      funext t
      simp only [D, q, Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
      ring
    rw [e, integral_const_mul, integral_sub, integral_add,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_pow, integral_pow, integral_pow]
    · simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_succ]
      apply le_of_eq
      field_simp
      ring
    all_goals apply Continuous.intervalIntegrable; fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_115992_c2.main := by
  intro n m hmn
  dsimp only
  have hn : 0 < n := by omega
  constructor
  · have h : (m:ℝ) < n := by exact_mod_cast hmn
    have ha : (m:ℝ)/((m+1)*(m+2)) < 1/4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((m:ℝ)-1)]
    exact lt_trans (div_lt_div_of_pos_right (by linarith : 3/4 +
      (m:ℝ)/((m+1)*(m+2)) < 1) (by positivity : 0 < (n:ℝ)+1))
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  intro x hx hy
  have cp : Continuous (P n) := continuous_iff_continuousAt.mpr fun t =>
    (derivatives n t).2.choose_spec.1.continuousAt
  have cf : Continuous (F n) := continuous_iff_continuousAt.mpr fun t =>
    (derivatives n t).1.continuousAt
  have cd : Continuous (D m) := by unfold D; fun_prop
  have cq : Continuous q := by unfold q; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun y : ℝ => y^m) (D m t) t := by
    have h := (hasDerivAt_id' t).pow m
    rw [mul_one] at h
    exact h
  have ib := integral_mul_deriv_eq_deriv_mul (a := 0) (b := x)
    (fun t _ => hd t) (fun t _ => (derivatives n t).1)
    (cd.intervalIntegrable _ _) (cp.intervalIntegrable _ _)
  simp_rw [shifted_eq]
  simp_rw [show ∀ t : ℝ, P n t * t^m = t^m * P n t from fun t => mul_comm _ _]
  rw [ib, atZero, mul_zero, sub_zero]
  let c := 2*((n:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  have h1 : |x^m * F n x| ≤ 1/c := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx m)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx hy)).trans ?_
    exact (envelope hn hx hy).trans (div_le_div_of_nonneg_right
      (by unfold q; nlinarith [sq_nonneg (2*x-1)]) hc.le)
  have h2 : |∫ t in (0:ℝ)..x, D m t * F n t| ≤
      (1/2 + 2*(m:ℝ)/((m+1)*(m+2)))/c := by
    have ci : Continuous (fun t => D m t * q t / c) := (cd.mul cq).div_const _
    refine (abs_integral_le_integral_abs hx).trans ?_
    calc
      _ ≤ ∫ t in (0:ℝ)..x, D m t * q t / c := by
        apply integral_mono_on hx ((cd.mul cf).abs.intervalIntegrable _ _)
          (ci.intervalIntegrable _ _)
        intro t ht
        have ht0 := ht.1
        have hdt : 0 ≤ D m t := by unfold D; positivity
        rw [Pi.mul_apply, abs_mul, abs_of_nonneg hdt, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (envelope hn ht0 (ht.2.trans hy)) hdt
      _ ≤ ∫ t in (0:ℝ)..1, D m t * q t / c := by
        apply integral_mono_interval le_rfl hx hy _ (ci.intervalIntegrable _ _)
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 := ht.1
        have hq : 0 ≤ q t := by unfold q; nlinarith [ht.2]
        change 0 ≤ D m t * q t / c
        unfold D
        positivity
      _ ≤ _ := by
        rw [integral_div]
        exact div_le_div_of_nonneg_right (moment m) hc.le
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold c
  field_simp
  ring

end

