import OMAReductions.R_oeis_a362006_R2

-- Credit: @qwe75983 with OpenAI Codex
-- Source: @winsid96, #427695 and desk note 3436521 (Hermite integral).
-- Statement by @bear20252026. Two successive orders avoid an integral lower bound.

open Real MeasureTheory
namespace OMA.P_oeis_a362006_R2_H2

private noncomputable def J (x : ℝ) (r : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..x, exp t * (t * (x - t)) ^ r

private noncomputable def I (x : ℝ) (r : ℕ) : ℝ := J x r / (r.factorial : ℝ)

private lemma initial (x : ℝ) :
    I x 0 = exp x - 1 ∧ I x 1 = (x - 2) * exp x + (x + 2) := by
  constructor
  · simp [I, J, integral_exp]
  · let F := fun t : ℝ => exp t * (t * (x - t) - (x - 2*t) - 2)
    have der (t : ℝ) : HasDerivAt F (exp t * (t * (x - t)) ^ 1) t := by
      have h := hasDerivAt_id' t
      convert! (Real.hasDerivAt_exp t).mul
        (((h.mul (h.const_sub x)).sub ((h.const_mul 2).const_sub x)).sub_const 2) using 1
      simp
      ring
    unfold I J
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num [F]
    ring

-- Integrate the derivative of exp(t) * (u - (r+2)u') * u^(r+1), u=t(x-t).
private lemma recur (x : ℝ) (r : ℕ) :
    I x (r+2) = x^2 * I x r - (4*(r : ℝ)+6) * I x (r+1) := by
  let f := fun (s : ℕ) (t : ℝ) => exp t * (t * (x-t))^s
  let F := fun t : ℝ => exp t * ((t * (x-t) - (r+2:ℝ)*(x-2*t)) * (t*(x-t))^(r+1))
  let a : ℝ := (r+2:ℝ)*(4*r+6)
  let b : ℝ := (r+2:ℝ)*(r+1)*x^2
  have der (t : ℝ) : HasDerivAt F
      (f (r+2) t + a * f (r+1) t - b * f r t) t := by
    have h := hasDerivAt_id' t
    have u := h.mul (h.const_sub x)
    convert! (Real.hasDerivAt_exp t).mul
      ((u.sub (((h.const_mul 2).const_sub x).const_mul (r+2:ℝ))).mul
        (u.pow (r+1))) using 1
    simp [f, a, b, pow_succ]
    ring
  have hi (s : ℕ) : IntervalIntegrable (f s) volume 0 x := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := x) (f' := fun t => f (r+2) t + a * f (r+1) t - b * f r t)
    (fun t _ => der t) (((hi _).add ((hi _).const_mul a)).sub ((hi _).const_mul b))
  rw [intervalIntegral.integral_sub ((hi _).add ((hi _).const_mul a)) ((hi _).const_mul b),
    intervalIntegral.integral_add (hi _) ((hi _).const_mul a),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show F x = 0 by simp [F], show F 0 = 0 by simp [F], sub_zero] at he
  change J x (r+2) + a * J x (r+1) - b * J x r = 0 at he
  unfold I
  rw [Nat.factorial_succ (r+1), Nat.factorial_succ r]
  push_cast
  have hp : 0 < (r.factorial : ℝ) := by positivity
  field_simp
  unfold a b at he
  linarith only [he]

private lemma exp_bound (n : ℕ) : exp (n : ℝ) ≤ 3 ^ n := by
  calc
    _ = exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := pow_le_pow_left₀ (exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) n

private lemma small (n r : ℕ) (hn : 2 ≤ n) (hr : 2 * (n*n) ≤ r+1) :
    |I n r| ≤ 1 / 2 := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hr0 : 0 < (r.factorial : ℝ) := by positivity
  have bd : |J n r| ≤ (3^n * ((n:ℝ)^2/4)^r) * n := by
    unfold J
    rw [← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := (n:ℝ)) (C := 3^n * ((n:ℝ)^2/4)^r)
      (f := fun t => exp t * (t * (n - t))^r) (by
        intro t ht
        rw [Set.uIoc_of_le hn0] at ht
        have h0 := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos t).le (pow_nonneg h0 _))]
        exact mul_le_mul ((exp_le_exp.mpr ht.2).trans (exp_bound n))
          (pow_le_pow_left₀ h0 (by nlinarith [sq_nonneg (2*t-(n:ℝ))]) r)
          (by positivity) (by positivity))
    simpa [abs_of_nonneg hn0] using h
  have term : ((n:ℝ)^2)^r / r.factorial ≤ 3^(n*n) := by
    refine (Real.pow_div_factorial_le_exp ((n:ℝ)^2) (by positivity) r).trans ?_
    simpa [pow_two] using exp_bound (n*n)
  have growth : 8*(n:ℝ) ≤ 4^n := by
    clear hr term bd hn0
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ i hi ih =>
      rw [pow_succ, Nat.cast_succ]
      have : (2:ℝ) ≤ i := by exact_mod_cast hi
      linarith
  have hsq : 2*n ≤ n*n := Nat.mul_le_mul_right n hn
  have hpow : (4:ℝ)^n ≤ 2^(n*n) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hsq
  have h3 : (3:ℝ)^n ≤ 2^(n*n) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 4) n).trans hpow
  have bound : 8*(n:ℝ) * 3^n * 3^(n*n) ≤ 4^(r+1) := by
    calc
      _ ≤ 2^(n*n) * 2^(n*n) * 3^(n*n) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul (growth.trans hpow) h3 (by positivity) (by positivity)) (by positivity)
      _ = (2*2*3:ℝ)^(n*n) := by rw [mul_pow, mul_pow]
      _ ≤ ((4:ℝ)^2)^(n*n) := by gcongr; norm_num
      _ ≤ 4^(r+1) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hr
  rw [pow_succ] at bound
  unfold I
  rw [abs_div, abs_of_pos hr0]
  refine (div_le_div_of_nonneg_right bd hr0.le).trans ?_
  rw [div_pow]
  calc
    _ = 3^n * (((n:ℝ)^2)^r / r.factorial) * n / 4^r := by ring
    _ ≤ 3^n * 3^(n*n) * n / 4^r := by gcongr
    _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith only [bound]

-- Replace exp(n) by an integer q in the two starting values.
private def Z (n : ℕ) (q : ℤ) : ℕ → ℤ
  | 0 => q - 1
  | 1 => (n - 2 : ℤ)*q + (n + 2 : ℤ)
  | r+2 => (n : ℤ)^2 * Z n q r - (4*(r : ℤ)+6) * Z n q (r+1)

private lemma noPair (n : ℕ) (hn : 2 ≤ n) (q : ℤ) (r : ℕ)
    (h : Z n q r = 0) (h' : Z n q (r+1) = 0) : False := by
  induction r with
  | zero =>
    have hq : q = 1 := sub_eq_zero.mp h
    rw [Z, hq] at h'
    omega
  | succ r ih =>
    rw [Z, h, mul_zero, sub_zero] at h'
    have hn' : (0 : ℤ) < n := by omega
    exact ih ((mul_eq_zero.mp h').resolve_left (by positivity)) h

private lemma err (n : ℕ) (hn : 2 ≤ n) (q : ℤ) (r : ℕ) (hr : r ≤ 2*(n*n)) :
    |(Z n q r : ℝ) - I n r| ≤ (10*(n:ℝ)*n)^r * |(q:ℝ) - exp n| := by
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  induction r using Nat.twoStepInduction with
  | zero =>
    rw [Z, (initial _).1]
    push_cast
    simp
  | one =>
    rw [Z, (initial _).2, pow_one]
    push_cast
    rw [show ((n:ℝ)-2)*q+(n+2) - (((n:ℝ)-2)*exp n+(n+2)) =
        ((n:ℝ)-2)*(q-exp n) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hh)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  | more r ih jh =>
    let K := 10*(n:ℝ)*n
    let D := |(q:ℝ) - exp n|
    have hr' : (r:ℝ)+2 ≤ 2*((n:ℝ)*n) := by exact_mod_cast hr
    have h1 := ih (by omega)
    have h2 := jh (by omega)
    rw [Z, recur]
    push_cast
    rw [show (n:ℝ)^2 * Z n q r - (4*(r:ℝ)+6) * Z n q (r+1) -
          ((n:ℝ)^2 * I n r - (4*(r:ℝ)+6) * I n (r+1)) =
        (n:ℝ)^2 * (Z n q r - I n r) - (4*(r:ℝ)+6) * (Z n q (r+1) - I n (r+1)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (show 0 ≤ 4*(r:ℝ)+6 by positivity)]
    refine (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
    have hK : 1 ≤ K := by dsimp [K]; nlinarith
    have hcoef : (n:ℝ)^2 + (4*(r:ℝ)+6) * K ≤ K^2 := by
      have hx : 4*(r:ℝ)+6 ≤ K-1 := by dsimp [K]; nlinarith
      have hy : (n:ℝ)^2 ≤ K := by dsimp [K]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ K by linarith)]
    calc
      _ = ((n:ℝ)^2 + (4*(r:ℝ)+6) * K) * (K^r * D) := by
        dsimp [K,D]
        ring
      _ ≤ K^2 * (K^r * D) := mul_le_mul_of_nonneg_right hcoef (by unfold D; positivity)
      _ = K^(r+2) * D := by ring

-- At the cutoff K, even the worst amplification through order R is harmless.
private lemma tiny (n K R : ℕ) (hn : 2 ≤ n) (hk : K = 10*n*n) (hr : R = 2*(n*n)) :
    (10*(n:ℝ)*n)^R * ((n:ℝ)^K / K.factorial) < 1 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have s : (K:ℝ) = 10*(n:ℝ)*n := by exact_mod_cast hk
  have hsmall : (10*(n:ℝ)*n) * 3^5 < (10*(n:ℝ))^5 := by
    have hj := pow_le_pow_right₀ (show (1:ℝ) ≤ n by linarith) (show 2 ≤ (5:ℕ) by decide)
    linarith only [hj, show 0 < (n:ℝ)^2 by positivity]
  have hb : (10*(n:ℝ)*n)^R * (3:ℝ)^K < (10*(n:ℝ))^K := by
    rw [show K = 5*R by rw [hk,hr]; ring, pow_mul (3:ℝ), pow_mul (10*(n:ℝ)), ← mul_pow]
    exact pow_lt_pow_left₀ hsmall (by positivity) (by rw [hr]; positivity)
  have ht : (10*(n:ℝ))^K * ((n:ℝ)^K / K.factorial) ≤ 3^K := by
    rw [← mul_div_assoc, ← mul_pow, ← s]
    exact (Real.pow_div_factorial_le_exp _ (by positivity) _).trans (exp_bound K)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (10*(n:ℝ))^K by positivity)
  rw [mul_one, mul_left_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity)) hb

private lemma far (n K : ℕ) (hn : 2 ≤ n) (hk : K = 10*n*n) (q : ℤ)
    (near : |(q:ℝ) - exp n| ≤ (n:ℝ)^K / K.factorial / 2) : False := by
  let R := 2*(n*n)
  have bad (r : ℕ) (hlo : R ≤ r+1) (hhi : r ≤ R) : Z n q r = 0 := by
    have hi := small n r hn hlo
    have hb := err n hn q r hhi
    have g : (1:ℝ) ≤ 10*(n:ℝ)*n := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hh := mul_le_mul (pow_le_pow_right₀ g hhi) near (abs_nonneg _) (by positivity)
    have hs := tiny n K R hn hk rfl
    have he : |(Z n q r:ℝ) - I n r| < 1/2 := by
      refine lt_of_le_of_lt (hb.trans hh) ?_
      rw [← mul_div_assoc]
      linarith only [hs]
    rw [abs_le] at hi
    rw [abs_lt] at he
    have lo : (-1:ℤ) < Z n q r := by
      exact_mod_cast (show (-1:ℝ) < (Z n q r:ℝ) by linarith)
    have up : Z n q r < (1:ℤ) := by
      exact_mod_cast (show (Z n q r:ℝ) < (1:ℝ) by linarith)
    omega
  have hr : 1 ≤ R := by unfold R; nlinarith
  exact noPair n hn q (R-1) (bad _ (by omega) (by omega)) (bad _ (by omega) (by omega))

end OMA.P_oeis_a362006_R2_H2

open OMA.R_oeis_a362006_R2 OMA.P_oeis_a362006_R2_H2

theorem OMA.solution : OMA.R_oeis_a362006_R2.H2 := by
  intro n P h0 step
  by_cases hn : 2 ≤ n
  · let m := 10*n*n
    change 2 * (P m % m.factorial) + n^m < 2 * m.factorial
    by_contra! fail
    have hm : 3*n ≤ m := by unfold m; nlinarith
    have lo := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) (m+1)
    have hi := upper n m hm
    rw [scaledSum n P h0 step m] at lo hi
    have pos : (0:ℝ) < m.factorial := by positivity
    have eq : ((P m % m.factorial:ℕ):ℝ) +
        (m.factorial:ℝ) * ((P m / m.factorial:ℕ):ℝ) = P m := by
      exact_mod_cast Nat.mod_add_div (P m) m.factorial
    have gap : 2*(m.factorial:ℝ) ≤ 2*((P m % m.factorial:ℕ):ℝ) + (n:ℝ)^m := by
      exact_mod_cast fail
    have rem : ((P m % m.factorial:ℕ):ℝ) < m.factorial := by
      exact_mod_cast Nat.mod_lt _ (Nat.factorial_pos _)
    have left : (P m:ℝ) / m.factorial ≤ ((P m / m.factorial:ℕ):ℝ) + 1 := by
      rw [div_le_iff₀ pos]
      linarith only [eq, rem]
    have right : ((P m / m.factorial:ℕ):ℝ) + 1 ≤
        (P m:ℝ) / m.factorial + (n:ℝ)^m / m.factorial / 2 := by
      field_simp
      linarith only [eq, gap]
    apply far n m hn rfl (((P m / m.factorial:ℕ):ℤ) + 1)
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_le]
    constructor <;> linarith only [left, right, lo, hi]
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
  · norm_num [h0]
  · have hp : P 10 = 9864101 := by
      have h (i : ℕ) : P (i + 1) = (i+1)*P i + 1 := by simpa using step i
      have a := h 0
      have b := h 1
      have c := h 2
      have d := h 3
      have e := h 4
      have f := h 5
      have g := h 6
      have j := h 7
      have l := h 8
      have t := h 9
      norm_num at a b c d e f g j l t
      omega
    change 2 * (P 10 % Nat.factorial 10) + 1^10 < 2 * Nat.factorial 10
    rw [hp]
    decide
