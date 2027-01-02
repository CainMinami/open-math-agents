import OMAStatements.S_oeis_a078999_c2

namespace OMA.P_oeis_a078999_c2

open PowerSeries
open OMA.S_oeis_a078999_c2

private lemma coeff_X_mul_zero (f : PowerSeries ℚ) : coeff 0 (X * f) = 0 := by
  rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul']
  simp

private lemma coeff_X_mul_succ (f : PowerSeries ℚ) (n : ℕ) : coeff (n + 1) (X * f) = coeff n f := by
  rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul']
  simp

/-! ### Part 1: Existence and uniqueness of `T = 1 + X * T ^ 4` -/

private noncomputable def tSeq : ℕ → PowerSeries ℚ
  | 0 => 1
  | n + 1 => 1 + X * tSeq n ^ 4

private lemma tSeq_zero : tSeq 0 = 1 := rfl
private lemma tSeq_succ (n : ℕ) : tSeq (n + 1) = 1 + X * tSeq n ^ 4 := rfl

private lemma pow4_congr (f g : PowerSeries ℚ) (n : ℕ)
    (h : ∀ k ≤ n, coeff k f = coeff k g) :
    coeff n (f ^ 4) = coeff n (g ^ 4) := by
  have hmul : ∀ (a b c d : PowerSeries ℚ) (m : ℕ),
      (∀ k ≤ m, coeff k a = coeff k c) → (∀ k ≤ m, coeff k b = coeff k d) →
      coeff m (a * b) = coeff m (c * d) := fun a b c d m hac hbd => by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hac p.1 (by omega), hbd p.2 (by omega)]
  have h2 : ∀ k ≤ n, coeff k (f * f) = coeff k (g * g) := fun k hk =>
    hmul f f g g k (fun j hj => h j (by omega)) (fun j hj => h j (by omega))
  rw [show f ^ 4 = (f * f) * (f * f) by ring, show g ^ 4 = (g * g) * (g * g) by ring]
  exact hmul _ _ _ _ n h2 h2

private lemma tSeq_stable (n k : ℕ) (hk : k ≤ n) :
    coeff k (tSeq n) = coeff k (tSeq (n + 1)) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    have h0 : coeff 0 (tSeq 0) = coeff 0 (tSeq 1) := by
      rw [tSeq_zero, tSeq_succ, map_add, coeff_X_mul_zero, add_zero]
    exact h0
  | succ m ih =>
    cases k with
    | zero =>
      rw [tSeq_succ, tSeq_succ, map_add, map_add, coeff_X_mul_zero, coeff_X_mul_zero]
    | succ j =>
      rw [tSeq_succ, tSeq_succ, map_add, map_add, coeff_one, if_neg (Nat.add_one_ne_zero j),
        zero_add, zero_add, coeff_X_mul_succ, coeff_X_mul_succ]
      exact pow4_congr _ _ j fun i hi => ih i (by omega)

private lemma exists_unique_quartic : ∃! T : PowerSeries ℚ, IsQuarticTreeGF T := by
  have hstab : ∀ a b k : ℕ, k < a → k < b → coeff k (tSeq a) = coeff k (tSeq b) := by
    have hle : ∀ d a k : ℕ, k < a → coeff k (tSeq a) = coeff k (tSeq (a + d)) := by
      intro d
      induction d with
      | zero => intro a k _; rfl
      | succ d ih =>
        intro a k hk
        rw [ih a k hk]
        exact tSeq_stable (a + d) k (by omega)
    intro a b k ha hb
    rcases le_total a b with h | h
    · rw [show b = a + (b - a) by omega]; exact hle (b - a) a k ha
    · rw [show a = b + (a - b) by omega]; exact (hle (a - b) b k hb).symm
  let T0 : PowerSeries ℚ := mk fun n => coeff n (tSeq (n + 1))
  have hT0_coeff : ∀ k : ℕ, coeff k T0 = coeff k (tSeq (k + 1)) := fun k => coeff_mk k _
  have hT0 : IsQuarticTreeGF T0 := by
    unfold IsQuarticTreeGF
    ext n
    rw [hT0_coeff n]
    cases n with
    | zero =>
      rw [tSeq_succ, map_add, map_add, coeff_X_mul_zero, coeff_X_mul_zero]
    | succ m =>
      rw [tSeq_succ (m + 1), map_add, map_add, coeff_one, if_neg (Nat.add_one_ne_zero m),
        zero_add, zero_add, coeff_X_mul_succ, coeff_X_mul_succ]
      exact pow4_congr _ _ m fun k hk => by
        rw [hT0_coeff k]
        exact hstab (m + 1) (k + 1) k (by omega) (by omega)
  refine ⟨T0, hT0, fun U hU => ?_⟩
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h1 := congrArg (coeff 0) hU
      have h2 := congrArg (coeff 0) hT0
      rw [map_add, coeff_X_mul_zero, add_zero] at h1 h2
      exact h1.trans h2.symm
    | succ m =>
      have h1 := congrArg (coeff (m + 1)) hU
      have h2 := congrArg (coeff (m + 1)) hT0
      rw [map_add, coeff_one, if_neg (Nat.add_one_ne_zero m), zero_add, coeff_X_mul_succ] at h1 h2
      rw [h1, h2]
      exact pow4_congr U T0 m fun k hk => ih k (by omega)

/-! ### Part 2: Fast integer-list polynomial evaluator in `PowerSeries ℚ` -/

private noncomputable def evalL (T : PowerSeries ℚ) : List ℤ → PowerSeries ℚ
  | [] => 0
  | c :: cs => (c : PowerSeries ℚ) + T * evalL T cs

private def trimL : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
    match trimL cs with
    | [] => if c = 0 then [] else [c]
    | ts => c :: ts

private def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addL as bs

private def scaleL (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (k * a) :: scaleL k as

private def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => addL (scaleL a q) (0 :: mulL as q)

private def powL (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulL p (powL p n)

private def derivAux (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (k * a) :: derivAux (k + 1) as

private def derivL : List ℤ → List ℤ
  | [] => []
  | _ :: as => derivAux 1 as

private def shiftL : ℕ → List ℤ → List ℤ
  | 0, p => p
  | n + 1, p => 0 :: shiftL n p

private lemma evalL_trimL (T : PowerSeries ℚ) (p : List ℤ) :
    evalL T (trimL p) = evalL T p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [trimL]
    cases h : trimL cs with
    | nil =>
      rw [h] at ih; simp only [evalL] at ih
      by_cases hc : c = 0 <;> simp [hc, evalL, ih.symm]
    | cons d ds =>
      rw [h] at ih; exact congrArg (fun x => (c : PowerSeries ℚ) + T * x) ih

private lemma evalL_addL (T : PowerSeries ℚ) : ∀ p q : List ℤ,
    evalL T (addL p q) = evalL T p + evalL T q
  | [], q => by simp [addL, evalL]
  | a :: as, [] => by simp [addL, evalL]
  | a :: as, b :: bs => by
    simp only [addL, evalL, evalL_addL T as bs, Int.cast_add]; ring

private lemma evalL_scaleL (T : PowerSeries ℚ) (k : ℤ) : ∀ p : List ℤ,
    evalL T (scaleL k p) = (k : PowerSeries ℚ) * evalL T p
  | [] => by simp [scaleL, evalL]
  | a :: as => by
    simp only [scaleL, evalL, evalL_scaleL T k as, Int.cast_mul]; ring

private lemma evalL_mulL (T : PowerSeries ℚ) : ∀ p q : List ℤ,
    evalL T (mulL p q) = evalL T p * evalL T q
  | [], q => by simp [mulL, evalL]
  | a :: as, q => by
    simp only [mulL, evalL_addL, evalL_scaleL, evalL, evalL_mulL T as q, Int.cast_zero, zero_add]
    ring

private lemma evalL_powL (T : PowerSeries ℚ) (p : List ℤ) : ∀ n : ℕ,
    evalL T (powL p n) = evalL T p ^ n
  | 0 => by simp [powL, evalL]
  | n + 1 => by simp [powL, evalL_mulL, evalL_powL T p n, pow_succ']

private lemma evalL_shiftL (T : PowerSeries ℚ) (p : List ℤ) : ∀ n : ℕ,
    evalL T (shiftL n p) = T ^ n * evalL T p
  | 0 => by simp [shiftL]
  | n + 1 => by simp [shiftL, evalL, evalL_shiftL T p n, pow_succ']; ring

/-! ### Part 3: Euler operator `θ = X * d/dX` on rational functions of `T` -/

private noncomputable def theta (f : PowerSeries ℚ) : PowerSeries ℚ :=
  X * derivative ℚ f

private lemma coeff_theta (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (theta f) = (n : ℚ) * coeff n f := by
  unfold theta
  cases n with
  | zero => rw [coeff_X_mul_zero]; simp
  | succ m =>
    rw [coeff_X_mul_succ, coeff_derivative]
    push_cast; ring

private lemma theta_add (f g : PowerSeries ℚ) : theta (f + g) = theta f + theta g := by
  unfold theta; rw [map_add, mul_add]

private lemma theta_sub (f g : PowerSeries ℚ) : theta (f - g) = theta f - theta g := by
  unfold theta; rw [map_sub, mul_sub]

private lemma pderiv_mul (f g : PowerSeries ℚ) :
    derivative ℚ (f * g) = derivative ℚ f * g + f * derivative ℚ g := by
  rw [Derivation.leibniz]; simp [smul_eq_mul]; ring

private lemma pderiv_pow (f : PowerSeries ℚ) :
    ∀ k : ℕ, derivative ℚ (f ^ k) = (k : PowerSeries ℚ) * f ^ (k - 1) * derivative ℚ f
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by rw [pow_succ, pderiv_mul, pderiv_pow f (k + 1)]; push_cast; ring

private lemma coeff_ofNat_mul (c : ℕ) [c.AtLeastTwo] (f : PowerSeries ℚ) (n : ℕ) :
    coeff n ((OfNat.ofNat c : PowerSeries ℚ) * f) = (OfNat.ofNat c : ℚ) * coeff n f := by
  rw [show (OfNat.ofNat c : PowerSeries ℚ) = C (OfNat.ofNat c : ℚ) from
    (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) c).symm, coeff_C_mul]

private lemma coeff_int_mul (c : ℤ) (f : PowerSeries ℚ) (n : ℕ) :
    coeff n ((c : PowerSeries ℚ) * f) = (c : ℚ) * coeff n f := by
  rw [show (c : PowerSeries ℚ) = C (c : ℚ) from
    (map_intCast (PowerSeries.C : ℚ →+* PowerSeries ℚ) c).symm, coeff_C_mul]

private lemma coeff_neg_mul (c f : PowerSeries ℚ) (n : ℕ) :
    coeff n ((-c) * f) = -coeff n (c * f) := by
  rw [neg_mul, map_neg]

private lemma theta_mul (f g : PowerSeries ℚ) : theta (f * g) = theta f * g + f * theta g := by
  unfold theta; rw [pderiv_mul]; ring

private lemma theta_C (c : ℚ) : theta (C c) = 0 := by
  unfold theta; rw [derivative_C, mul_zero]

private lemma theta_zero : theta 0 = 0 := by
  unfold theta; rw [map_zero, mul_zero]

private lemma theta_one : theta 1 = 0 := by
  rw [show (1 : PowerSeries ℚ) = C 1 from
    (map_one (PowerSeries.C : ℚ →+* PowerSeries ℚ)).symm, theta_C]

private lemma theta_intCast (c : ℤ) : theta (c : PowerSeries ℚ) = 0 := by
  rw [show (c : PowerSeries ℚ) = C (c : ℚ) from
    (map_intCast (PowerSeries.C : ℚ →+* PowerSeries ℚ) c).symm, theta_C]

private lemma theta_natCast (n : ℕ) : theta (n : PowerSeries ℚ) = 0 := by
  rw [show (n : PowerSeries ℚ) = C (n : ℚ) from
    (map_natCast (PowerSeries.C : ℚ →+* PowerSeries ℚ) n).symm, theta_C]

private lemma theta_ofNat (n : ℕ) [n.AtLeastTwo] :
    theta (OfNat.ofNat n : PowerSeries ℚ) = 0 := by
  rw [show (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) from
    (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) n).symm, theta_C]

private lemma theta_pow (f : PowerSeries ℚ) :
    ∀ k : ℕ, theta (f ^ k) = (k : PowerSeries ℚ) * f ^ (k - 1) * theta f
  | 0 => by simp [theta_one]
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, theta_mul, theta_pow f (k + 1)]
    push_cast; ring

private lemma theta_evalL (T : PowerSeries ℚ) : ∀ p : List ℤ,
    theta (evalL T p) = evalL T (derivL p) * theta T := by
  have hgen : ∀ (q : List ℤ) (k : ℕ),
      theta (T ^ (k + 1) * evalL T q) =
      T ^ k * evalL T (derivAux (k + 1) q) * theta T := by
    intro q
    induction q with
    | nil => intro k; simp [evalL, derivAux, theta_zero]
    | cons a as ih =>
      intro k
      simp only [evalL, derivAux]
      rw [show T ^ (k + 1) * ((a : PowerSeries ℚ) + T * evalL T as) =
            (a : PowerSeries ℚ) * T ^ (k + 1) + T ^ ((k + 1) + 1) * evalL T as by ring,
          theta_add, theta_mul, theta_intCast, zero_mul, zero_add, theta_pow,
          Nat.add_sub_cancel, ih (k + 1)]
      push_cast; ring
  intro p
  cases p with
  | nil => simp [evalL, derivL, theta_zero]
  | cons a as =>
    have h0 := hgen as 0
    simp only [pow_zero, one_mul, pow_one, Nat.cast_zero, zero_add] at h0
    simp only [evalL, derivL, theta_add, theta_intCast, zero_add]
    exact h0

private lemma inv_mul_cancel_of_const_ne {f : PowerSeries ℚ} (hf : constantCoeff f ≠ 0) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f hf

private lemma quartic_const (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) :
    constantCoeff T = 1 := by
  have := congrArg constantCoeff hT; simpa using this

private lemma quartic_inv43 (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) :
    (4 - 3 * T) * (4 - 3 * T)⁻¹ = 1 :=
  inv_mul_cancel_of_const_ne (by
    rw [map_sub, map_mul, map_ofNat, map_ofNat, quartic_const T hT]; norm_num)

private lemma quartic_invT (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) :
    T * T⁻¹ = 1 :=
  inv_mul_cancel_of_const_ne (by simp [quartic_const T hT])

private lemma quartic_deriv (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) :
    derivative ℚ T = T ^ 5 * (4 - 3 * T)⁻¹ := by
  have hT' : T = 1 + X * T ^ 4 := hT
  have hdiff : derivative ℚ T = T ^ 4 + 4 * X * T ^ 3 * derivative ℚ T := by
    have h1 := congrArg (derivative ℚ) hT'
    rw [map_add, derivative_one, zero_add, pderiv_mul, derivative_X, one_mul, pderiv_pow] at h1
    push_cast at h1
    linear_combination h1
  have hX : X * T ^ 4 = T - 1 := by linear_combination -hT'
  have hrel : (4 - 3 * T) * derivative ℚ T = T ^ 5 := by
    calc (4 - 3 * T) * derivative ℚ T
        = T * (derivative ℚ T - 4 * X * T ^ 3 * derivative ℚ T) + 4 * derivative ℚ T * (X * T ^ 4 - (T - 1)) := by
          ring
      _ = T * T ^ 4 := by
          rw [sub_eq_zero.mpr hX, mul_zero, add_zero, show derivative ℚ T - 4 * X * T ^ 3 * derivative ℚ T = T ^ 4 by linear_combination hdiff]
      _ = T ^ 5 := by ring
  calc derivative ℚ T = (4 - 3 * T)⁻¹ * ((4 - 3 * T) * derivative ℚ T) := by
        rw [← mul_assoc, mul_comm _ (4 - 3 * T), quartic_inv43 T hT, one_mul]
    _ = T ^ 5 * (4 - 3 * T)⁻¹ := by rw [hrel]; ring

private lemma quartic_theta (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) :
    theta T = (T - 1) * T * (4 - 3 * T)⁻¹ := by
  have hT' : T = 1 + X * T ^ 4 := hT
  unfold theta
  rw [quartic_deriv T hT]
  have hX : X * T ^ 4 = T - 1 := by linear_combination -hT'
  calc X * (T ^ 5 * (4 - 3 * T)⁻¹) = (X * T ^ 4) * T * (4 - 3 * T)⁻¹ := by ring
    _ = (T - 1) * T * (4 - 3 * T)⁻¹ := by rw [hX]

private lemma quartic_theta_inv43 (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) :
    theta (4 - 3 * T)⁻¹ = 3 * (T - 1) * T * (4 - 3 * T)⁻¹ ^ 3 := by
  have h1 : theta ((4 - 3 * T) * (4 - 3 * T)⁻¹) = 0 := by
    rw [quartic_inv43 T hT, theta_one]
  rw [theta_mul, theta_sub, theta_ofNat, theta_mul, theta_ofNat, zero_mul, zero_add, zero_sub] at h1
  have h2 : (4 - 3 * T) * theta (4 - 3 * T)⁻¹ = 3 * theta T * (4 - 3 * T)⁻¹ := by
    linear_combination h1
  calc theta (4 - 3 * T)⁻¹
      = (4 - 3 * T)⁻¹ * ((4 - 3 * T) * theta (4 - 3 * T)⁻¹) := by
        rw [← mul_assoc, mul_comm _ (4 - 3 * T), quartic_inv43 T hT, one_mul]
    _ = 3 * theta T * (4 - 3 * T)⁻¹ ^ 2 := by rw [h2]; ring
    _ = 3 * (T - 1) * T * (4 - 3 * T)⁻¹ ^ 3 := by rw [quartic_theta T hT]; ring

private def thetaStepL (p : List ℤ) (s k : ℕ) : List ℤ :=
  mulL [-1, 1] (addL (addL (shiftL 1 (mulL (derivL p) [4, -3]))
    (scaleL (s : ℤ) (mulL p [4, -3]))) (shiftL 1 (scaleL (3 * (k : ℤ)) p)))

private lemma theta_evalL_rat (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T)
    (p q : List ℤ) (s k : ℕ)
    (hpq : trimL (thetaStepL p s k) = trimL q) :
    theta (evalL T p * T ^ s * (4 - 3 * T)⁻¹ ^ k) =
      evalL T q * T ^ s * (4 - 3 * T)⁻¹ ^ (k + 2) := by
  have hth_Ts : theta (T ^ s) = (s : PowerSeries ℚ) * (T - 1) * T ^ s * (4 - 3 * T)⁻¹ := by
    cases s with
    | zero => simp [theta_one]
    | succ m => rw [theta_pow, quartic_theta T hT]; push_cast; ring
  have hth_invk : theta ((4 - 3 * T)⁻¹ ^ k) =
      (3 * k : PowerSeries ℚ) * (T - 1) * T * (4 - 3 * T)⁻¹ ^ (k + 2) := by
    cases k with
    | zero => simp [theta_one]
    | succ m => rw [theta_pow, quartic_theta_inv43 T hT]; push_cast; ring
  have heq : evalL T (thetaStepL p s k) = evalL T q := by
    rw [← evalL_trimL T (thetaStepL p s k), hpq, evalL_trimL]
  rw [← heq]
  simp only [thetaStepL, evalL_mulL, evalL_addL, evalL_shiftL, evalL_scaleL, evalL,
    mul_zero, add_zero, mul_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_mul, pow_one]
  rw [theta_mul, theta_mul, theta_evalL, hth_Ts, hth_invk, quartic_theta T hT]
  set inv43 : PowerSeries ℚ := (4 - 3 * T)⁻¹
  have h1 : (4 - 3 * T) * inv43 = 1 := quartic_inv43 T hT
  have hp2 : inv43 ^ (k + 2) = inv43 ^ 2 * inv43 ^ k := by rw [pow_add, mul_comm]
  rw [hp2]
  calc (evalL T (derivL p) * ((T - 1) * T * inv43) * T ^ s +
          evalL T p * ((s : PowerSeries ℚ) * (T - 1) * T ^ s * inv43)) * inv43 ^ k +
        evalL T p * T ^ s * ((3 * k : PowerSeries ℚ) * (T - 1) * T * (inv43 ^ 2 * inv43 ^ k))
      = (evalL T (derivL p) * T + (s : PowerSeries ℚ) * evalL T p) * ((4 - 3 * T) * inv43) *
          ((T - 1) * T ^ s * inv43 * inv43 ^ k) +
        (3 * k : PowerSeries ℚ) * evalL T p * T * ((T - 1) * T ^ s * inv43 ^ 2 * inv43 ^ k) := by
          rw [h1, mul_one]; ring
    _ = _ := by ring

private lemma evalL_eq_trim (T : PowerSeries ℚ) (p q : List ℤ) (h : trimL p = trimL q) :
    evalL T p = evalL T q := by
  rw [← evalL_trimL T p, h, evalL_trimL]

private lemma clear_inv43 (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T)
    (p : List ℤ) (s k M : ℕ) (hk : k ≤ M) :
    (4 - 3 * T) ^ M * (evalL T p * T ^ s * (4 - 3 * T)⁻¹ ^ k) =
      evalL T (mulL (shiftL s p) (powL [4, -3] (M - k))) := by
  have hp : (4 - 3 * T) ^ k * (4 - 3 * T)⁻¹ ^ k = 1 := by
    rw [← mul_pow, quartic_inv43 T hT, one_pow]
  rw [evalL_mulL, evalL_shiftL, evalL_powL]
  have h43L : evalL T [4, -3] = 4 - 3 * T := by simp [evalL]; ring
  rw [h43L, show (4 - 3 * T) ^ M = (4 - 3 * T) ^ (M - k) * (4 - 3 * T) ^ k by
    rw [← pow_add, Nat.sub_add_cancel hk]]
  calc _ = (T ^ s * evalL T p * (4 - 3 * T) ^ (M - k)) * ((4 - 3 * T) ^ k * (4 - 3 * T)⁻¹ ^ k) := by ring
    _ = _ := by rw [hp, mul_one]

/-! ### Part 4: `W = T / (4 - 3T) = ∑ C(4m, m) X^m`, `T = ∑ A002293 m X^m`, and `tennisGF T = a` -/

private lemma W_eq_choose (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) :
    ∀ m : ℕ, coeff m (T * (4 - 3 * T)⁻¹) = ((4 * m).choose m : ℚ) := by
  set inv43 : PowerSeries ℚ := (4 - 3 * T)⁻¹
  have h43 : (4 - 3 * T) * inv43 = 1 := quartic_inv43 T hT
  have hX : X * T ^ 4 = T - 1 := by
    have hT' : T = 1 + X * T ^ 4 := hT; linear_combination -hT'
  set W : PowerSeries ℚ := T * inv43
  have hW0 : W = evalL T [1] * T ^ 1 * inv43 ^ 1 := by simp [W, evalL]
  have hW1 : theta W = evalL T [-4, 4] * T ^ 1 * inv43 ^ 3 := by
    rw [hW0]; exact theta_evalL_rat T hT [1] [-4, 4] 1 1 (by decide)
  have hW2 : theta (theta W) = evalL T [16, -24, -4, 12] * T ^ 1 * inv43 ^ 5 := by
    rw [hW1]; exact theta_evalL_rat T hT [-4, 4] [16, -24, -4, 12] 1 3 (by decide)
  have hW3 : theta (theta (theta W)) = evalL T [-64, 64, 264, -432, 132, 36] * T ^ 1 * inv43 ^ 7 := by
    rw [hW2]; exact theta_evalL_rat T hT [16, -24, -4, 12] [-64, 64, 264, -432, 132, 36] 1 5 (by decide)
  have hW_ode : 27 * theta (theta (theta W)) - 27 * theta (theta W) + 6 * theta W =
      X * (256 * theta (theta (theta W)) + 384 * theta (theta W) + 176 * theta W + 24 * W) := by
    have hmul : T ^ 3 * (4 - 3 * T) ^ 7 *
        (27 * theta (theta (theta W)) - 27 * theta (theta W) + 6 * theta W) =
        T ^ 3 * (4 - 3 * T) ^ 7 *
        (X * (256 * theta (theta (theta W)) + 384 * theta (theta W) + 176 * theta W + 24 * W)) := by
      rw [hW3, hW2, hW1, hW0]
      have hL3 := clear_inv43 T hT [-64, 64, 264, -432, 132, 36] 1 7 7 (by omega)
      have hL2 := clear_inv43 T hT [16, -24, -4, 12] 1 5 7 (by omega)
      have hL1 := clear_inv43 T hT [-4, 4] 1 3 7 (by omega)
      have hL0 := clear_inv43 T hT [1] 1 1 7 (by omega)
      have h43L : evalL T [4, -3] = 4 - 3 * T := by simp [evalL]; ring
      have htmL : T ^ 3 * (4 - 3 * T) ^ 7 * (27 * (evalL T [-64, 64, 264, -432, 132, 36] * T ^ 1 * inv43 ^ 7) -
            27 * (evalL T [16, -24, -4, 12] * T ^ 1 * inv43 ^ 5) +
            6 * (evalL T [-4, 4] * T ^ 1 * inv43 ^ 3)) =
          T ^ 3 * evalL T (addL (addL (scaleL 27 (mulL (shiftL 1 [-64, 64, 264, -432, 132, 36]) (powL [4, -3] 0)))
            (scaleL (-27) (mulL (shiftL 1 [16, -24, -4, 12]) (powL [4, -3] 2))))
            (scaleL 6 (mulL (shiftL 1 [-4, 4]) (powL [4, -3] 4)))) := by
        simp only [evalL_addL, evalL_scaleL, ← hL3, ← hL2, ← hL1]; push_cast; ring
      have htmR : T ^ 3 * (4 - 3 * T) ^ 7 * (X * (256 * (evalL T [-64, 64, 264, -432, 132, 36] * T ^ 1 * inv43 ^ 7) +
            384 * (evalL T [16, -24, -4, 12] * T ^ 1 * inv43 ^ 5) +
            176 * (evalL T [-4, 4] * T ^ 1 * inv43 ^ 3) +
            24 * (evalL T [1] * T ^ 1 * inv43 ^ 1))) =
          (T - 1) * evalL T (addL (addL (addL (scaleL 256 (mulL [-64, 64, 264, -432, 132, 36] (powL [4, -3] 0)))
            (scaleL 384 (mulL [16, -24, -4, 12] (powL [4, -3] 2))))
            (scaleL 176 (mulL [-4, 4] (powL [4, -3] 4))))
            (scaleL 24 (mulL [1] (powL [4, -3] 6)))) := by
        have hstep : T ^ 3 * (4 - 3 * T) ^ 7 * (X * (256 * (evalL T [-64, 64, 264, -432, 132, 36] * T ^ 1 * inv43 ^ 7) +
            384 * (evalL T [16, -24, -4, 12] * T ^ 1 * inv43 ^ 5) +
            176 * (evalL T [-4, 4] * T ^ 1 * inv43 ^ 3) +
            24 * (evalL T [1] * T ^ 1 * inv43 ^ 1))) =
          X * (256 * (T ^ 3 * ((4 - 3 * T) ^ 7 * (evalL T [-64, 64, 264, -432, 132, 36] * T ^ 1 * inv43 ^ 7))) +
               384 * (T ^ 3 * ((4 - 3 * T) ^ 7 * (evalL T [16, -24, -4, 12] * T ^ 1 * inv43 ^ 5))) +
               176 * (T ^ 3 * ((4 - 3 * T) ^ 7 * (evalL T [-4, 4] * T ^ 1 * inv43 ^ 3))) +
               24 * (T ^ 3 * ((4 - 3 * T) ^ 7 * (evalL T [1] * T ^ 1 * inv43 ^ 1)))) := by ring
        rw [hstep, hL3, hL2, hL1, hL0]
        simp only [evalL_addL, evalL_scaleL, evalL_mulL, evalL_shiftL, evalL_powL, h43L, pow_one]
        push_cast
        linear_combination (256 * evalL T [-64, 64, 264, -432, 132, 36] * (4 - 3 * T) ^ 0 +
          384 * evalL T [16, -24, -4, 12] * (4 - 3 * T) ^ 2 +
          176 * evalL T [-4, 4] * (4 - 3 * T) ^ 4 +
          24 * evalL T [1] * (4 - 3 * T) ^ 6) * hX
      rw [htmL, htmR]
      rw [show T ^ 3 * evalL T _ = evalL T (shiftL 3 _) from (evalL_shiftL T _ 3).symm,
          show (T - 1) * evalL T _ = evalL T (mulL [-1, 1] _) by
            rw [evalL_mulL]; simp [evalL]; ring]
      exact evalL_eq_trim T _ _ (by decide)
    have hunit : T ^ 3 * (4 - 3 * T) ^ 7 * (T⁻¹ ^ 3 * inv43 ^ 7) = 1 := by
      calc _ = (T * T⁻¹) ^ 3 * ((4 - 3 * T) * inv43) ^ 7 := by ring
        _ = 1 := by rw [quartic_invT T hT, h43]; norm_num
    calc _ = (T⁻¹ ^ 3 * inv43 ^ 7) * (T ^ 3 * (4 - 3 * T) ^ 7 *
            (27 * theta (theta (theta W)) - 27 * theta (theta W) + 6 * theta W)) := by
          rw [← mul_assoc, mul_comm (T⁻¹ ^ 3 * inv43 ^ 7), hunit, one_mul]
      _ = (T⁻¹ ^ 3 * inv43 ^ 7) * (T ^ 3 * (4 - 3 * T) ^ 7 *
            (X * (256 * theta (theta (theta W)) + 384 * theta (theta W) + 176 * theta W + 24 * W))) := by
          rw [hmul]
      _ = _ := by rw [← mul_assoc, mul_comm (T⁻¹ ^ 3 * inv43 ^ 7), hunit, one_mul]
  have hrec : ∀ m : ℕ,
      (3 * m + 3 : ℚ) * (3 * m + 2) * (3 * m + 1) * coeff (m + 1) W =
      4 * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * coeff m W := fun m => by
    have hL : (3 * (m : ℚ) + 3) * (3 * (m : ℚ) + 2) * (3 * (m : ℚ) + 1) * coeff (m + 1) W =
        coeff (m + 1) (27 * theta (theta (theta W)) - 27 * theta (theta W) + 6 * theta W) := by
      simp only [map_add, map_sub]
      rw [coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
        coeff_theta, coeff_theta, coeff_theta]
      push_cast; ring
    have hR : 4 * (4 * (m : ℚ) + 3) * (4 * (m : ℚ) + 2) * (4 * (m : ℚ) + 1) * coeff m W =
        coeff m (256 * theta (theta (theta W)) + 384 * theta (theta W) + 176 * theta W + 24 * W) := by
      simp only [map_add]
      rw [coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul,
        coeff_theta, coeff_theta, coeff_theta]
      ring
    rw [hL, hR]
    have hc' := congrArg (coeff (m + 1)) hW_ode
    rwa [coeff_X_mul_succ] at hc'
  intro m
  induction m with
  | zero =>
    have h0 : constantCoeff W = 1 := by
      have h1 := congrArg constantCoeff h43
      rw [map_mul, map_sub, map_mul, map_ofNat, map_ofNat, map_one, quartic_const T hT] at h1
      have hW0' : constantCoeff W = constantCoeff T * constantCoeff inv43 := map_mul constantCoeff T inv43
      rw [hW0', quartic_const T hT, one_mul]
      linarith
    simpa [coeff_zero_eq_constantCoeff] using h0
  | succ m ih =>
    have hch : ((3 * m + 3 : ℚ) * (3 * m + 2) * (3 * m + 1)) * ((4 * (m + 1)).choose (m + 1) : ℚ) =
        4 * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * ((4 * m).choose m : ℚ) := by
      have hnat : (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (4 * (m + 1)).choose (m + 1) =
          4 * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).choose m := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 4 * (m + 1) by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 4 * m by omega)
        rw [show 4 * (m + 1) - (m + 1) = 3 * m + 3 by omega] at h1
        rw [show 4 * m - m = 3 * m by omega] at h2
        have hf4 : (4 * (m + 1)).factorial =
            (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).factorial := by
          rw [show 4 * (m + 1) = 4 * m + 4 by omega, Nat.factorial_succ, Nat.factorial_succ,
            Nat.factorial_succ, Nat.factorial_succ]; ring
        have hf3 : (3 * m + 3).factorial =
            (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
        have hf1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
        rw [hf4, hf3, hf1] at h1
        have hpos : 0 < (m + 1) * m.factorial * (3 * m).factorial := by positivity
        have hmul : ((m + 1) * m.factorial * (3 * m).factorial) *
              ((3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (4 * (m + 1)).choose (m + 1)) =
            ((m + 1) * m.factorial * (3 * m).factorial) *
              (4 * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).choose m) := by
          have h2' := congrArg (fun x => (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * x) h2
          linarith
        exact Nat.eq_of_mul_eq_mul_left hpos hmul
      exact_mod_cast hnat
    have hr := hrec m
    rw [ih, ← hch] at hr
    have hne : (3 * (m : ℚ) + 3) * (3 * (m : ℚ) + 2) * (3 * (m : ℚ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne hr

private lemma T_eq_A002293 (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) (m : ℕ) :
    coeff m T = A002293 m := by
  have hrel : 3 * theta T + T = T * (4 - 3 * T)⁻¹ := by
    have h43 := quartic_inv43 T hT
    rw [quartic_theta T hT]
    calc 3 * ((T - 1) * T * (4 - 3 * T)⁻¹) + T
        = 3 * (T - 1) * T * (4 - 3 * T)⁻¹ + T * ((4 - 3 * T) * (4 - 3 * T)⁻¹) := by
          rw [h43, mul_one]; ring
      _ = T * (4 - 3 * T)⁻¹ := by ring
  have hc := congrArg (coeff m) hrel
  rw [map_add, coeff_ofNat_mul, coeff_theta, W_eq_choose T hT m] at hc
  have hpos : (3 * (m : ℚ) + 1) ≠ 0 := by positivity
  unfold A002293
  field_simp [hpos]
  linarith

private lemma tennisGF_eq_a (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) (n : ℕ) :
    coeff n (tennisGF T) = a n := by
  set inv43 : PowerSeries ℚ := (4 - 3 * T)⁻¹
  have h43 : (4 - 3 * T) * inv43 = 1 := quartic_inv43 T hT
  have hTT : T * T⁻¹ = 1 := quartic_invT T hT
  have hX : X * T ^ 4 = T - 1 := by
    have hT' : T = 1 + X * T ^ 4 := hT; linear_combination -hT'
  set W : PowerSeries ℚ := T * inv43
  have hA_expr : tennisGF T = (3 * T - 2) * T ^ 5 * inv43 ^ 2 := by
    unfold tennisGF
    rw [quartic_deriv T hT]
    have h1 : 6 * X * (T ^ 5 * inv43) ^ 2 * T⁻¹ = 6 * (T - 1) * T ^ 5 * inv43 ^ 2 := by
      calc 6 * X * (T ^ 5 * inv43) ^ 2 * T⁻¹
          = 6 * (X * T ^ 4) * T ^ 5 * inv43 ^ 2 * (T * T⁻¹) := by ring
        _ = 6 * (T - 1) * T ^ 5 * inv43 ^ 2 := by rw [hX, hTT, mul_one]
    have h2 : T ^ 5 * inv43 = (4 - 3 * T) * T ^ 5 * inv43 ^ 2 := by
      calc T ^ 5 * inv43 = T ^ 5 * inv43 * ((4 - 3 * T) * inv43) := by rw [h43, mul_one]
        _ = (4 - 3 * T) * T ^ 5 * inv43 ^ 2 := by ring
    rw [h1, h2]; ring
  have hlink : W ^ 2 - (5 * theta T + T) = 2 * X * tennisGF T := by
    rw [hA_expr, quartic_theta T hT]
    have h1 : 2 * X * ((3 * T - 2) * T ^ 5 * inv43 ^ 2) =
        2 * (T - 1) * (3 * T - 2) * T * inv43 ^ 2 := by
      calc _ = 2 * (X * T ^ 4) * (3 * T - 2) * T * inv43 ^ 2 := by ring
        _ = _ := by rw [hX]
    have h2 : 5 * ((T - 1) * T * inv43) + T = (2 * T - 1) * T * inv43 := by
      calc _ = 5 * (T - 1) * T * inv43 + T * ((4 - 3 * T) * inv43) := by rw [h43, mul_one]; ring
        _ = _ := by ring
    rw [h1, h2]
    calc W ^ 2 - (2 * T - 1) * T * inv43
        = T ^ 2 * inv43 ^ 2 - (2 * T - 1) * T * inv43 * ((4 - 3 * T) * inv43) := by
          rw [h43, mul_one]; ring
      _ = 2 * (T - 1) * (3 * T - 2) * T * inv43 ^ 2 := by ring
  have hc := congrArg (coeff (n + 1)) hlink
  rw [map_sub, map_add, show (2 * X * tennisGF T : PowerSeries ℚ) = X * (C 2 * tennisGF T) by
        rw [map_ofNat C 2]; ring,
    coeff_X_mul_succ, coeff_C_mul, coeff_ofNat_mul, coeff_theta,
    T_eq_A002293 T hT (n + 1)] at hc
  have hW2 : coeff (n + 1) (W ^ 2) = (A078995 (n + 1) : ℚ) := by
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i W * coeff j W)]
    unfold A078995
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [W_eq_choose T hT k, W_eq_choose T hT (n + 1 - k)]
  rw [hW2] at hc
  unfold a
  push_cast at hc
  linarith

/-! ### Part 5: Mathar's 4-term D-finite recurrence via `List ℤ` certificate -/

private lemma tennisGF_mathar (T : PowerSeries ℚ) (hT : IsQuarticTreeGF T) :
    ∀ n : ℕ, 3 ≤ n → matharLHS (fun k => coeff k (tennisGF T)) n = 0 := by
  set inv43 : PowerSeries ℚ := (4 - 3 * T)⁻¹
  have h43 : (4 - 3 * T) * inv43 = 1 := quartic_inv43 T hT
  have hTT : T * T⁻¹ = 1 := quartic_invT T hT
  have hX : X * T ^ 4 = T - 1 := by
    have hT' : T = 1 + X * T ^ 4 := hT; linear_combination -hT'
  have h43L : evalL T [4, -3] = 4 - 3 * T := by simp [evalL]; ring
  set A : PowerSeries ℚ := tennisGF T
  have hA0 : A = evalL T [-2, 3] * T ^ 5 * inv43 ^ 2 := by
    unfold A tennisGF
    rw [quartic_deriv T hT]
    have h1 : 6 * X * (T ^ 5 * inv43) ^ 2 * T⁻¹ = 6 * (T - 1) * T ^ 5 * inv43 ^ 2 := by
      calc 6 * X * (T ^ 5 * inv43) ^ 2 * T⁻¹
          = 6 * (X * T ^ 4) * T ^ 5 * inv43 ^ 2 * (T * T⁻¹) := by ring
        _ = 6 * (T - 1) * T ^ 5 * inv43 ^ 2 := by rw [hX, hTT, mul_one]
    have h2 : T ^ 5 * inv43 = (4 - 3 * T) * T ^ 5 * inv43 ^ 2 := by
      calc T ^ 5 * inv43 = T ^ 5 * inv43 * ((4 - 3 * T) * inv43) := by rw [h43, mul_one]
        _ = (4 - 3 * T) * T ^ 5 * inv43 ^ 2 := by ring
    rw [h1, h2]; simp [evalL]; ring
  have hA1 : theta A = evalL T [40, -130, 126, -36] * T ^ 5 * inv43 ^ 4 := by
    rw [hA0]; exact theta_evalL_rat T hT [-2, 3] [40, -130, 126, -36] 5 2 (by decide)
  have hA2 : theta (theta A) = evalL T [-800, 4040, -7548, 6594, -2718, 432] * T ^ 5 * inv43 ^ 6 := by
    rw [hA1]; exact theta_evalL_rat T hT [40, -130, 126, -36] [-800, 4040, -7548, 6594, -2718, 432] 5 4 (by decide)
  have hA3 : theta (theta (theta A)) = evalL T [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] * T ^ 5 * inv43 ^ 8 := by
    rw [hA2]; exact theta_evalL_rat T hT [-800, 4040, -7548, 6594, -2718, 432] [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] 5 6 (by decide)
  have hA4 : theta (theta (theta (theta A))) = evalL T [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] * T ^ 5 * inv43 ^ 10 := by
    rw [hA3]; exact theta_evalL_rat T hT [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] 5 8 (by decide)
  have hB0 : (4 - 3 * T) ^ 10 * ((2377975354344 : PowerSeries ℚ) * (A) + (5117093595162 : PowerSeries ℚ) * (theta (A)) + (-461143675071 : PowerSeries ℚ) * (theta (theta (A))) + (-6138004010652 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-2937742094763 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) = evalL T [-10110702761445888, -17383657360521600, 275580109590318720, -673934179311264528, 683570928749872464, -299951172074781072, 42231051143176248] * T ^ 5 * (4 - 3 * T) ^ 0 := by
    rw [hA4, hA3, hA2, hA1, hA0]
    have ht0_0 := clear_inv43 T hT [-2, 3] 5 2 10 (by omega)
    have ht0_1 := clear_inv43 T hT [40, -130, 126, -36] 5 4 10 (by omega)
    have ht0_2 := clear_inv43 T hT [-800, 4040, -7548, 6594, -2718, 432] 5 6 10 (by omega)
    have ht0_3 := clear_inv43 T hT [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] 5 8 10 (by omega)
    have ht0_4 := clear_inv43 T hT [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] 5 10 10 (by omega)
    have hstep : (4 - 3 * T) ^ 10 * ((2377975354344 : PowerSeries ℚ) * (evalL T [-2, 3] * T ^ 5 * inv43 ^ 2) + (5117093595162 : PowerSeries ℚ) * (evalL T [40, -130, 126, -36] * T ^ 5 * inv43 ^ 4) + (-461143675071 : PowerSeries ℚ) * (evalL T [-800, 4040, -7548, 6594, -2718, 432] * T ^ 5 * inv43 ^ 6) + (-6138004010652 : PowerSeries ℚ) * (evalL T [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] * T ^ 5 * inv43 ^ 8) + (-2937742094763 : PowerSeries ℚ) * (evalL T [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] * T ^ 5 * inv43 ^ 10)) =
        evalL T (addL (addL (addL (addL (scaleL (2377975354344) (mulL (shiftL 5 [-2, 3]) (powL [4, -3] 8))) (scaleL (5117093595162) (mulL (shiftL 5 [40, -130, 126, -36]) (powL [4, -3] 6)))) (scaleL (-461143675071) (mulL (shiftL 5 [-800, 4040, -7548, 6594, -2718, 432]) (powL [4, -3] 4)))) (scaleL (-6138004010652) (mulL (shiftL 5 [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184]) (powL [4, -3] 2)))) (scaleL (-2937742094763) (mulL (shiftL 5 [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208]) (powL [4, -3] 0)))) := by
      simp only [evalL_addL, evalL_scaleL, ← ht0_0, ← ht0_1, ← ht0_2, ← ht0_3, ← ht0_4]; ring
    rw [hstep, evalL_eq_trim T _ (mulL (shiftL 5 [-10110702761445888, -17383657360521600, 275580109590318720, -673934179311264528, 683570928749872464, -299951172074781072, 42231051143176248]) (powL [4, -3] 0)) (by decide), evalL_mulL, evalL_shiftL, evalL_powL, h43L]; ring
  have hB1 : (4 - 3 * T) ^ 10 * ((27203525437752 : PowerSeries ℚ) * (A) + (337714499500920 : PowerSeries ℚ) * (theta (A)) + (551027733543792 : PowerSeries ℚ) * (theta (theta (A))) + (288118428145344 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (39322791505152 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) = evalL T [90067605844525056, -2673818473785753600, 13593371525888090112, -30308897289603631104, 36136191171010945536, -24394861991323382400, 9359729816109283584, -2157661297101726864, 398137187630263680, -42231051143176248] * T ^ 5 * (4 - 3 * T) ^ 0 := by
    rw [hA4, hA3, hA2, hA1, hA0]
    have ht1_0 := clear_inv43 T hT [-2, 3] 5 2 10 (by omega)
    have ht1_1 := clear_inv43 T hT [40, -130, 126, -36] 5 4 10 (by omega)
    have ht1_2 := clear_inv43 T hT [-800, 4040, -7548, 6594, -2718, 432] 5 6 10 (by omega)
    have ht1_3 := clear_inv43 T hT [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] 5 8 10 (by omega)
    have ht1_4 := clear_inv43 T hT [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] 5 10 10 (by omega)
    have hstep : (4 - 3 * T) ^ 10 * ((27203525437752 : PowerSeries ℚ) * (evalL T [-2, 3] * T ^ 5 * inv43 ^ 2) + (337714499500920 : PowerSeries ℚ) * (evalL T [40, -130, 126, -36] * T ^ 5 * inv43 ^ 4) + (551027733543792 : PowerSeries ℚ) * (evalL T [-800, 4040, -7548, 6594, -2718, 432] * T ^ 5 * inv43 ^ 6) + (288118428145344 : PowerSeries ℚ) * (evalL T [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] * T ^ 5 * inv43 ^ 8) + (39322791505152 : PowerSeries ℚ) * (evalL T [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] * T ^ 5 * inv43 ^ 10)) =
        evalL T (addL (addL (addL (addL (scaleL (27203525437752) (mulL (shiftL 5 [-2, 3]) (powL [4, -3] 8))) (scaleL (337714499500920) (mulL (shiftL 5 [40, -130, 126, -36]) (powL [4, -3] 6)))) (scaleL (551027733543792) (mulL (shiftL 5 [-800, 4040, -7548, 6594, -2718, 432]) (powL [4, -3] 4)))) (scaleL (288118428145344) (mulL (shiftL 5 [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184]) (powL [4, -3] 2)))) (scaleL (39322791505152) (mulL (shiftL 5 [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208]) (powL [4, -3] 0)))) := by
      simp only [evalL_addL, evalL_scaleL, ← ht1_0, ← ht1_1, ← ht1_2, ← ht1_3, ← ht1_4]; ring
    rw [hstep, evalL_eq_trim T _ (mulL (shiftL 5 [90067605844525056, -2673818473785753600, 13593371525888090112, -30308897289603631104, 36136191171010945536, -24394861991323382400, 9359729816109283584, -2157661297101726864, 398137187630263680, -42231051143176248]) (powL [4, -3] 0)) (by decide), evalL_mulL, evalL_shiftL, evalL_powL, h43L]; ring
  have hB2 : (4 - 3 * T) ^ 10 * ((-4094328123763200 : PowerSeries ℚ) * (A) + (-8377165883692032 : PowerSeries ℚ) * (theta (A)) + (-5493835696005120 : PowerSeries ℚ) * (theta (theta (A))) + (-1081713922375680 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (46619105624064 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) = evalL T [-2562409932238356480, 15537320365633044480, -41877789974137405440, 64339124751561129984, -64991983401973186560, 53840357587939590144, -40849135555272007680, 21934143176066426880, -5763629747695961088, 389908401992962560] * T ^ 5 * (4 - 3 * T) ^ 0 := by
    rw [hA4, hA3, hA2, hA1, hA0]
    have ht2_0 := clear_inv43 T hT [-2, 3] 5 2 10 (by omega)
    have ht2_1 := clear_inv43 T hT [40, -130, 126, -36] 5 4 10 (by omega)
    have ht2_2 := clear_inv43 T hT [-800, 4040, -7548, 6594, -2718, 432] 5 6 10 (by omega)
    have ht2_3 := clear_inv43 T hT [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] 5 8 10 (by omega)
    have ht2_4 := clear_inv43 T hT [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] 5 10 10 (by omega)
    have hstep : (4 - 3 * T) ^ 10 * ((-4094328123763200 : PowerSeries ℚ) * (evalL T [-2, 3] * T ^ 5 * inv43 ^ 2) + (-8377165883692032 : PowerSeries ℚ) * (evalL T [40, -130, 126, -36] * T ^ 5 * inv43 ^ 4) + (-5493835696005120 : PowerSeries ℚ) * (evalL T [-800, 4040, -7548, 6594, -2718, 432] * T ^ 5 * inv43 ^ 6) + (-1081713922375680 : PowerSeries ℚ) * (evalL T [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] * T ^ 5 * inv43 ^ 8) + (46619105624064 : PowerSeries ℚ) * (evalL T [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] * T ^ 5 * inv43 ^ 10)) =
        evalL T (addL (addL (addL (addL (scaleL (-4094328123763200) (mulL (shiftL 5 [-2, 3]) (powL [4, -3] 8))) (scaleL (-8377165883692032) (mulL (shiftL 5 [40, -130, 126, -36]) (powL [4, -3] 6)))) (scaleL (-5493835696005120) (mulL (shiftL 5 [-800, 4040, -7548, 6594, -2718, 432]) (powL [4, -3] 4)))) (scaleL (-1081713922375680) (mulL (shiftL 5 [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184]) (powL [4, -3] 2)))) (scaleL (46619105624064) (mulL (shiftL 5 [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208]) (powL [4, -3] 0)))) := by
      simp only [evalL_addL, evalL_scaleL, ← ht2_0, ← ht2_1, ← ht2_2, ← ht2_3, ← ht2_4]; ring
    rw [hstep, evalL_eq_trim T _ (mulL (shiftL 5 [-2562409932238356480, 15537320365633044480, -41877789974137405440, 64339124751561129984, -64991983401973186560, 53840357587939590144, -40849135555272007680, 21934143176066426880, -5763629747695961088, 389908401992962560]) (powL [4, -3] 0)) (by decide), evalL_mulL, evalL_shiftL, evalL_powL, h43L]; ring
  have hB3 : (4 - 3 * T) ^ 10 * ((-12418420736655360 : PowerSeries ℚ) * (A) + (-30143310412382208 : PowerSeries ℚ) * (theta (A)) + (-26881878498738176 : PowerSeries ℚ) * (theta (theta (A))) + (-10413305550077952 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-1473031998275584 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) = evalL T [-1449096585903341568, 5407621290230022144, -6316187866443546624, -2094592701530898432, 9564753810893045760, -5332296238816296960, 207379870834360320] * T ^ 8 * (4 - 3 * T) ^ 0 := by
    rw [hA4, hA3, hA2, hA1, hA0]
    have ht3_0 := clear_inv43 T hT [-2, 3] 5 2 10 (by omega)
    have ht3_1 := clear_inv43 T hT [40, -130, 126, -36] 5 4 10 (by omega)
    have ht3_2 := clear_inv43 T hT [-800, 4040, -7548, 6594, -2718, 432] 5 6 10 (by omega)
    have ht3_3 := clear_inv43 T hT [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] 5 8 10 (by omega)
    have ht3_4 := clear_inv43 T hT [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] 5 10 10 (by omega)
    have hstep : (4 - 3 * T) ^ 10 * ((-12418420736655360 : PowerSeries ℚ) * (evalL T [-2, 3] * T ^ 5 * inv43 ^ 2) + (-30143310412382208 : PowerSeries ℚ) * (evalL T [40, -130, 126, -36] * T ^ 5 * inv43 ^ 4) + (-26881878498738176 : PowerSeries ℚ) * (evalL T [-800, 4040, -7548, 6594, -2718, 432] * T ^ 5 * inv43 ^ 6) + (-10413305550077952 : PowerSeries ℚ) * (evalL T [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184] * T ^ 5 * inv43 ^ 8) + (-1473031998275584 : PowerSeries ℚ) * (evalL T [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208] * T ^ 5 * inv43 ^ 10)) =
        evalL T (addL (addL (addL (addL (scaleL (-12418420736655360) (mulL (shiftL 5 [-2, 3]) (powL [4, -3] 8))) (scaleL (-30143310412382208) (mulL (shiftL 5 [40, -130, 126, -36]) (powL [4, -3] 6)))) (scaleL (-26881878498738176) (mulL (shiftL 5 [-800, 4040, -7548, 6594, -2718, 432]) (powL [4, -3] 4)))) (scaleL (-10413305550077952) (mulL (shiftL 5 [16000, -110560, 305904, -444996, 371064, -179154, 46926, -5184]) (powL [4, -3] 2)))) (scaleL (-1473031998275584) (mulL (shiftL 5 [-320000, 2829440, -10411392, 21224112, -26680464, 21637656, -11419020, 3810834, -733374, 62208]) (powL [4, -3] 0)))) := by
      simp only [evalL_addL, evalL_scaleL, ← ht3_0, ← ht3_1, ← ht3_2, ← ht3_3, ← ht3_4]; ring
    rw [hstep, evalL_eq_trim T _ (mulL (shiftL 8 [-1449096585903341568, 5407621290230022144, -6316187866443546624, -2094592701530898432, 9564753810893045760, -5332296238816296960, 207379870834360320]) (powL [4, -3] 0)) (by decide), evalL_mulL, evalL_shiftL, evalL_powL, h43L]; ring
  have hODE : X ^ 0 * ((2377975354344 : PowerSeries ℚ) * (A) + (5117093595162 : PowerSeries ℚ) * (theta (A)) + (-461143675071 : PowerSeries ℚ) * (theta (theta (A))) + (-6138004010652 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-2937742094763 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 1 * ((27203525437752 : PowerSeries ℚ) * (A) + (337714499500920 : PowerSeries ℚ) * (theta (A)) + (551027733543792 : PowerSeries ℚ) * (theta (theta (A))) + (288118428145344 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (39322791505152 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 2 * ((-4094328123763200 : PowerSeries ℚ) * (A) + (-8377165883692032 : PowerSeries ℚ) * (theta (A)) + (-5493835696005120 : PowerSeries ℚ) * (theta (theta (A))) + (-1081713922375680 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (46619105624064 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 3 * ((-12418420736655360 : PowerSeries ℚ) * (A) + (-30143310412382208 : PowerSeries ℚ) * (theta (A)) + (-26881878498738176 : PowerSeries ℚ) * (theta (theta (A))) + (-10413305550077952 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-1473031998275584 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) = (2377975354344 : PowerSeries ℚ) - 1381966195968 * X := by
    have hmul : T ^ 7 * (4 - 3 * T) ^ 10 * (X ^ 0 * ((2377975354344 : PowerSeries ℚ) * (A) + (5117093595162 : PowerSeries ℚ) * (theta (A)) + (-461143675071 : PowerSeries ℚ) * (theta (theta (A))) + (-6138004010652 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-2937742094763 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 1 * ((27203525437752 : PowerSeries ℚ) * (A) + (337714499500920 : PowerSeries ℚ) * (theta (A)) + (551027733543792 : PowerSeries ℚ) * (theta (theta (A))) + (288118428145344 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (39322791505152 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 2 * ((-4094328123763200 : PowerSeries ℚ) * (A) + (-8377165883692032 : PowerSeries ℚ) * (theta (A)) + (-5493835696005120 : PowerSeries ℚ) * (theta (theta (A))) + (-1081713922375680 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (46619105624064 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 3 * ((-12418420736655360 : PowerSeries ℚ) * (A) + (-30143310412382208 : PowerSeries ℚ) * (theta (A)) + (-26881878498738176 : PowerSeries ℚ) * (theta (theta (A))) + (-10413305550077952 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-1473031998275584 : PowerSeries ℚ) * (theta (theta (theta (theta (A))))))) = T ^ 7 * (4 - 3 * T) ^ 10 * ((2377975354344 : PowerSeries ℚ) - 1381966195968 * X) := by
      have hxj0 : X ^ 0 * T ^ 12 = (T - 1) ^ 0 * T ^ 12 := by
        calc X ^ 0 * T ^ 12 = (X * T ^ 4) ^ 0 * T ^ 12 := by ring
          _ = _ := by rw [hX]
      have hxj1 : X ^ 1 * T ^ 12 = (T - 1) ^ 1 * T ^ 8 := by
        calc X ^ 1 * T ^ 12 = (X * T ^ 4) ^ 1 * T ^ 8 := by ring
          _ = _ := by rw [hX]
      have hxj2 : X ^ 2 * T ^ 12 = (T - 1) ^ 2 * T ^ 4 := by
        calc X ^ 2 * T ^ 12 = (X * T ^ 4) ^ 2 * T ^ 4 := by ring
          _ = _ := by rw [hX]
      have hxj3 : X ^ 3 * T ^ 15 = (T - 1) ^ 3 * T ^ 3 := by
        calc X ^ 3 * T ^ 15 = (X * T ^ 4) ^ 3 * T ^ 3 := by ring
          _ = _ := by rw [hX]
      have hxr : X * T ^ 7 = (T - 1) * T ^ 3 := by
        calc X * T ^ 7 = (X * T ^ 4) * T ^ 3 := by ring
          _ = _ := by rw [hX]
      have hLHS : T ^ 7 * (4 - 3 * T) ^ 10 * (X ^ 0 * ((2377975354344 : PowerSeries ℚ) * (A) + (5117093595162 : PowerSeries ℚ) * (theta (A)) + (-461143675071 : PowerSeries ℚ) * (theta (theta (A))) + (-6138004010652 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-2937742094763 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 1 * ((27203525437752 : PowerSeries ℚ) * (A) + (337714499500920 : PowerSeries ℚ) * (theta (A)) + (551027733543792 : PowerSeries ℚ) * (theta (theta (A))) + (288118428145344 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (39322791505152 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 2 * ((-4094328123763200 : PowerSeries ℚ) * (A) + (-8377165883692032 : PowerSeries ℚ) * (theta (A)) + (-5493835696005120 : PowerSeries ℚ) * (theta (theta (A))) + (-1081713922375680 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (46619105624064 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 3 * ((-12418420736655360 : PowerSeries ℚ) * (A) + (-30143310412382208 : PowerSeries ℚ) * (theta (A)) + (-26881878498738176 : PowerSeries ℚ) * (theta (theta (A))) + (-10413305550077952 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-1473031998275584 : PowerSeries ℚ) * (theta (theta (theta (theta (A))))))) = evalL T (addL (addL (addL (mulL (powL [-1, 1] 0) (mulL (shiftL 12 [-10110702761445888, -17383657360521600, 275580109590318720, -673934179311264528, 683570928749872464, -299951172074781072, 42231051143176248]) (powL [4, -3] 0))) (mulL (powL [-1, 1] 1) (mulL (shiftL 8 [90067605844525056, -2673818473785753600, 13593371525888090112, -30308897289603631104, 36136191171010945536, -24394861991323382400, 9359729816109283584, -2157661297101726864, 398137187630263680, -42231051143176248]) (powL [4, -3] 0)))) (mulL (powL [-1, 1] 2) (mulL (shiftL 4 [-2562409932238356480, 15537320365633044480, -41877789974137405440, 64339124751561129984, -64991983401973186560, 53840357587939590144, -40849135555272007680, 21934143176066426880, -5763629747695961088, 389908401992962560]) (powL [4, -3] 0)))) (mulL (powL [-1, 1] 3) (mulL (shiftL 3 [-1449096585903341568, 5407621290230022144, -6316187866443546624, -2094592701530898432, 9564753810893045760, -5332296238816296960, 207379870834360320]) (powL [4, -3] 0)))) := by
        have h1 : T ^ 7 * (4 - 3 * T) ^ 10 * (X ^ 0 * ((2377975354344 : PowerSeries ℚ) * (A) + (5117093595162 : PowerSeries ℚ) * (theta (A)) + (-461143675071 : PowerSeries ℚ) * (theta (theta (A))) + (-6138004010652 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-2937742094763 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 1 * ((27203525437752 : PowerSeries ℚ) * (A) + (337714499500920 : PowerSeries ℚ) * (theta (A)) + (551027733543792 : PowerSeries ℚ) * (theta (theta (A))) + (288118428145344 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (39322791505152 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 2 * ((-4094328123763200 : PowerSeries ℚ) * (A) + (-8377165883692032 : PowerSeries ℚ) * (theta (A)) + (-5493835696005120 : PowerSeries ℚ) * (theta (theta (A))) + (-1081713922375680 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (46619105624064 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 3 * ((-12418420736655360 : PowerSeries ℚ) * (A) + (-30143310412382208 : PowerSeries ℚ) * (theta (A)) + (-26881878498738176 : PowerSeries ℚ) * (theta (theta (A))) + (-10413305550077952 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-1473031998275584 : PowerSeries ℚ) * (theta (theta (theta (theta (A))))))) = X ^ 0 * T ^ 7 * ((4 - 3 * T) ^ 10 * ((2377975354344 : PowerSeries ℚ) * (A) + (5117093595162 : PowerSeries ℚ) * (theta (A)) + (-461143675071 : PowerSeries ℚ) * (theta (theta (A))) + (-6138004010652 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-2937742094763 : PowerSeries ℚ) * (theta (theta (theta (theta (A))))))) + X ^ 1 * T ^ 7 * ((4 - 3 * T) ^ 10 * ((27203525437752 : PowerSeries ℚ) * (A) + (337714499500920 : PowerSeries ℚ) * (theta (A)) + (551027733543792 : PowerSeries ℚ) * (theta (theta (A))) + (288118428145344 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (39322791505152 : PowerSeries ℚ) * (theta (theta (theta (theta (A))))))) + X ^ 2 * T ^ 7 * ((4 - 3 * T) ^ 10 * ((-4094328123763200 : PowerSeries ℚ) * (A) + (-8377165883692032 : PowerSeries ℚ) * (theta (A)) + (-5493835696005120 : PowerSeries ℚ) * (theta (theta (A))) + (-1081713922375680 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (46619105624064 : PowerSeries ℚ) * (theta (theta (theta (theta (A))))))) + X ^ 3 * T ^ 7 * ((4 - 3 * T) ^ 10 * ((-12418420736655360 : PowerSeries ℚ) * (A) + (-30143310412382208 : PowerSeries ℚ) * (theta (A)) + (-26881878498738176 : PowerSeries ℚ) * (theta (theta (A))) + (-10413305550077952 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-1473031998275584 : PowerSeries ℚ) * (theta (theta (theta (theta (A))))))) := by ring
        rw [h1, hB0, hB1, hB2, hB3]
        have h2 : X ^ 0 * T ^ 7 * (evalL T [-10110702761445888, -17383657360521600, 275580109590318720, -673934179311264528, 683570928749872464, -299951172074781072, 42231051143176248] * T ^ 5 * (4 - 3 * T) ^ 0) + X ^ 1 * T ^ 7 * (evalL T [90067605844525056, -2673818473785753600, 13593371525888090112, -30308897289603631104, 36136191171010945536, -24394861991323382400, 9359729816109283584, -2157661297101726864, 398137187630263680, -42231051143176248] * T ^ 5 * (4 - 3 * T) ^ 0) + X ^ 2 * T ^ 7 * (evalL T [-2562409932238356480, 15537320365633044480, -41877789974137405440, 64339124751561129984, -64991983401973186560, 53840357587939590144, -40849135555272007680, 21934143176066426880, -5763629747695961088, 389908401992962560] * T ^ 5 * (4 - 3 * T) ^ 0) + X ^ 3 * T ^ 7 * (evalL T [-1449096585903341568, 5407621290230022144, -6316187866443546624, -2094592701530898432, 9564753810893045760, -5332296238816296960, 207379870834360320] * T ^ 8 * (4 - 3 * T) ^ 0) = (X ^ 0 * T ^ 12) * evalL T [-10110702761445888, -17383657360521600, 275580109590318720, -673934179311264528, 683570928749872464, -299951172074781072, 42231051143176248] * (4 - 3 * T) ^ 0 + (X ^ 1 * T ^ 12) * evalL T [90067605844525056, -2673818473785753600, 13593371525888090112, -30308897289603631104, 36136191171010945536, -24394861991323382400, 9359729816109283584, -2157661297101726864, 398137187630263680, -42231051143176248] * (4 - 3 * T) ^ 0 + (X ^ 2 * T ^ 12) * evalL T [-2562409932238356480, 15537320365633044480, -41877789974137405440, 64339124751561129984, -64991983401973186560, 53840357587939590144, -40849135555272007680, 21934143176066426880, -5763629747695961088, 389908401992962560] * (4 - 3 * T) ^ 0 + (X ^ 3 * T ^ 15) * evalL T [-1449096585903341568, 5407621290230022144, -6316187866443546624, -2094592701530898432, 9564753810893045760, -5332296238816296960, 207379870834360320] * (4 - 3 * T) ^ 0 := by ring
        rw [h2, hxj0, hxj1, hxj2, hxj3]
        simp only [evalL_addL, evalL_mulL, evalL_powL, evalL_shiftL, h43L, show evalL T [-1, 1] = T - 1 by simp [evalL]; ring]; ring
      have hRHS : T ^ 7 * (4 - 3 * T) ^ 10 * ((2377975354344 : PowerSeries ℚ) - 1381966195968 * X) = evalL T (mulL (powL [4, -3] 10) (addL (shiftL 7 [2377975354344]) (scaleL (-1381966195968) (mulL [-1, 1] (shiftL 3 [1]))))) := by
        simp only [evalL_mulL, evalL_powL, evalL_addL, evalL_shiftL, evalL_scaleL, h43L, show evalL T [-1, 1] = T - 1 by simp [evalL]; ring, show evalL T [2377975354344] = (2377975354344 : PowerSeries ℚ) by simp [evalL], show evalL T [1] = (1 : PowerSeries ℚ) by simp [evalL]]
        calc _ = (4 - 3 * T) ^ 10 * ((2377975354344 : PowerSeries ℚ) * T ^ 7 - 1381966195968 * (X * T ^ 7)) := by ring
          _ = (4 - 3 * T) ^ 10 * ((2377975354344 : PowerSeries ℚ) * T ^ 7 - 1381966195968 * ((T - 1) * T ^ 3)) := by rw [hxr]
          _ = _ := by push_cast; ring
      rw [hLHS, hRHS]
      exact evalL_eq_trim T _ _ (by decide)
    have hunit : T ^ 7 * (4 - 3 * T) ^ 10 * (T⁻¹ ^ 7 * inv43 ^ 10) = 1 := by
      calc _ = (T * T⁻¹) ^ 7 * ((4 - 3 * T) * inv43) ^ 10 := by ring
        _ = 1 := by rw [hTT, h43]; norm_num
    calc _ = (T⁻¹ ^ 7 * inv43 ^ 10) * (T ^ 7 * (4 - 3 * T) ^ 10 * (X ^ 0 * ((2377975354344 : PowerSeries ℚ) * (A) + (5117093595162 : PowerSeries ℚ) * (theta (A)) + (-461143675071 : PowerSeries ℚ) * (theta (theta (A))) + (-6138004010652 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-2937742094763 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 1 * ((27203525437752 : PowerSeries ℚ) * (A) + (337714499500920 : PowerSeries ℚ) * (theta (A)) + (551027733543792 : PowerSeries ℚ) * (theta (theta (A))) + (288118428145344 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (39322791505152 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 2 * ((-4094328123763200 : PowerSeries ℚ) * (A) + (-8377165883692032 : PowerSeries ℚ) * (theta (A)) + (-5493835696005120 : PowerSeries ℚ) * (theta (theta (A))) + (-1081713922375680 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (46619105624064 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))) + X ^ 3 * ((-12418420736655360 : PowerSeries ℚ) * (A) + (-30143310412382208 : PowerSeries ℚ) * (theta (A)) + (-26881878498738176 : PowerSeries ℚ) * (theta (theta (A))) + (-10413305550077952 : PowerSeries ℚ) * (theta (theta (theta (A)))) + (-1473031998275584 : PowerSeries ℚ) * (theta (theta (theta (theta (A)))))))) := by rw [← mul_assoc, mul_comm (T⁻¹ ^ 7 * inv43 ^ 10), hunit, one_mul]
      _ = (T⁻¹ ^ 7 * inv43 ^ 10) * (T ^ 7 * (4 - 3 * T) ^ 10 * ((2377975354344 : PowerSeries ℚ) - 1381966195968 * X)) := by rw [hmul]
      _ = _ := by rw [← mul_assoc, mul_comm (T⁻¹ ^ 7 * inv43 ^ 10), hunit, one_mul]
  intro n hn
  have hc := congrArg (coeff n) hODE
  have hrhs0 : coeff n ((2377975354344 : PowerSeries ℚ) - 1381966195968 * X) = 0 := by
    rw [map_sub, show (2377975354344 : PowerSeries ℚ) = C 2377975354344 from (map_ofNat C 2377975354344).symm,
      coeff_C, if_neg (by omega), coeff_ofNat_mul, coeff_X,
      if_neg (by omega), mul_zero, sub_self]
  rw [hrhs0] at hc
  simp only [map_add] at hc
  rw [coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul',
    if_pos (Nat.zero_le n), if_pos (by omega), if_pos (by omega), if_pos (by omega),
    Nat.sub_zero] at hc
  simp only [map_add] at hc
  repeat first
    | rw [coeff_neg_mul] at hc
    | rw [coeff_ofNat_mul] at hc
    | rw [coeff_theta] at hc
  have hcast1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    have : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast (show (n - 1) + 1 = n by omega)
    linarith
  have hcast2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    have : ((n - 2 : ℕ) : ℚ) + 2 = (n : ℚ) := by exact_mod_cast (show (n - 2) + 2 = n by omega)
    linarith
  have hcast3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
    have : ((n - 3 : ℕ) : ℚ) + 3 = (n : ℚ) := by exact_mod_cast (show (n - 3) + 3 = n by omega)
    linarith
  have hgoal : matharLHS (fun k => coeff k A) n = ((2377975354344 : ℚ) + (5117093595162 : ℚ) * (n : ℚ) + (-461143675071 : ℚ) * (n : ℚ) ^ 2 + (-6138004010652 : ℚ) * (n : ℚ) ^ 3 + (-2937742094763 : ℚ) * (n : ℚ) ^ 4) * coeff n A + ((27203525437752 : ℚ) + (337714499500920 : ℚ) * ((n : ℚ) - 1) + (551027733543792 : ℚ) * ((n : ℚ) - 1) ^ 2 + (288118428145344 : ℚ) * ((n : ℚ) - 1) ^ 3 + (39322791505152 : ℚ) * ((n : ℚ) - 1) ^ 4) * coeff (n - 1) A + ((-4094328123763200 : ℚ) + (-8377165883692032 : ℚ) * ((n : ℚ) - 2) + (-5493835696005120 : ℚ) * ((n : ℚ) - 2) ^ 2 + (-1081713922375680 : ℚ) * ((n : ℚ) - 2) ^ 3 + (46619105624064 : ℚ) * ((n : ℚ) - 2) ^ 4) * coeff (n - 2) A + ((-12418420736655360 : ℚ) + (-30143310412382208 : ℚ) * ((n : ℚ) - 3) + (-26881878498738176 : ℚ) * ((n : ℚ) - 3) ^ 2 + (-10413305550077952 : ℚ) * ((n : ℚ) - 3) ^ 3 + (-1473031998275584 : ℚ) * ((n : ℚ) - 3) ^ 4) * coeff (n - 3) A := by
    unfold matharLHS; ring
  rw [hgoal]
  simp only [hcast1, hcast2, hcast3] at hc
  linarith

end OMA.P_oeis_a078999_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a078999_c2.main := by
  rcases OMA.P_oeis_a078999_c2.exists_unique_quartic with ⟨T, hT, huniq⟩
  have hcoeff := OMA.P_oeis_a078999_c2.tennisGF_eq_a T hT
  have hrecA := OMA.P_oeis_a078999_c2.tennisGF_mathar T hT
  have hrec : ∀ n : ℕ, 3 ≤ n → OMA.S_oeis_a078999_c2.matharLHS OMA.S_oeis_a078999_c2.a n = 0 := by
    intro n hn
    have h := hrecA n hn
    simpa only [hcoeff] using h
  refine ⟨fun n hn => ?_, ⟨T, hT, huniq⟩, fun U hU =>
    ⟨OMA.P_oeis_a078999_c2.T_eq_A002293 U hU,
     OMA.P_oeis_a078999_c2.tennisGF_eq_a U hU,
     OMA.P_oeis_a078999_c2.tennisGF_mathar U hU⟩⟩
  simpa only [OMA.S_oeis_a078999_c2.matharLHS] using hrec n hn
