import OMAStatements.S_oeis_a243662_c2
open PowerSeries OMA.S_oeis_a243662_c2
noncomputable section
private abbrev R := Polynomial ℚ
private abbrev A := PowerSeries R
private lemma hf : HasSubst F := HasSubst.substInvOfIsUnit g _
private def S (P : A) : A := subst F P
private lemma sx : S X = F := subst_X hf
private lemma sc (a : R) : S (C a) = C a := subst_C a
private lemma sm (a b : A) : S (a*b) = S a * S b := subst_mul hf a b
private lemma sa (a b : A) : S (a+b) = S a + S b := subst_add hf a b

private lemma unitPhi : phi * invOfUnit phi 1 = 1 :=
  mul_invOfUnit _ _ (by simp [phi])

private lemma fixedF : F = X * S phi := by
  have h : S g = X := subst_substInvOfIsUnit_right g (by simp [g]) _
  rw [← h, ← sm, show g * phi = X by
    unfold g
    rw [mul_assoc, mul_comm (invOfUnit _ _), unitPhi, mul_one], sx]

private def E : A := X * derivative R phi * invOfUnit phi 1

private lemma euler (n m : ℕ) :
    coeff m (phi^(n+1)) * (m : R) =
    coeff m (phi^(n+1) * E) * ((n : R)+1) := by
  have h : X * derivative R (phi^(n+1)) = (n+1 : A) * (phi^(n+1) * E) := by
    rw [derivative_pow, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    unfold E
    conv_rhs =>
      rw [show phi ^ n * phi * (X * derivative R phi * invOfUnit phi 1) =
        phi ^ n * (X * derivative R phi) * (phi * invOfUnit phi 1) by ring, unitPhi]
    ring
  have t := congrArg (coeff m) h
  rw [show (n+1 : A) = C (n+1 : R) by simp, coeff_C_mul, mul_comm ((n:R)+1)] at t
  rw [← t]
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

set_option maxHeartbeats 800000 in
private lemma revertCoeff (n : ℕ) (P : A) :
    coeff n (S P) = coeff n (P * (phi^n * (1-E))) := by
  induction n generalizing P with
  | zero =>
    rw [eq_X_mul_shift_add_const P, sa, sm, sx, sc, fixedF]
    simp [coeff_zero_eq_constantCoeff_apply, E]
  | succ n ih =>
    have z : coeff (n+1) (phi^(n+1) * (1-E)) = 0 := by
      rw [mul_sub, mul_one, map_sub, sub_eq_zero]
      apply mul_right_cancel₀ (show (n:R)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
      simpa using euler n (n+1)
    rw [eq_X_mul_shift_add_const P, sa, sm, sx, sc, fixedF,
      map_add, coeff_C, if_neg (Nat.succ_ne_zero n), add_zero, mul_assoc,
      ← sm, coeff_succ_X_mul, ih, add_mul, map_add, coeff_C_mul, z,
      mul_zero, add_zero, mul_assoc X, coeff_succ_X_mul, pow_succ]
    apply congrArg (coeff n)
    ac_rfl

private lemma lagrange (n : ℕ) :
    coeff (n+1) F * ((n:R)+1) = coeff n (phi^(n+1)) := by
  rw [← sx, revertCoeff, coeff_succ_X_mul, mul_sub, mul_one, map_sub]
  linear_combination euler n n

private lemma binom (n m : ℕ) (hm : m ≤ n) :
    coeff m ((1 + X : A)^n) = (n.choose m : R) := by
  rw [add_comm, add_pow, map_sum, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · rw [one_pow, mul_one, ← map_natCast (C (R := R)), coeff_mul_C, coeff_X_pow_self, one_mul]
  · intro i _ hi
    rw [one_pow, mul_one, ← map_natCast (C (R := R)), coeff_mul_C, coeff_X_pow, if_neg (Ne.symm hi), zero_mul]

private lemma term (n i : ℕ) (hi : i ≤ n) :
    (X * C Polynomial.X : A)^i * (1+X)^(n-i) * (n.choose i : A) * ((1+X)^2)^n =
    X^i * ((1+X)^(3*n-i) * C (Polynomial.X^i * (n.choose i : R))) := by
  rw [mul_pow, ← pow_mul, show 3*n-i = n-i+2*n by omega, pow_add, map_mul, map_pow, map_natCast]
  ring

private lemma extract (n j : ℕ) (hj : j < n) :
    (coeff (n-1) (phi^n)).coeff j =
      ((3*n-j).choose (n-1-j) : ℚ) * (n.choose j : ℚ) := by
  unfold phi
  rw [mul_pow, add_comm (1+X : A), add_pow, Finset.sum_mul, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · rw [term n j (by omega), coeff_X_pow_mul', if_pos (by omega), coeff_mul_C,
      binom _ _ (by omega), mul_left_comm, Polynomial.coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self, ← Nat.cast_mul, Polynomial.coeff_natCast_ite]
    simp
  · intro i hi hne
    simp only [Finset.mem_range] at hi
    rw [term n i (by omega), coeff_X_pow_mul']
    split
    · rw [coeff_mul_C, binom _ _ (by omega), mul_left_comm, Polynomial.coeff_X_pow_mul',
        ← Nat.cast_mul, Polynomial.coeff_natCast_ite]
      split
      · rw [if_neg (by omega), Nat.cast_zero]
      · simp
    · simp

theorem OMA.solution : type_of% @OMA.S_oeis_a243662_c2.main := by
  intro n k hk hkn
  have hn : 0 < n := by omega
  have hd : 0 < (3*n).choose (k-1) := Nat.choose_pos (by omega)
  have ht : T n k * n = ((3*n-(k-1)).choose (n-1-(k-1)) : ℚ) * (n.choose (k-1) : ℚ) := by
    have h : coeff n F * (n:R) = coeff (n-1) (phi^n) := by
      have t := lagrange (n-1)
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at t
      exact t
    rw [← extract n (k-1) (by omega), ← h, Polynomial.coeff_mul_natCast]
    rfl
  have a := Nat.add_one_mul_choose_eq (3*n) (n-1)
  rw [Nat.sub_add_cancel hn] at a
  have b := Nat.choose_mul (n := 3*n) (k := n-1) (s := k-1) (by omega)
  have c := Nat.choose_mul_succ_eq (3*n) n
  rw [show 3*n+1-n = 2*n+1 by omega] at c
  have aq := congrArg (Nat.cast : ℕ → ℚ) a
  have bq := congrArg (Nat.cast : ℕ → ℚ) b
  have cq := congrArg (Nat.cast : ℕ → ℚ) c
  push_cast at aq bq cq
  constructor
  · apply (eq_div_iff (by positivity)).mpr
    apply mul_right_cancel₀ (show (n:ℚ) ≠ 0 by positivity)
    linear_combination
      ((3*n).choose (k-1) : ℚ) * (3*(n:ℚ)+1) * ht -
      (n.choose (k-1) : ℚ) * (3*(n:ℚ)+1) * bq +
      (n.choose (k-1) : ℚ) * ((n-1).choose (k-1) : ℚ) * aq
  · unfold A001764 A001263
    field_simp
    linear_combination - (n.choose (k-1) : ℚ) * ((n-1).choose (k-1) : ℚ) * cq

end
