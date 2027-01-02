import OMAStatements.S_mo_263940_c2

open OMA.S_mo_263940_c2

private theorem bounds (a b : ℝ) (n : ℕ) :
    (height a b n : ℝ) ≤ n*a+b ∧ n*a+b < (height a b n : ℝ)+1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private theorem stepBound (a b : ℝ) (ha : 0 < a) (hu : a < 1) (n : ℕ) :
    height a b (n+1) = height a b n ∨ height a b (n+1) = height a b n + 1 := by
  have h := bounds a b n
  have g := bounds a b (n+1)
  push_cast at g
  have l : height a b n ≤ height a b (n+1) := by
    by_contra! e
    have : (height a b (n+1) : ℝ) + 1 ≤ height a b n := by exact_mod_cast (show height a b (n+1) + 1 ≤ height a b n by omega)
    linarith
  have u : height a b (n+1) ≤ height a b n + 1 := by
    by_contra! e
    have : (height a b n : ℝ) + 2 ≤ height a b (n+1) := by exact_mod_cast (show height a b n + 2 ≤ height a b (n+1) by omega)
    linarith
  omega

theorem OMA.solution : type_of% @OMA.S_mo_263940_c2.main := by
  intro a b A B ha hu hi hA hB hne
  constructor
  · rintro ⟨N,T,hT,hper⟩
    let D := height a b (N+T) - height a b N
    have diff (n : ℕ) (hn : N ≤ n) : height a b (n+T) - height a b n = D := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        have e := hper n hn
        unfold digit at e
        rw [show n+1+T = n+T+1 by omega]
        rcases stepBound a b ha hu n with f|f <;>
          rcases stepBound a b ha hu (n+T) with g|g <;>
          simp [f,g,hne,Ne.symm hne] at e <;> omega
    have mult (k : ℕ) : height a b (N+k*T) = height a b N + k*D := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc]
        have := diff (N+k*T) (by omega)
        push_cast
        rw [add_mul, one_mul]
        omega
    have eq : (T : ℝ)*a - D = 0 := by
      by_contra h
      obtain ⟨k,hk⟩ := exists_nat_gt (1 / |(T : ℝ)*a - D|)
      have hh := (div_lt_iff₀ (abs_pos.mpr h)).mp hk
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), ← abs_mul] at hh
      have u := bounds a b (N+k*T)
      rw [mult] at u
      push_cast at u
      have v := bounds a b N
      rcases lt_abs.mp hh with e|e <;> linarith
    apply hi
    refine ⟨(D : ℚ) / T, ?_⟩
    push_cast
    apply (div_eq_iff (by positivity : (T : ℝ) ≠ 0)).2
    linarith
  intro x hx he n p q hq
  let C : ℝ := A + (B : ℝ) + 2
  have hc : 0 < C := by unfold C; positivity
  have dlo (i : ℕ) : 1 ≤ (digit a b A B i : ℝ) := by
    exact_mod_cast (show 1 ≤ digit a b A B i by unfold digit; split <;> omega)
  have low (i : ℕ) : 1 ≤ (C-1)*x i := by
    have d : (digit a b A B i : ℝ) ≤ (A : ℝ)+B := by
      exact_mod_cast (show digit a b A B i ≤ A+B by unfold digit; split <;> omega)
    calc
      _ = (digit a b A B i + x (i+1))*x i := by rw [mul_comm, he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith [(hx (i+1)).2]) (hx i).1.le
  have high (i : ℕ) : 1 ≤ C*(1-x i) := by
    have m := mul_le_mul_of_nonneg_left (dlo i) (hx i).1.le
    have r : x i * x (i+1) ≤ 1-x i := by nlinarith [he i]
    have c1 : 0 ≤ C-1 := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B]
    nlinarith [mul_le_mul_of_nonneg_left (low (i+1)) (hx i).1.le,
      mul_le_mul_of_nonneg_left r c1]
  change 1 ≤ C * _ * _
  induction q using Nat.strong_induction_on generalizing n p with
  | h q ih =>
    by_contra! small
    have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have sm : C * |q*x n - p| < 1 := by
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (by linarith : (1 : ℝ) ≤ 2*q-1)) (abs_nonneg _)) small
    have err : |q*x n - p| < 1-x n := by
      exact lt_of_mul_lt_mul_left (sm.trans_le (high n)) hc.le
    have pos : 0 < p := by
      by_contra! hp
      have pp : (p : ℝ) ≤ 0 := by exact_mod_cast hp
      have l : x n ≤ |q*x n - p| := by
        nlinarith [(hx n).1, le_abs_self ((q : ℝ)*x n-p)]
      nlinarith [low n, (hx n).1, mul_le_mul_of_nonneg_left l hc.le]
    have pq : p < (q : ℤ) := by
      have : (p : ℝ) < q := by nlinarith [(abs_lt.mp err).1, (hx n).2]
      exact_mod_cast this
    have h := ih p.toNat (by omega) (n+1) ((q : ℤ)-p*digit a b A B n) (by omega)
    rw [show (p.toNat : ℝ) = p by exact_mod_cast Int.toNat_of_nonneg pos.le] at h
    push_cast at h
    have e : |(q : ℝ)*x n-p| = x n * |p*x (n+1)-(q-p*(digit a b A B n : ℝ))| := by
      conv_rhs => lhs; rw [← abs_of_pos (hx n).1]
      rw [← abs_mul, ← abs_neg ((q : ℝ)*x n-p)]
      congr 1
      linear_combination -(p : ℝ) * he n
    rw [e] at small
    have q2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    have twice : 2 * |(q : ℝ)*x n-p| < 1-x n := by
      apply lt_of_mul_lt_mul_left _ hc.le
      apply lt_of_lt_of_le _ (high n)
      rw [e, ← mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 2*q-1) hc.le)
        (mul_nonneg (hx n).1.le (abs_nonneg _))) small
    have l : 2*(p : ℝ)-1 ≤ (2*(q : ℝ)-1)*x n := by
      linarith [neg_le_abs ((q : ℝ)*x n-p)]
    apply (not_lt_of_ge h)
    refine lt_of_le_of_lt ?_ small
    rw [← mul_assoc, mul_assoc C (2*(q : ℝ)-1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l hc.le) (abs_nonneg _)
