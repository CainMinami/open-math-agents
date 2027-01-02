import OMAStatements.S_mo_213076_c2

open Polynomial Complex OMA.S_mo_213076_c2

private lemma diff (a : ℂ[X]) (k : ℕ) :
    a * derivative (a^k) = C (k : ℂ) * a^k * derivative a := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_pow_succ, pow_succ, Nat.cast_succ]
    ring

set_option maxHeartbeats 1200000 in
private lemma formula (n k : ℕ) (hk : k ≤ n) (z : ℂ) (l : ℕ) (hl : l ≤ n) :
    ((1 + C z * X)^k * (1 + X)^(n-k)).coeff l =
      (n.choose l : ℂ) * weight n k z l := by
  let a : ℂ[X] := 1 + C z * X
  let b : ℂ[X] := 1 + X
  let p := a^k * b^(n-k)
  have da : derivative a = C z := by simp [a]
  have db : derivative b = 1 := by simp [b]
  have eq : derivative p + C (1+z) * (X * derivative p) +
      C z * (X * (X * derivative p)) =
      C (z * k + ↑(n-k)) * p + C (z * n) * (X * p) := by
    have h := diff a k
    have g := diff b (n-k)
    rw [da] at h
    rw [db] at g
    have e : a * b * derivative p =
        b * (C (k : ℂ) * a^k * C z) * b^(n-k) +
        a * a^k * (C ((n-k : ℕ) : ℂ) * b^(n-k) * 1) := by
      rw [← h, ← g]
      unfold p
      rw [derivative_mul]
      ring
    have hn : C (n : ℂ) = C (k : ℂ) + C ((n-k : ℕ) : ℂ) := by
      rw [← map_add, ← Nat.cast_add, Nat.add_sub_of_le hk]
    simp only [map_add, map_mul, map_one, hn]
    unfold p at e ⊢
    unfold a b at e ⊢
    linear_combination e
  change p.coeff l = _
  have base : p.coeff 0 = 1 := by
    change constantCoeff p = 1
    simp only [p, a, b, map_mul, map_pow, map_add, map_one]
    simp
  induction l using Nat.strong_induction_on with
  | h l ih =>
    match l with
    | 0 => simp [base, weight]
    | 1 =>
      have e := congrArg (fun q : ℂ[X] => q.coeff 0) eq
      simp [coeff_derivative, base] at e
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp [weight, e, hn, mul_div_cancel₀]
    | j + 2 =>
      have e := congrArg (fun q : ℂ[X] => q.coeff (j+1)) eq
      simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative,
        Nat.cast_add, Nat.cast_one] at e
      have x : (X * derivative p).coeff j = p.coeff j * j := by
        cases j <;> simp [coeff_X_mul, coeff_derivative]
      rw [x, ih (j+1) (by omega) (by omega), ih j (by omega) (by omega)] at e
      have ch (i : ℕ) (hi : i ≤ n) :
          (n.choose (i+1) : ℂ) * ((i : ℂ)+1) = n.choose i * ((n : ℂ)-i) := by
        have t := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq n i)
        push_cast [Nat.cast_sub hi] at t
        exact t
      have u := ch j (by omega)
      have v := ch (j+1) (by omega)
      rw [Nat.cast_add, Nat.cast_one] at v
      have d : (n : ℂ) - (j + 1) ≠ 0 := sub_ne_zero.mpr (by
        exact_mod_cast (show n ≠ j+1 by omega))
      rw [weight, ← mul_div_assoc, eq_div_iff d]
      apply mul_right_cancel₀ (show (j : ℂ)+1+1 ≠ 0 by
        exact_mod_cast (show j+1+1 ≠ 0 by omega))
      linear_combination
        ((n : ℂ) - (j+1)) * e -
        ((z * k + ↑(n-k : ℕ) - (1+z)*(j+1)) * weight n k z (j+1) +
          z*(j+1)*weight n k z j) * v -
        ((n : ℂ) - (j+1)) * z * weight n k z j * u

theorem OMA.solution : type_of% @OMA.S_mo_213076_c2.main := by
  intro n k l hk hl
  rw [mul_assoc, add_mul, coeff_C_mul, coeff_add, sub_eq_add_neg,
    ← neg_mul, ← map_neg, formula n k hk I l (hl.trans hk),
    formula n k hk (-I) l (hl.trans hk)]
  ring
