import OMAStatements.S_oeis_a122047_c2
open OMA.S_oeis_a122047_c2
open RatFunc hiding X

private lemma dominant {x y : RatFunc ℚ} (h : y.intDegree < x.intDegree) (hx : x ≠ 0) :
    x+y ≠ 0 ∧ (x+y).intDegree = x.intDegree := by
  have hn : x+y ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e, intDegree_neg] at h
    omega
  by_cases hy : y = 0
  · simp [hy, hx]
  have u := intDegree_add_le hy hn
  have v := @intDegree_add_le ℚ _ (x+y) (-y) (neg_ne_zero.mpr hy) (by simpa using hx)
  rw [add_neg_cancel_right, intDegree_neg] at v
  exact ⟨hn, by omega⟩

private def g : ℕ → ℤ
  | n+5 => g n + ↑(n-1 : ℕ)
  | _ => 0

private lemma gm (n : ℕ) : g n ≤ g (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    rw [Nat.add_comm 5 k, g, show k+5+1 = k+1+5 by omega, g.eq_1 (k+1)]
    have := ih k (by omega)
    omega

private lemma start6 : P 6 ≠ 0 ∧ (P 6).intDegree = 0 := by
  have h := dominant (x := (1 : RatFunc ℚ)) (y := RatFunc.X⁻¹)
    (by simp) one_ne_zero
  simpa [P, add_comm] using h

private lemma start7 : P 7 ≠ 0 ∧ (P 7).intDegree = 0 := by
  have h := dominant (x := RatFunc.C (2 : ℚ)) (y := RatFunc.X⁻¹)
    (by rw [intDegree_C]; simp) (by simp)
  have e : P 7 = RatFunc.C (2 : ℚ) + RatFunc.X⁻¹ := by
    norm_num [P]
    ring
  rw [e]
  rw [intDegree_C] at h
  exact h

private lemma xp (n : ℕ) : ((RatFunc.X : RatFunc ℚ)^n).intDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, intDegree_mul (pow_ne_zero _ X_ne_zero) X_ne_zero, ih, intDegree_X]
    simp

private lemma step (m : ℕ) : P (m+1) ≠ 0 ∧
    (P (m+1)).intDegree = (P m).intDegree + g m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m < 7
    · interval_cases m
      all_goals first | (simp [P,g]; done) | skip
      · simpa [show P 5 = 1 by simp [P], g] using start6
      · simpa [start6.2, g] using start7
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ m by omega)
    rw [Nat.add_comm 5 n] at *
    have h0 : P n ≠ 0 := by
      cases n with
      | zero => simp [P]
      | succ n => exact (ih n (by omega)).1
    obtain ⟨h1,d1⟩ := ih n (by omega)
    obtain ⟨h2,d2⟩ := ih (n+1) (by omega)
    obtain ⟨h4,d4⟩ := ih (n+3) (by omega)
    obtain ⟨h5,d5⟩ := ih (n+4) (by omega)
    have hx : (RatFunc.X : RatFunc ℚ)^(n-1 : ℕ) ≠ 0 := pow_ne_zero _ X_ne_zero
    have hd := dominant (y := P (n+4) * P (n+2))
      (x := RatFunc.X^(n-1 : ℕ) * P (n+5) * P (n+1)) (by
        rw [intDegree_mul h4 h2, intDegree_mul (mul_ne_zero hx h5) h1,
          intDegree_mul hx h5, xp]
        rw [d5, d2]
        have hh : g (n+1) ≤ g (n+4) := (gm (n+1)).trans ((gm (n+2)).trans (gm (n+3)))
        clear d1 d2 d5 d4
        rw [show n+3+1 = n+4 by rfl]
        omega) (mul_ne_zero (mul_ne_zero hx h5) h1)
    rw [P.eq_1 n, show (n:ℤ)-1 = ↑(n-1 : ℕ) by omega, zpow_natCast]
    refine ⟨div_ne_zero hd.1 h0, ?_⟩
    rw [intDegree_div hd.1 h0, hd.2, intDegree_mul (mul_ne_zero hx h5) h1,
      intDegree_mul hx h5, xp, g.eq_1 n]
    rw [d1]
    clear d1 d2 d5 d4
    rw [show n+4+1 = n+5 by rfl]
    omega

private lemma diff (n : ℕ) : a (n+1) = a n + g (n+6) := (step (n+6)).2

private lemma init0 : a 0 = 0 := start6.2
private lemma init1 : a 1 = 0 := by
  rw [diff 0, init0]
  decide
private lemma init2 : a 2 = 1 := by
  rw [diff 1, init1]
  decide
private lemma init3 : a 3 = 3 := by
  rw [diff 2, init2]
  decide
private lemma init4 : a 4 = 6 := by
  rw [diff 3, init3]
  decide
private lemma init5 : a 5 = 10 := by
  rw [diff 4, init4]
  decide
private lemma init6 : a 6 = 15 := by
  rw [diff 5, init5]
  decide
private lemma init7 : a 7 = 22 := by
  rw [diff 6, init6]
  decide

private lemma shift (n : ℕ) : 2 * (a (n+5) - a n) = ((n:ℤ)+4)*(n+5) := by
  induction n with
  | zero =>
    norm_num [init0, init5]
  | succ n ih =>
    rw [show n.succ+5 = n+5+1 by omega, diff, diff n, show n+5+6 = n+6+5 by omega,
      g.eq_1 (n+6), show n+6-1 = n+5 by omega]
    push_cast
    linarith

private lemma rec8 (n : ℕ) : a (n+8) = 3*a (n+7) - 3*a (n+6) + a (n+5) +
    a (n+3) - 3*a (n+2) + 3*a (n+1) - a n := by
  have h1 := shift (n+1)
  have h2 := shift (n+2)
  have h3 := shift (n+3)
  push_cast at *
  linarith [shift n]

private def correction (n : ℕ) : ℤ :=
  (if n = 0 then -1 else (-1 : ℤ)^((n-1)/5)) * b (n+1)

private lemma periodic (n : ℕ) : correction (n+5) = correction n := by
  cases n with
  | zero => decide
  | succ k =>
    have hb : b (k+1+5+1) = -b (k+1+1) := by
      unfold b
      split_ifs <;> omega
    unfold correction
    rw [hb, if_neg (by omega), if_neg (by omega),
      show (k+1+5-1)/5 = (k+1-1)/5+1 by omega, pow_succ]
    ring

private lemma formula (n : ℕ) :
    (n:ℤ)^3 + 6*n^2 + 5*n = 30*a n + 6 + 6*correction n ∧
      -1 ≤ correction n ∧ correction n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 5
    · interval_cases n <;> norm_num [correction, b, init0, init1, init2, init3, init4]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
    rw [Nat.add_comm 5 k, periodic]
    obtain ⟨e,l,u⟩ := ih k (by omega)
    refine ⟨?_,l,u⟩
    push_cast
    linarith [shift k]

open PowerSeries in
private lemma gf :
    PowerSeries.mk (fun n => (a n : ℚ)) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) *
      (1 - X) ^ 4 = X ^ 2 := by
  let A := PowerSeries.mk (fun n => (a n : ℚ))
  have expand : A * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) * (1 - X) ^ 4 =
      A - (A*X^1 + A*X^1 + A*X^1) + (A*X^2 + A*X^2 + A*X^2) - A*X^3 -
      A*X^5 + (A*X^6 + A*X^6 + A*X^6) - (A*X^7 + A*X^7 + A*X^7) + A*X^8 := by ring
  rw [expand]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', A, coeff_mk, coeff_X_pow]
  by_cases h : n < 8
  · interval_cases n <;> norm_num [init0,init1,init2,init3,init4,init5,init6,init7]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ n by omega)
  rw [Nat.add_comm 8 k]
  simp only [if_pos (show 1 ≤ k+8 by omega), if_pos (show 2 ≤ k+8 by omega),
    if_pos (show 3 ≤ k+8 by omega), if_pos (show 5 ≤ k+8 by omega),
    if_pos (show 6 ≤ k+8 by omega), if_pos (show 7 ≤ k+8 by omega),
    if_pos (show 8 ≤ k+8 by omega)]
  rw [rec8]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a122047_c2.main := by
  refine ⟨?_, ?_, gf, ?_, ?_⟩
  · rintro (_ | m)
    · simp [P]
    · exact (step m).1
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 8 k]
    exact rec8 k
  · intro n
    obtain ⟨e,l,u⟩ := formula n
    omega
  · intro n
    have he : ((n:ℤ)+1)*(n+2)*(n+3) = 6*(5*a n + n + 2 + correction n) := by
      linarith [(formula n).1]
    rw [he]
    unfold correction
    omega
