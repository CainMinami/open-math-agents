import OMAStatements.S_oeis_a276706_c2

open OMA.S_oeis_a276706_c2

private theorem scale (n : ℕ) (h : 3 ≤ n) :
    Nat.gcd ((n-3)%6) 6 * L n + 9 = n^2 := by
  have g : Nat.gcd (n+3) (n-3) = Nat.gcd ((n-3)%6) 6 := by
    rw [show n+3 = 6+(n-3) by omega, Nat.gcd_add_self_left, Nat.gcd_rec 6]
  unfold L
  have e : ((n:ℤ)-3) = ((n-3:ℕ):ℤ) := by omega
  rw [e, Int.natAbs_natCast, ← g, Nat.gcd_mul_lcm]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

private theorem full (n : ℕ) (h : 8 ≤ n) (r : n%6 = 2 ∨ n%6 = 4) :
    L n + 9 = n^2 := by
  have e := scale n (by omega)
  rcases (show (n-3)%6 = 5 ∨ (n-3)%6 = 1 by omega) with a|a <;>
    rw [a] at e <;> simpa [Nat.gcd] using e

private theorem record (n : ℕ) (h : 8 ≤ n) (r : n%6 = 2 ∨ n%6 = 4) :
    IsRecord n := by
  have e := full n h r
  have lo : 50 < L n := by nlinarith
  refine ⟨by omega, by omega, ?_⟩
  intro j hj hj'
  by_cases jl : j < 4
  · have : L j ≤ 50 := by interval_cases j <;> decide
    omega
  have ge := scale j (by omega)
  have hp : 1 ≤ Nat.gcd ((j-3)%6) 6 := Nat.gcd_pos_of_pos_right _ (by decide)
  nlinarith [Nat.mul_le_mul_right (L j) hp]

private theorem gap (m n : ℕ) (hm : 8 ≤ m) (r : m%6 = 2 ∨ m%6 = 4)
    (h : m < n) (hd : n ≤ m+3) (h' : m = 8 → n = 9)
    (s : n%6 ≠ 2) (u : n%6 ≠ 4) : ¬ IsRecord n := by
  have ge := scale n (by omega)
  have hp : 2 ≤ Nat.gcd ((n-3)%6) 6 := by
    generalize he : (n-3)%6 = v
    have : v < 6 := by omega
    interval_cases v <;> first | decide | omega
  have le : 2 * L n + 9 ≤ n^2 := by nlinarith [Nat.mul_le_mul_right (L n) hp]
  have e := full m hm r
  intro bad
  have b := bad.2.2 m h (by omega)
  by_cases me : m = 8
  · specialize h' me
    subst m n
    norm_num at *
    omega
  have : 10 ≤ m := by omega
  have H : 10*m ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right m this
  have hh : n^2 ≤ (m+3)^2 := Nat.pow_le_pow_left hd 2
  nlinarith

private theorem indices (k : ℕ) :
    Nat.count IsRecord (6*k+8) = 2*k+6 ∧ Nat.count IsRecord (6*k+10) = 2*k+7 := by
  have pair (j : ℕ) : Nat.count IsRecord (6*j+10) = Nat.count IsRecord (6*j+8) + 1 := by
    have h := record (6*j+8) (by omega) (by omega)
    have h' := gap (6*j+8) (6*j+9) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [Nat.count_succ _ (6*j+9), Nat.count_succ _ (6*j+8), if_pos h, if_neg h', Nat.add_zero]
  induction k with
  | zero => decide
  | succ k ih =>
    have g (n : ℕ) (hn : 6*k+10 < n) (hn' : n ≤ 6*k+13) :=
      gap (6*k+10) n (by omega) (by omega) hn hn' (by omega) (by omega) (by omega)
    rw [pair (k+1), show 6*(k+1)+8 = 6*k+14 by omega,
      Nat.count_succ _ (6*k+13), Nat.count_succ _ (6*k+12),
      Nat.count_succ _ (6*k+11), Nat.count_succ _ (6*k+10),
      if_pos (record _ (by omega) (by omega)),
      if_neg (g (6*k+11) (by omega) (by omega)), if_neg (g (6*k+12) (by omega) (by omega)),
      if_neg (g (6*k+13) (by omega) (by omega)), ih.2]
    omega

private theorem closedForm (n : ℕ) (h : 6 < n) :
    2 * (a n : ℤ) = 6 * n - 27 - (-1)^n := by
  let k := (n-7)/2
  have e : n = 2*k+7 ∨ n = 2*k+8 := by unfold k; omega
  unfold a
  rcases e with e|e
  · have ne := Nat.nth_count (record (6*k+8) (by omega) (by omega))
    rw [(indices k).1] at ne
    rw [e, show 2*k+7-1=2*k+6 by omega, ne, pow_add, pow_mul]
    norm_num
    ring
  · have ne := Nat.nth_count (record (6*k+10) (by omega) (by omega))
    rw [(indices k).2] at ne
    rw [e, show 2*k+8-1=2*k+7 by omega, ne, pow_add, pow_mul]
    norm_num
    ring

private theorem recEq (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = a (n-1) + a (n-2) - a (n-3) := by
  have step (m : ℕ) (hm : 6 < m) : (a (m+2) : ℤ) = a m + 6 := by
    have h := closedForm (m+2) (by omega)
    rw [pow_add] at h
    norm_num at h
    linarith [closedForm m hm]
  have h := step (n-2) (by omega)
  have h' := step (n-3) (by omega)
  rw [show n-2+2=n by omega] at h
  rw [show n-3+2=n-1 by omega] at h'
  linarith

private theorem small (i j : ℕ) (h : IsRecord j) (hc : Nat.count IsRecord j = i-1) :
    a i = j := by unfold a; rw [← hc, Nat.nth_count h]

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a276706_c2.main := by
  refine ⟨recEq, closedForm, ?_⟩
  let A := PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ))
  have aux : A - A*X^1 - A*X^2 + A*X^3 =
      X^1 + X^2 + X^3 - X^5 + X^8 + (3:ℕ) • X^9 := by
    ext n
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, A, coeff_mk]
    by_cases h : 9 < n
    · simp (disch := omega) only [if_pos, if_neg, nsmul_zero]
      linarith [recEq n h]
    have h1 := small 1 1 (by decide) (by decide)
    have h2 := small 2 2 (by decide) (by decide)
    have h3 := small 3 4 (by decide) (by decide)
    have h4 := small 4 5 (by decide) (by decide)
    have h5 := small 5 6 (by decide) (by decide)
    have h6 := small 6 7 (by decide) (by decide)
    have h7 := small 7 8 (by decide) (by decide)
    have h8 := small 8 10 (by decide) (by decide)
    have h9 := small 9 14 (by decide) (by decide)
    interval_cases n <;> norm_num [h1,h2,h3,h4,h5,h6,h7,h8,h9]
  rw [nsmul_eq_mul] at aux
  push_cast at aux
  change A * ((1-X)^2*(1+X)) = _
  linear_combination aux
