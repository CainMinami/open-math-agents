import OMAStatements.S_oeis_a301877_c2

open PowerSeries OMA.S_oeis_a301877_c2

private lemma startBlock (k : ℕ) : first (k+2) = 1 + N (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold first at *
    rw [Finset.sum_Ico_succ_top (show 1 ≤ k+2 by omega), ← add_assoc, ih]
    have hs : OMA.S_oeis_a301877_c2.size (k+2) = N k := by
      simp [OMA.S_oeis_a301877_c2.size]
    rw [hs, show N (k+1+2) = N (k+2) + N k from N.eq_4 k, add_assoc]

private lemma blockSum (b m : ℕ) :
    2 * (∑ j ∈ Finset.range m, (b + j) : ℕ) = (2*b+m-1)*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, ← Nat.add_assoc (2*b) m 1, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ m => rw [← Nat.add_assoc (2*b) m 1, Nat.add_sub_cancel]; ring

private lemma twice (k : ℕ) :
    2 * (a (k+2) : ℤ) = (2 * (N (k+2) : ℤ) + N k + 1) * N k := by
  norm_cast
  unfold a
  rw [blockSum, startBlock]
  have hs : OMA.S_oeis_a301877_c2.size (k+2) = N k := by
    simp [OMA.S_oeis_a301877_c2.size]
  rw [hs, show 2*(1+N (k+2))+N k-1 = 2*N (k+2)+N k+1 by omega]

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a301877_c2.main := by
  suffices h : ∀ n : ℕ, 10 < n →
      (a n : ℤ) = 2 * a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) -
        3 * a (n - 5) - 3 * a (n - 6) + a (n - 8) + a (n - 9) by
    refine ⟨?_, h⟩
    let F := mk (fun n => if n = 0 then 0 else (a n : ℤ))
    change F * _ = _
    have expand (P : PowerSeries ℤ) :
        P * ((1 + X ^ 2 - X ^ 3) * (1 - X - X ^ 3) * (1 - X - 2 * X ^ 2 - X ^ 3)) =
        P - P*X^1 - P*X^1 - P*X^3 - P*X^3 - P*X^3 +
        P*X^4 + P*X^4 + P*X^4 + P*X^5 + P*X^5 + P*X^5 +
        P*X^6 + P*X^6 + P*X^6 - P*X^8 - P*X^9 := by ring
    have num : (X * (1 - X) * (1 + X - 5 * X ^ 3 - 5 * X ^ 4 - 3 * X ^ 5 + X ^ 6 + 2 * X ^ 7 + X ^ 8) : PowerSeries ℤ) =
        X^1 - X^3 - X^4 - X^4 - X^4 - X^4 - X^4 + X^6 + X^6 +
        X^7 + X^7 + X^7 + X^7 + X^8 - X^9 - X^10 := by ring
    rw [expand, num]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
    by_cases hn : n ≤ 10
    · interval_cases n <;> decide
    · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 3 ≤ n by omega),
        if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
        if_pos (show 6 ≤ n by omega), if_pos (show 8 ≤ n by omega),
        if_pos (show 9 ≤ n by omega)]
      simp (disch := omega) only [if_neg]
      linarith only [h n (by omega)]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 11 ≤ n by omega)
  rw [Nat.add_comm 11 k]
  rw [show k+11-1 = k+10 by omega,
      show k+11-3 = k+8 by omega,
      show k+11-4 = k+7 by omega,
      show k+11-5 = k+6 by omega,
      show k+11-6 = k+5 by omega,
      show k+11-8 = k+3 by omega,
      show k+11-9 = k+2 by omega]
  have e := twice k
  have f := twice (k+1)
  have g := twice (k+3)
  have i := twice (k+4)
  have j := twice (k+5)
  have l := twice (k+6)
  have m := twice (k+8)
  have p := twice (k+9)
  norm_num only [Nat.add_assoc] at e f g i j l m p
  simp only [N, Nat.cast_add] at e f g i j l m p
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination p - 2*m - 3*l + 3*j + 3*i + 3*g - f - e
