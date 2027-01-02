import OMAStatements.S_oeis_a145647_c2
open PowerSeries OMA.S_oeis_a145647_c2

private lemma shift (p : PowerSeries ℚ) (n k : ℕ) (h : k ≤ n) :
    coeff n (p * X^k) = coeff (n-k) p := by
  simpa only [Nat.sub_add_cancel h] using coeff_mul_X_pow p k (n-k)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a145647_c2.main) := by
  rintro ⟨c,w,_,hr,_,_,_,_,_,_,_,_,_,h10,h11,h12,h13,g13,h⟩
  have target : gap w 14 = 26426 ∧ gap w 15 = 28249 := by
    rcases h with gf | closed | recu
    · change series w * ((1 - X)^2 * (1 + X^2)) =
        X * (2734 - 912*X + 2735*X^2 - 912*X^3) at gf
      let s := series w
      have e : s - (s+s)*X^1 + (s+s)*X^2 - (s+s)*X^3 + s*X^4 =
          C (2734 : ℚ)*X^1 - C (912 : ℚ)*X^2 + C (2735 : ℚ)*X^3 - C (912 : ℚ)*X^4 := by
        simp only [map_ofNat, s]
        linear_combination gf
      have step (n : ℕ) (hn : 4 < n) :
          gap w n - (gap w (n-1) + gap w (n-1)) +
          (gap w (n-2) + gap w (n-2)) - (gap w (n-3) + gap w (n-3)) +
          gap w (n-4) = 0 := by
        have a := congrArg (coeff n) e
        simp only [map_sub, map_add, shift _ n 1 (by omega), shift _ n 2 (by omega),
          shift _ n 3 (by omega), shift _ n 4 (by omega), coeff_C, s, series, coeff_mk] at a
        simp [show n ≠ 0 by omega, show n-1 ≠ 0 by omega, show n-2 ≠ 0 by omega,
          show n-3 ≠ 0 by omega, show n-4 ≠ 0 by omega] at a
        exact_mod_cast a
      have a := step 14 (by decide)
      have b := step 15 (by decide)
      norm_num [gap] at a b g13 ⊢
      omega
    · have a := closed 14 (by decide)
      have b := closed 15 (by decide)
      norm_num [neg_pow, show Complex.I ^ 14 = -1 by
        rw [show 14 = 2 * 7 by decide, pow_mul, Complex.I_sq]; norm_num,
        show Complex.I ^ 15 = -Complex.I by
          rw [show 15 = 2 * 7 + 1 by decide, pow_succ, pow_mul, Complex.I_sq]; norm_num] at a b
      constructor
      · apply Int.cast_injective (α := ℂ)
        rw [a] <;> norm_num
      · apply Int.cast_injective (α := ℂ)
        rw [b] <;> push_cast <;> ring
    · have a := recu 14 (by decide)
      have b := recu 15 (by decide)
      norm_num [gap] at a b g13 ⊢
      omega
  have hw : w 16 = 233283 := by
    norm_num [gap] at target g13
    omega
  have lo := (abs_le.mp (hr 10 (by decide))).2
  have hi := (abs_le.mp (hr 16 (by decide))).1
  norm_num [h10, hw] at lo hi
  linarith
