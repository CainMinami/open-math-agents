import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R4
import Mathlib

/-
Proof of `LebesgueNagell.lebesgue_nagell.R4.H2`:
1. Infinite 2-adic Lifting-the-Exponent size obstruction: for every odd prime `p`,
   `y ^ p + 1 = (y + 1) * (odd)`, so `2 ^ k ∣ (x ^ 2 - 1)` forces `2 ^ k ∣ (y + 1)`,
   yielding `(2 ^ k - 1) ^ 3 ≤ y ^ 3 ≤ y ^ p = x ^ 2 - 2`, excluding all `x` with
   `x ^ 2 ≤ (2 ^ k - 1) ^ 3 + 1` (including every Fermat/Mersenne `x = ±(2 ^ a ± 1)`).
2. Complete small-`|x|` exhaustion (`|x| ≤ 1000`) across all odd primes `p`:
   `7 ^ p ≤ 999998` forces `p ∈ {3, 5, 7}`, leaving only 6 residue candidates mod 24,
   each ruled out by exact consecutive-square sandwiches.
-/

open OMA.R_LebesgueNagell_lebesgue_nagell_R4

private lemma not_sq_between {n k : ℤ} (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2)
    (hk : 0 ≤ k) : ∀ x : ℤ, x ^ 2 ≠ n := by
  intro x hx
  have habs_sq : |x| ^ 2 = n := by rw [sq_abs]; exact hx
  by_cases hle : |x| ≤ k
  · have : |x| ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hle 2
    linarith
  · have hge : k + 1 ≤ |x| := by omega
    have : (k + 1) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (by omega) hge 2
    linarith

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R4.H2 := by
  intro p hp hodd x y heq hy7 hcases
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hodd
  obtain ⟨hy8, _⟩ := y_mod_eight hp hodd heq
  rcases hcases with ⟨k, hk2, h2k, hxle⟩ | hx1000
  · -- Case 1: Infinite 2-adic LTE size obstruction
    set S : ℤ := ∑ i ∈ Finset.range p, y ^ i * (-1 : ℤ) ^ (p - 1 - i)
    have hfac : x ^ 2 - 1 = (y + 1) * S := by
      have h1 := geom_sum₂_mul y (-1 : ℤ) p
      have hneg : (-1 : ℤ) ^ p = -1 := hodd.neg_one_pow
      linear_combination heq - h1 + hneg
    have hS_odd : S % 2 = 1 := by
      have hcast : (S : ZMod 2) = 1 := by
        dsimp only [S]
        push_cast
        have hyz : (y : ZMod 2) = 1 := by
          rw [← Int.emod_add_mul_ediv y 2, show y % 2 = 1 by omega]
          push_cast
          have h2z : (2 : ZMod 2) = 0 := by decide
          simp [h2z]
        have hneg1 : (-1 : ZMod 2) = 1 := by decide
        simp only [hyz, hneg1, one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hp2 : (p : ZMod 2) = 1 := by
          rcases hodd with ⟨m, rfl⟩
          push_cast
          have h2z : (2 : ZMod 2) = 0 := by decide
          simp [h2z]
        exact hp2
      have hd : (2 : ℤ) ∣ (S - 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd (S - 1) 2).mp (by push_cast; rw [hcast, sub_self])
      omega
    have hcop : IsCoprime ((2 : ℤ) ^ k) S := by
      apply IsCoprime.pow_left
      refine ⟨-(S / 2), 1, ?_⟩
      have := Int.mul_ediv_add_emod S 2
      linarith
    rw [hfac] at h2k
    have hdvd_y1 : ((2 : ℤ) ^ k) ∣ (y + 1) := hcop.dvd_of_dvd_mul_right h2k
    have h2k_le : (2 : ℤ) ^ k ≤ y + 1 := Int.le_of_dvd (by omega) hdvd_y1
    have hlow_nn : 0 ≤ (2 : ℤ) ^ k - 1 := by
      have : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
      omega
    have hcube : ((2 : ℤ) ^ k - 1) ^ 3 ≤ y ^ 3 :=
      pow_le_pow_left₀ hlow_nn (by omega) 3
    have hyp_ge : y ^ 3 ≤ y ^ p := pow_le_pow_right₀ (by omega) hp3
    linarith
  · -- Case 2: Exhaustion of |x| ≤ 1000 for all odd primes p
    have hxsq : x ^ 2 ≤ 1000000 := by
      have := pow_le_pow_left₀ (abs_nonneg x) hx1000 2
      rw [sq_abs] at this
      linarith
    have hyp_le : y ^ p ≤ 999998 := by omega
    have hp_lt8 : p < 8 := by
      by_contra hge
      push Not at hge
      have h78 : (7 : ℤ) ^ 8 ≤ y ^ p :=
        le_trans (pow_le_pow_right₀ (by norm_num) hge) (pow_le_pow_left₀ (by norm_num) hy7 p)
      norm_num at h78
      omega
    have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 := by
      have hp2 := hp.two_le
      rcases hodd with ⟨m, rfl⟩
      have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    obtain ⟨h9a, h9b, _, _⟩ := y_mod_nine_constraints hp hodd heq
    rcases hp_cases with rfl | rfl | rfl
    · -- p = 3: y^3 ≤ 999998 -> y ≤ 99, y % 8 = 7, y % 3 = 2 -> y ∈ {23, 47, 71, 95}
      have hy_le99 : y ≤ 99 := by
        by_contra hgt
        push Not at hgt
        have : (100 : ℤ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) (by omega) 3
        norm_num at this
        omega
      have hy3 : y % 3 = 2 := h9b rfl
      have hy_cases : y = 23 ∨ y = 47 ∨ y = 71 ∨ y = 95 := by omega
      rcases hy_cases with rfl | rfl | rfl | rfl
      · exact not_sq_between (n := 23 ^ 3 + 2) (k := 110) (by norm_num) (by norm_num) (by norm_num) x (by linarith)
      · exact not_sq_between (n := 47 ^ 3 + 2) (k := 322) (by norm_num) (by norm_num) (by norm_num) x (by linarith)
      · exact not_sq_between (n := 71 ^ 3 + 2) (k := 598) (by norm_num) (by norm_num) (by norm_num) x (by linarith)
      · exact not_sq_between (n := 95 ^ 3 + 2) (k := 925) (by norm_num) (by norm_num) (by norm_num) x (by linarith)
    · -- p = 5: y^5 ≤ 999998 -> y ≤ 15, y % 8 = 7, y % 9 ≠ 6 -> y = 7
      have hy_le15 : y ≤ 15 := by
        by_contra hgt
        push Not at hgt
        have : (16 : ℤ) ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by norm_num) (by omega) 5
        norm_num at this
        omega
      have hy7_eq : y = 7 := by omega
      subst hy7_eq
      exact not_sq_between (n := 7 ^ 5 + 2) (k := 129) (by norm_num) (by norm_num) (by norm_num) x (by linarith)
    · -- p = 7: y^7 ≤ 999998 -> y ≤ 7 -> y = 7
      have hy_le7 : y ≤ 7 := by
        by_contra hgt
        push Not at hgt
        have : (8 : ℤ) ^ 7 ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) (by omega) 7
        norm_num at this
        omega
      have hy7_eq : y = 7 := by omega
      subst hy7_eq
      exact not_sq_between (n := 7 ^ 7 + 2) (k := 907) (by norm_num) (by norm_num) (by norm_num) x (by linarith)
