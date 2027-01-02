import OMAStatements.S_mse_2944333_c2
import Mathlib

namespace V3mse2944333
open OMA.S_mse_2944333_c2 Finset

theorem const_two (k : ℕ) (hk : 0 < k) : x k (fun _ => 2) = 1 := by
  have hs : ∀ n, s (fun _ => 2) n = 2 * n := by
    intro n; simp [s, mul_comm]
  have hg := geom_sum₂_mul (4 : ℚ) 3 k
  have h4 : ∀ n : ℕ, (2 : ℚ) ^ (2 * n) = 4 ^ n := by
    intro n; rw [pow_mul]; norm_num
  have hne : (4 : ℚ) ^ k - 3 ^ k ≠ 0 := by
    have : (3 : ℚ) ^ k < 4 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) hk.ne'
    linarith
  unfold x
  simp only [hs, h4]
  rw [div_eq_one_iff_eq hne]
  linarith

/-- clear the denominator -/
theorem clear {N D : ℚ} {m : ℕ} (hN : 0 < N) (hm : 0 < m) (h : N / D = m) : 0 < D ∧ N = m * D := by
  have hD : D ≠ 0 := by
    intro h0; rw [h0, div_zero] at h; have : (0 : ℚ) < m := by exact_mod_cast hm
    linarith
  have hE : N = m * D := by rw [← h]; field_simp
  refine ⟨?_, hE⟩
  have : (0 : ℚ) < m := by exact_mod_cast hm
  by_contra hc; push Not at hc
  have : (m : ℚ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos this.le hc
  linarith

theorem two_le_pow {t : ℕ} (ht : 1 ≤ t) : 2 ≤ 2 ^ t := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht

theorem lt_of_pow {n : ℕ} {t : ℕ} (h : 2 ^ n < 2 ^ t) : n < t :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 h

theorem case1 (e : ℕ → ℕ) (he : ∀ i < 1, 1 ≤ e i) (m : ℕ) (hm : 0 < m) (hx : x 1 e = m) :
    m = 1 ∧ ∀ i < 1, e i = 2 := by
  have ha := he 0 (by norm_num)
  simp [x, s] at hx
  obtain ⟨hD, hE⟩ := clear (N := 1) (by norm_num) hm (by simpa using hx)
  have hP : ((2 ^ e 0 : ℕ) : ℚ) = (2 : ℚ) ^ e 0 := by push_cast; ring
  rw [← hP] at hD hE
  have hD' : 3 < 2 ^ e 0 := by exact_mod_cast (by linarith : (3 : ℚ) < ((2 ^ e 0 : ℕ) : ℚ))
  have hE' : 1 = m * (2 ^ e 0 - 3 : ℤ) := by exact_mod_cast hE
  have hb : 2 ^ e 0 < 2 ^ 3 := by nlinarith
  have := lt_of_pow hb
  refine ⟨?_, ?_⟩
  · interval_cases h : e 0 <;> (try norm_num at hD' hE' ⊢) <;> (try omega)
  · intro i hi; interval_cases i; interval_cases h : e 0 <;> (try norm_num at hD' hE' ⊢) <;> (try omega)

theorem case2 (e : ℕ → ℕ) (he : ∀ i < 2, 1 ≤ e i) (m : ℕ) (hm : 0 < m) (hx : x 2 e = m) :
    m = 1 ∧ ∀ i < 2, e i = 2 := by
  have ha := he 0 (by norm_num)
  have hb := he 1 (by norm_num)
  simp [x, s, Finset.sum_range_succ] at hx
  obtain ⟨hD, hE⟩ := clear (N := 3 + 2 ^ e 0) (by positivity) hm (by simpa using hx)
  have hP : ((2 ^ e 0 : ℕ) : ℚ) = (2 : ℚ) ^ e 0 := by push_cast; ring
  have hQ : ((2 ^ (e 0 + e 1) : ℕ) : ℚ) = (2 : ℚ) ^ (e 0 + e 1) := by push_cast; ring
  rw [← hP, ← hQ] at hE; rw [← hQ] at hD
  have hD' : 9 < 2 ^ (e 0 + e 1) := by exact_mod_cast (by linarith : (9 : ℚ) < ((2 ^ (e 0 + e 1) : ℕ) : ℚ))
  have hE' : 3 + (2 ^ e 0 : ℤ) = m * (2 ^ (e 0 + e 1) - 9 : ℤ) := by exact_mod_cast hE
  have hQP : 2 * 2 ^ e 0 ≤ 2 ^ (e 0 + e 1) := by
    rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (two_le_pow hb)
  have hQP' : (2 * 2 ^ e 0 : ℤ) ≤ 2 ^ (e 0 + e 1) := by exact_mod_cast hQP
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hbd : 2 ^ (e 0 + e 1) < 2 ^ 5 := by
    have : (2 ^ (e 0 + e 1) : ℤ) < 2 ^ 5 := by nlinarith
    exact_mod_cast this
  have h5 := lt_of_pow hbd
  have ha' : e 0 ≤ 3 := by omega
  have hb' : e 1 ≤ 3 := by omega
  have key : m = 1 ∧ e 0 = 2 ∧ e 1 = 2 := by
    interval_cases h0 : e 0 <;> interval_cases h1 : e 1 <;> (try norm_num at hD' hE' h5 ⊢) <;> (try omega)
  refine ⟨key.1, ?_⟩
  intro i hi; interval_cases i
  · exact key.2.1
  · exact key.2.2

theorem case3 (e : ℕ → ℕ) (he : ∀ i < 3, 1 ≤ e i) (m : ℕ) (hm : 0 < m) (hx : x 3 e = m) :
    m = 1 ∧ ∀ i < 3, e i = 2 := by
  have ha := he 0 (by norm_num)
  have hb := he 1 (by norm_num)
  have hc := he 2 (by norm_num)
  simp [x, s, Finset.sum_range_succ] at hx
  obtain ⟨hD, hE⟩ := clear (N := 3 ^ 2 + 2 ^ e 0 * 3 + 2 ^ (e 0 + e 1)) (by positivity) hm hx
  have hP : ((2 ^ e 0 : ℕ) : ℚ) = (2 : ℚ) ^ e 0 := by push_cast; ring
  have hQ : ((2 ^ (e 0 + e 1) : ℕ) : ℚ) = (2 : ℚ) ^ (e 0 + e 1) := by push_cast; ring
  have hR : ((2 ^ (e 0 + e 1 + e 2) : ℕ) : ℚ) = (2 : ℚ) ^ (e 0 + e 1 + e 2) := by push_cast; ring
  rw [← hP, ← hQ, ← hR] at hE; rw [← hR] at hD
  set P := 2 ^ e 0 with hPdef
  set Q := 2 ^ (e 0 + e 1) with hQdef
  set R := 2 ^ (e 0 + e 1 + e 2) with hRdef
  have hD' : 27 < R := by exact_mod_cast (by linarith : (27 : ℚ) < ((R : ℕ) : ℚ))
  have hE' : 9 + (P : ℤ) * 3 + Q = m * ((R : ℤ) - 27) := by exact_mod_cast hE
  have two_le : ∀ t : ℕ, 1 ≤ t → 2 ≤ 2 ^ t := fun t ht => two_le_pow ht
  have hP2 : 2 ≤ P := two_le _ ha
  have hQP : 2 * P ≤ Q := by
    rw [hQdef, pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (two_le _ hb)
  have hRQ : 2 * Q ≤ R := by
    rw [hRdef, pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (two_le _ hc)
  have hQP' : (2 * P : ℤ) ≤ Q := by exact_mod_cast hQP
  have hRQ' : (2 * Q : ℤ) ≤ R := by exact_mod_cast hRQ
  have hR128 : R < 2 ^ 7 := by
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have hm1 : m = 1 := by omega
      subst hm1
      have hR' : R = 36 + 3 * P + Q := by
        have : (R : ℤ) = 36 + 3 * P + Q := by push_cast at hE'; linarith
        exact_mod_cast this
      have ha2 : e 0 ≤ 2 := by
        by_contra h3; push Not at h3
        have d1 : 8 ∣ P := by rw [hPdef]; exact (pow_dvd_pow 2 h3 : 2 ^ 3 ∣ 2 ^ e 0)
        have d2 : 8 ∣ Q := by rw [hQdef]; exact (pow_dvd_pow 2 (by omega) : 2 ^ 3 ∣ 2 ^ (e 0 + e 1))
        have d3 : 8 ∣ R := by rw [hRdef]; exact (pow_dvd_pow 2 (by omega) : 2 ^ 3 ∣ 2 ^ (e 0 + e 1 + e 2))
        omega
      have hP4 : P ≤ 4 := by
        rw [hPdef]; calc 2 ^ e 0 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) ha2
          _ = 4 := by norm_num
      have hab : e 0 + e 1 ≤ 5 := by
        by_contra h6; push Not at h6
        have d2 : 64 ∣ Q := by rw [hQdef]; exact (pow_dvd_pow 2 (by omega) : 2 ^ 6 ∣ 2 ^ (e 0 + e 1))
        have d3 : 64 ∣ R := by rw [hRdef]; exact (pow_dvd_pow 2 (by omega) : 2 ^ 6 ∣ 2 ^ (e 0 + e 1 + e 2))
        omega
      have hQ32 : Q ≤ 32 := by
        rw [hQdef]; calc 2 ^ (e 0 + e 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hab
          _ = 32 := by norm_num
      omega
    · have hm2 : (2 : ℤ) ≤ m := by exact_mod_cast h2
      have hRpos : (0 : ℤ) < R - 27 := by
        have : (27 : ℤ) < R := by exact_mod_cast hD'
        linarith
      have : (R : ℤ) < 2 ^ 7 := by nlinarith
      exact_mod_cast this
  have h7 := lt_of_pow hR128
  have ha' : e 0 ≤ 4 := by omega
  have hb' : e 1 ≤ 4 := by omega
  have hc' : e 2 ≤ 4 := by omega
  have key : m = 1 ∧ e 0 = 2 ∧ e 1 = 2 ∧ e 2 = 2 := by
    rw [hPdef, hQdef, hRdef] at hE'
    rw [hRdef] at hD'
    interval_cases h0 : e 0 <;> interval_cases h1 : e 1 <;> interval_cases h2 : e 2 <;>
      (try norm_num at hD' hE' h7 ⊢) <;> (try omega)
  refine ⟨key.1, ?_⟩
  intro i hi; interval_cases i
  · exact key.2.1
  · exact key.2.2.1
  · exact key.2.2.2

end V3mse2944333

theorem OMA.solution : type_of% @OMA.S_mse_2944333_c2.main := by
  refine ⟨V3mse2944333.const_two, ?_⟩
  intro k hk1 hk3 e he m hm hx
  interval_cases k
  · exact V3mse2944333.case1 e he m hm hx
  · exact V3mse2944333.case2 e he m hm hx
  · exact V3mse2944333.case3 e he m hm hx
