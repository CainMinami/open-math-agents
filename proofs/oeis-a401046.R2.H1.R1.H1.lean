import OMAReductions.R_oeis_a401046_R2_H1_R1
import Mathlib

open Finset ArithmeticFunction

private theorem allowed {k : ℕ} (h : IsPrimePow (2*k^2 + 8*k + 5)) :
    ¬ 3 ∣ k+2 := by
  obtain ⟨p,e,hp,he,eq⟩ := (isPrimePow_nat_iff _).mp h
  rintro ⟨t,ht⟩
  have rel : p^e + 3 = 18 * t^2 := by
    rw [eq, show 2*k^2+8*k+5+3 = 2*(k+2)^2 by ring, ht]
    ring
  have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^e by omega)
  have pp : p = 3 := ((Nat.dvd_prime hp).mp h3).resolve_left (by decide) |>.symm
  subst p
  have lo : 2 ≤ e := by
    by_contra! le
    rw [show e = 1 by omega, pow_one] at eq
    omega
  have nine : 9 ∣ 3^e := pow_dvd_pow 3 lo
  omega

private theorem log_upper {X t : ℕ} (hx : 2 ≤ X) (ht : 0 < t) (le : t ≤ (4*X^2)^3) :
    vonMangoldt t ≤ 12 * Real.log X := by
  have b : 4*X^2 ≤ X^4 := by
    have sq : 4 ≤ X^2 := Nat.pow_le_pow_left hx 2
    calc
      _ ≤ X^2 * X^2 := Nat.mul_le_mul_right _ sq
      _ = _ := by ring
  have lim : t ≤ X^12 := le.trans (by rw [show 12 = 4*3 by decide, pow_mul]; gcongr)
  have lg := Real.log_le_log (by positivity : 0 < (t:ℝ))
    (show (t:ℝ) ≤ (X:ℝ)^12 by exact_mod_cast lim)
  rw [Real.log_pow] at lg
  norm_num at lg
  exact vonMangoldt_le_log.trans lg

theorem OMA.solution : OMA.R_oeis_a401046_R2_H1_R1.H1 := by
  classical
  intro X hX
  let w (k : ℕ) := vonMangoldt (2*k^2 + 8*k + 5) * vonMangoldt (2*k^2 + 8*k + 11)
  let I := Ico (X^3) (2*X^3)
  let A := I.filter fun k => w k ≠ 0
  refine ⟨A, ?_, ?_⟩
  · change I.sum w ≤ _
    have he : A.sum w = I.sum w := sum_filter_ne_zero I
    rw [← he, ← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro k hk
    have hi := (mem_Ico.mp (mem_filter.mp hk).1).2
    have one : 1 ≤ X^3 := Nat.one_le_pow _ _ (by omega)
    have sq : k^2 ≤ (2*X^3)^2 := by gcongr
    have mx : 2*k^2+8*k+11 ≤ (4*X^2)^3 := by
      nlinarith [Nat.mul_le_mul_left (X^3) one]
    unfold w
    rw [pow_two (12 * Real.log X)]
    exact mul_le_mul (log_upper hX (by omega) (by omega)) (log_upper hX (by omega) mx)
      vonMangoldt_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
  · intro k hk
    obtain ⟨hi, hw⟩ := mem_filter.mp hk
    obtain ⟨lo, lt⟩ := mem_Ico.mp hi
    unfold w at hw
    have f := vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul hw)
    have g := vonMangoldt_ne_zero_iff.mp (right_ne_zero_of_mul hw)
    refine ⟨lo, lt, allowed f, fun i => ?_⟩
    have pp : IsPrimePow (2*k^2 + 8*k + 5 + 6*i.val) := by
      fin_cases i
      · exact f
      · change IsPrimePow (2*k^2+8*k+5+6*1)
        rw [show 2*k^2+8*k+5+6*1 = 2*k^2+8*k+11 by ring]
        exact g
    obtain ⟨p,e,hp,he,eq⟩ := (isPrimePow_nat_iff _).mp pp
    exact ⟨p,e,hp,he,eq.symm⟩
