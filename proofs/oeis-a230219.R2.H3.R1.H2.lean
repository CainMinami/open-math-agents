import OMAReductions.R_oeis_a230219_R2_H3_R1
import Mathlib

open Finset ZMod

private theorem sum_eq_of_cast {p q r T M : ℕ} (hm : 2 * T < M)
    (hp : p ≤ T) (hq : q ≤ T) (hr : r ≤ T)
    (h : (p : ZMod M) + q + r = T) : p + q + r = T := by
  have hmod : (p + q + r) % M = T % M :=
    (ZMod.natCast_eq_natCast_iff' (p + q + r) T M).mp (by push_cast; exact h)
  have hT : T < M := by omega
  rw [Nat.mod_eq_of_lt hT] at hmod
  by_cases hsum : p + q + r < M
  · rwa [Nat.mod_eq_of_lt hsum] at hmod
  · have hrebuild := Nat.mod_add_div (p + q + r) M
    rw [hmod] at hrebuild
    have hdiv : 1 ≤ (p + q + r) / M := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
    have hbound := Nat.mul_le_mul_left M hdiv
    omega

theorem OMA.solution : OMA.R_oeis_a230219_R2_H3_R1.H2 := by
  intro M inst T A B hm hA hB
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hc (r : ℕ) (hr : r ∈ B) :
      ((p + q + r : ℕ) : ZMod M) = (T : ZMod M) ↔ p + q + r = T := by
    constructor
    · intro h
      exact sum_eq_of_cast hm (hA p hp) (hA q hq) (hB r hr) (by simpa only [Nat.cast_add] using h)
    · intro h
      rw [h]
  by_cases h : p + q ≤ T
  · trans ∑ r ∈ B, if T - (p + q) = r then (M : ℂ) else 0
    · apply Finset.sum_congr rfl
      intro r hr
      simp only [hc r hr, show p + q + r = T ↔ T - (p + q) = r by omega]
    · rw [Finset.sum_ite_eq]
      simp [h]
  · rw [if_neg (by simp [h]), mul_zero]
    apply Finset.sum_eq_zero
    intro r hr
    exact if_neg (fun he => h (le_trans (Nat.le_add_right _ r) ((hc r hr).mp he).le))
