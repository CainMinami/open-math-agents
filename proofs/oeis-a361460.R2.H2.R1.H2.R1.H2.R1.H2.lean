import OMAReductions.R_oeis_a361460_R2_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset Real

namespace PrimeWindow

lemma card_le (p : ℕ) :
    (p^4 : ℕ).primeCounting ≤ ((Ioo (p^3) (p^4)).filter Nat.Prime).card + p^3 + 2 := by
  let P := (Ioo (p^3) (p^4)).filter Nat.Prime
  have incl : (p^4 : ℕ).primesLE ⊆ P ∪ range (p^3+1) ∪ {p^4} := by
    intro q h
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp h
    simp only [P,mem_union,mem_filter,mem_Ioo,mem_range,mem_singleton,h₂,and_true]
    omega
  have h := (card_le_card incl).trans (card_union_le _ _)
  have h' := card_union_le P (range (p^3+1))
  rw [card_range] at h'
  rw [Nat.primesLE_card_eq_primeCounting,card_singleton] at h
  change _ ≤ P.card + _ + _
  omega

lemma explicit_bound (x a b : ℝ) (hx : 600 < x) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hab : a ≤ b+x^3+2)
    (hπ : x^4*log 2-log (x^4+1) ≤ a*log (x^4)) :
    x^7 < 16*b^2 := by
  let s := √x
  have hx₀ : 0 < x := by linarith
  have hs : 0 ≤ s := sqrt_nonneg _
  have hs₂ : s^2 = x := sq_sqrt hx₀.le
  have hs₀ : 24 ≤ s := by nlinarith
  have hs₁ : 24*s ≤ x := by nlinarith
  have hx₃ : 2 ≤ x^3 := by
    have := pow_le_pow_left₀ (by norm_num) hx.le 3
    linarith
  have hx₄ : 100*x ≤ x^4 := by
    have := pow_le_pow_left₀ (by norm_num) hx.le 3
    linarith [mul_le_mul_of_nonneg_left this hx₀.le]
  have hl : log x ≤ s/3 := by
    have hl := log_le_sub_one_of_pos (show 0 < s/16 by linarith)
    rw [log_div (by linarith) (by norm_num),show (16:ℝ) = 2^4 by norm_num,log_pow] at hl
    have he : log s = log x / 2 := log_sqrt hx₀.le
    norm_num at hl
    linarith [log_two_lt_d9]
  have hu : log (x^4+1) ≤ x^4/10 := by
    have hh := log_le_log (by positivity : 0 < x^4+1) (show x^4+1 ≤ 2*x^4 by linarith)
    rw [log_mul (by norm_num) (by positivity), log_pow] at hh
    norm_num at hh
    linarith [log_two_lt_d9]
  rw [log_pow] at hπ
  norm_num at hπ
  have h₁ := mul_le_mul_of_nonneg_left (show 3/5 ≤ log 2 by linarith [log_two_gt_d9])
    (show 0 ≤ x^4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hl ha
  have h₃ := mul_le_mul_of_nonneg_right hab hs
  have h₄ := mul_le_mul_of_nonneg_right hx₃ hs
  have h₅ := mul_le_mul_of_nonneg_right hs₁ (show 0 ≤ x^3 by positivity)
  have he : x^4 < 4*b*s := by linarith only [hπ,hu,h₁,h₂,h₃,h₄,h₅,hx₀,hx₄]
  have h := pow_lt_pow_left₀ he (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,hs₂] at h
  apply lt_of_mul_lt_mul_right _ hx₀.le
  linarith only [h]

end PrimeWindow

theorem OMA.solution : OMA.R_oeis_a361460_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro p hp P
  have h : 1 < ((p^4 : ℕ):ℝ) := by
    exact_mod_cast one_lt_pow₀ (by omega : 1 < p) (by decide : 4 ≠ 0)
  have hπ := (div_le_iff₀ (log_pos h)).mp (Chebyshev.pi_ge (p^4))
  push_cast at hπ
  have hb : ((p^4 : ℕ).primeCounting : ℝ) ≤ P.card + (p:ℝ)^3+2 := by
    exact_mod_cast PrimeWindow.card_le p
  exact_mod_cast PrimeWindow.explicit_bound p (p^4 : ℕ).primeCounting P.card
    (by exact_mod_cast hp) (by positivity) (by positivity) hb hπ

