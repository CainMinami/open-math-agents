import OMAReductions.R_oeis_a390549_R1_H1_R1_H1_R1
import Mathlib

open Finset

namespace ShiftedSigns

lemma shift (f : ℕ → ℝ) (hf : ∀ b, |f b| ≤ 1) {M : ℕ} (hm : 0 < M) (i : ℕ) :
    (∑ b ∈ Ico M (2*M), f b / b) ≤
      (∑ b ∈ Ico M (2*M), f (b+i) / b) + 2*i/M := by
  induction i with
  | zero => simp
  | succ i ih =>
    let g := fun b : ℕ => (1+f (b+i)) / b
    have ng (b : ℕ) : 0 ≤ 1+f (b+i) := by linarith [(abs_le.mp (hf (b+i))).1]
    have low : g M ≤ 2 / M :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hf (M+i))).2]) (by positivity)
    have hi : 0 ≤ g (2*M) := div_nonneg (ng _) (by positivity)
    have telescope : (∑ b ∈ Ico M (2*M), (g b - g (b+1))) = g M - g (2*M) := by
      rw [sum_sub_distrib]
      simp_rw [show ∀ b : ℕ, g (b+1) = g (1+b) by intro b; rw [add_comm]]
      rw [sum_Ico_add, ← sum_Ico_sub_bot _ (show M < 2*M+1 by omega),
        sum_Ico_succ_top (show M ≤ 2*M by omega)]
      ring
    have step : (∑ b ∈ Ico M (2*M), f (b+i) / b) -
        (∑ b ∈ Ico M (2*M), f (b+(i+1)) / b) ≤ 2 / M := by
      rw [← sum_sub_distrib]
      refine le_trans (b := ∑ b ∈ Ico M (2*M), (g b - g (b+1))) ?_ (by rw [telescope]; linarith)
      refine sum_le_sum fun b hb => ?_
      have bp : (0:ℝ) < b := by exact_mod_cast hm.trans_le (mem_Ico.mp hb).1
      have h : g (b+1) ≤ (1+f (b+(i+1))) / b := by
        unfold g
        rw [← show b+1+i=b+(i+1) by omega]
        apply div_le_div_of_nonneg_left (ng (b+1)) bp
        push_cast
        linarith
      change _ ≤ (1+f (b+i))/(b:ℝ) - g (b+1)
      rw [add_div] at h ⊢
      linarith
    push_cast
    rw [mul_add, add_div]
    linarith

lemma mass {M : ℕ} (hm : 0 < M) : (∑ b ∈ Ico M (2*M), (1:ℝ) / b) ≤ 1 := by
  have h := sum_le_card_nsmul (Ico M (2*M)) (fun b => (1:ℝ)/b) (1/M)
    (fun b hb => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.mp hb).1))
  rw [nsmul_eq_mul, Nat.card_Ico, show 2*M-M=M by omega] at h
  exact h.trans_eq (by field_simp)

lemma moment (f : ℕ → ℝ) (hf : ∀ b, |f b| ≤ 1) {M h : ℕ} (hm : 0 < M)
    (hh : 0 < h) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ i ∈ range h, ∀ j ∈ range h, i ≠ j →
      (∑ b ∈ Ico M (2*M), f (b+i) * f (b+j) / b) ≤ C / h) :
    (∑ b ∈ Ico M (2*M), (∑ i ∈ range h, f (b+i))^2 / b) ≤ h * (1+C) := by
  let T := fun i j : ℕ => ∑ b ∈ Ico M (2*M), f (b+i) * f (b+j) / b
  have diag (i : ℕ) : T i i ≤ 1 := by
    refine le_trans (sum_le_sum fun b _ => ?_) (mass hm)
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [(abs_le.mp (hf (b+i))).1,(abs_le.mp (hf (b+i))).2]
  have row (i : ℕ) (hi : i ∈ range h) : (∑ j ∈ range h, T i j) ≤ 1+C := by
    calc
      _ ≤ ∑ j ∈ range h, ((if i = j then 1 else 0) + C/h) := by
        refine sum_le_sum fun j hj => ?_
        by_cases e : i = j
        · subst j
          simp only [if_true]
          exact (diag i).trans (le_add_of_nonneg_right (by positivity))
        · simpa only [if_neg e,zero_add] using bound i hi j hj e
      _ = 1+C := by
        rw [sum_add_distrib, sum_ite_eq, if_pos hi,sum_const,card_range,nsmul_eq_mul]
        field_simp
  have he : (∑ b ∈ Ico M (2*M), (∑ i ∈ range h, f (b+i))^2 / b) =
      ∑ i ∈ range h, ∑ j ∈ range h, T i j := by
    simp_rw [sq,sum_mul_sum,sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_comm
  rw [he]
  exact (sum_le_card_nsmul _ _ _ row).trans_eq (by rw [card_range,nsmul_eq_mul])

end ShiftedSigns

theorem OMA.solution : OMA.R_oeis_a390549_R1_H1_R1_H1_R1.H1 := by
  intro f hf M h hm hh s C hs he hc bound
  let I := Ico M (2*M)
  let z := fun b : ℕ => ∑ i ∈ range h, f (b+i)
  let A := ∑ b ∈ I, f b / b
  have lifted : (h:ℝ)*(A - 2*h/M) ≤ ∑ b ∈ I, z b / b := by
    have one (i : ℕ) (hi : i ∈ range h) :
        A - 2*h/M ≤ ∑ b ∈ I, f (b+i) / b := by
      have e : 2*(i:ℝ)/M ≤ 2*(h:ℝ)/M := by
        gcongr
        exact (mem_range.mp hi).le
      have v : A ≤ (∑ b ∈ I, f (b+i) / b) + 2*i/M := ShiftedSigns.shift f hf hm i
      linarith
    have tot := sum_le_sum one
    rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at tot
    simpa only [z,sum_div] using tot
  have upper : 2*s * (∑ b ∈ I, z b / b) ≤
      (∑ b ∈ I, z b ^ 2 / b) + h * (∑ b ∈ I, (1:ℝ)/b) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun b hb => ?_
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (z b - s)]) (by positivity)
  have mom : (∑ b ∈ I, z b ^ 2 / b) ≤ h * (1+C) :=
    ShiftedSigns.moment f hf hm hh hc bound
  have l := (mul_le_mul_of_nonneg_left lifted (show 0 ≤ 2*s by positivity)).trans upper
  have w : (h:ℝ) * (∑ b ∈ I, (1:ℝ)/b) ≤ h*1 :=
    mul_le_mul_of_nonneg_left (ShiftedSigns.mass hm) (by positivity)
  have e : s*(A - 2*h/M) ≤ C+2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(h:ℝ) by positivity)
    linarith [show 0 ≤ (h:ℝ)*(C+2) by positivity]
  exact sub_le_iff_le_add.mp ((le_div_iff₀ hs).mpr (by rw [mul_comm]; exact e))
