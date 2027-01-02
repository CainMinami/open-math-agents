import OMAStatements.S_arxiv_1803_00792_c2
import Mathlib

namespace Lane2KernelC2

open OMA.S_arxiv_1803_00792_c2

theorem first_eq (γ c : ℝ) (hγ : 0 < γ) (z : ℤ) :
    |(z : ℝ)| * kernel γ c z = c * |(z : ℝ)| ^ (-γ) := by
  by_cases hz : z = 0
  · subst hz
    simp [kernel, Real.zero_rpow (neg_ne_zero.2 hγ.ne')]
  · have hpos : 0 < |(z : ℝ)| := abs_pos.2 (by exact_mod_cast hz)
    rw [kernel, if_neg hz, Real.rpow_add_one hpos.ne', Real.rpow_neg hpos.le]
    have : 0 < |(z : ℝ)| ^ γ := Real.rpow_pos_of_pos hpos γ
    field_simp

theorem second_eq (γ c : ℝ) (z : ℤ) (hz : z ≠ 0) :
    (z : ℝ) ^ 2 * kernel γ c z = c * |(z : ℝ)| ^ (1 - γ) := by
  have hpos : 0 < |(z : ℝ)| := abs_pos.2 (by exact_mod_cast hz)
  rw [kernel, if_neg hz]
  have h2 : (z : ℝ) ^ 2 = |(z : ℝ)| ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq_abs]
  rw [h2, show (1 - γ) = (2 : ℝ) - (γ + 1) by ring, Real.rpow_sub hpos]
  ring

theorem mean_zero (γ c : ℝ) : ∑' z : ℤ, (z : ℝ) * kernel γ c z = 0 := by
  have hodd : ∀ z : ℤ, ((-z : ℤ) : ℝ) * kernel γ c (-z) = -((z : ℝ) * kernel γ c z) := by
    intro z
    simp only [kernel, neg_eq_zero, Int.cast_neg, abs_neg]
    ring
  have h := (Equiv.neg ℤ).tsum_eq (fun z : ℤ => (z : ℝ) * kernel γ c z)
  simp only [Equiv.neg_apply, hodd, tsum_neg] at h
  linarith

theorem not_second (γ c : ℝ) (hγ : γ < 2) (hc : 0 < c) :
    ¬ Summable (fun z : ℤ => (z : ℝ) ^ 2 * kernel γ c z) := by
  intro hs
  have hn := hs.comp_injective (Nat.cast_injective (R := ℤ))
  have hn1 : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (1 - γ)) := by
    have h2 := ((summable_nat_add_iff 1).2 hn).mul_left c⁻¹
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [second_eq γ c ((n + 1 : ℕ) : ℤ) (by exact_mod_cast Nat.succ_ne_zero n)]
    have : |(((n + 1 : ℕ) : ℤ) : ℝ)| = (n + 1 : ℝ) := by
      push_cast
      exact abs_of_pos (by positivity)
    rw [this]
    field_simp
  have hn2 : Summable (fun n : ℕ => (n : ℝ) ^ (1 - γ)) := by
    rw [← summable_nat_add_iff 1]
    refine hn1.congr fun n => ?_
    push_cast
    rfl
  rw [Real.summable_nat_rpow] at hn2
  linarith

theorem edition_thm : ∀ γ c : ℝ, 1 < γ → γ < 2 → 0 < c →
    Summable (fun z : ℤ => |(z : ℝ)| * kernel γ c z) ∧
    ∑' z : ℤ, (z : ℝ) * kernel γ c z = 0 ∧
    ¬ Summable (fun z : ℤ => (z : ℝ) ^ 2 * kernel γ c z) := by
  intro γ c h1 h2 hc
  refine ⟨?_, mean_zero γ c, not_second γ c h2 hc⟩
  have hs := (Real.summable_abs_int_rpow h1).mul_left c
  exact hs.congr fun z => (first_eq γ c (by linarith) z).symm

end Lane2KernelC2

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00792_c2.main := Lane2KernelC2.edition_thm
