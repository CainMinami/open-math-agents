import OMAStatements.S_mo_284765_c2
import Mathlib

namespace MO284765Aux

lemma key (Y R S : ℝ) (hY : 0 < Y) (hR : R ≤ Y) (hS : S ≤ Y) (hRS : R * S = 1) :
    R + S ≤ Y + Y⁻¹ := by
  have h1 : 0 ≤ (Y - R) * (Y - S) := mul_nonneg (by linarith) (by linarith)
  have h2 : Y * (R + S) ≤ Y * (Y + Y⁻¹) := by
    have : Y * (Y + Y⁻¹) = Y ^ 2 + 1 := by field_simp
    rw [this]; nlinarith
  exact le_of_mul_le_mul_left h2 hY

lemma bound (a b : ℂ) (hab : ‖a‖ * ‖b‖ = 1) (X : ℝ) (hX : 1 ≤ X) (ha : ‖a‖ ≤ X)
    (hb : ‖b‖ ≤ X) (ν : ℕ) : ‖a ^ ν + b ^ ν‖ ≤ X ^ ν + (X ^ ν)⁻¹ := by
  calc ‖a ^ ν + b ^ ν‖ ≤ ‖a ^ ν‖ + ‖b ^ ν‖ := norm_add_le _ _
    _ = ‖a‖ ^ ν + ‖b‖ ^ ν := by rw [norm_pow, norm_pow]
    _ ≤ X ^ ν + (X ^ ν)⁻¹ := by
      apply key _ _ _ (pow_pos (by linarith) ν)
        (pow_le_pow_left₀ (norm_nonneg _) ha ν) (pow_le_pow_left₀ (norm_nonneg _) hb ν)
      rw [← mul_pow, hab, one_pow]

/-- If `‖a‖ > 1` and `‖a‖ ‖b‖ = 1`, the power sums are unbounded. -/
lemma unbounded (a b : ℂ) (hab : ‖a‖ * ‖b‖ = 1) (ha : 1 < ‖a‖) (C : ℝ) :
    ∃ ν : ℕ, C < ‖a ^ ν + b ^ ν‖ := by
  obtain ⟨ν, hν⟩ := pow_unbounded_of_one_lt (C + 1) ha
  refine ⟨ν, ?_⟩
  have hb1 : ‖b‖ ≤ 1 := by
    by_contra h; replace h := lt_of_not_ge h
    nlinarith [norm_nonneg b]
  have hbν : ‖b‖ ^ ν ≤ 1 := pow_le_one₀ (norm_nonneg _) hb1
  have : ‖a ^ ν‖ - ‖b ^ ν‖ ≤ ‖a ^ ν + b ^ ν‖ := by
    have := norm_sub_le (a ^ ν + b ^ ν) (b ^ ν)
    rw [add_sub_cancel_right] at this
    linarith
  rw [norm_pow, norm_pow] at this
  linarith

lemma unit_of_bdd (a b : ℂ) (hab : ‖a‖ * ‖b‖ = 1)
    (H : ∃ C : ℝ, ∀ ν : ℕ, ‖a ^ ν + b ^ ν‖ ≤ C) : ‖a‖ = 1 ∧ ‖b‖ = 1 := by
  obtain ⟨C, hC⟩ := H
  have ha : ‖a‖ = 1 := by
    rcases lt_trichotomy ‖a‖ 1 with h | h | h
    · have hb : 1 < ‖b‖ := by
        by_contra h'; replace h' := le_of_not_gt h'
        nlinarith [norm_nonneg a, norm_nonneg b]
      obtain ⟨ν, hν⟩ := unbounded b a (by rw [mul_comm]; exact hab) hb C
      rw [add_comm] at hν; linarith [hC ν]
    · exact h
    · obtain ⟨ν, hν⟩ := unbounded a b hab h C
      linarith [hC ν]
  refine ⟨ha, ?_⟩
  rw [ha, one_mul] at hab; exact hab

end MO284765Aux

open OMA.S_mo_284765_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_284765_c2.main := by
  refine ⟨fun lam chi a b hchi hpair => ?_, fun X hX ν => ?_⟩
  · have hab : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, hpair.2, hchi]
    have h2 : ‖a‖ = 1 ∧ ‖b‖ = 1 → ∀ ν : ℕ, ‖a ^ ν + b ^ ν‖ ≤ 2 := by
      intro ⟨ha, hb⟩ ν
      have := MO284765Aux.bound a b hab 1 le_rfl ha.le hb.le ν
      simpa [one_pow] using this.trans (by norm_num)
    refine ⟨fun X hX ha hb ν => MO284765Aux.bound a b hab X hX ha hb ν, ⟨h2, ?_⟩, ⟨?_, ?_⟩⟩
    · intro H; exact MO284765Aux.unit_of_bdd a b hab ⟨2, H⟩
    · intro h; exact ⟨2, h2 h⟩
    · exact MO284765Aux.unit_of_bdd a b hab
  · have hX0 : 0 < X := by linarith
    refine ⟨(X : ℂ), ((X⁻¹ : ℝ) : ℂ), ⟨by push_cast; ring, ?_⟩, ?_, ?_, ?_⟩
    · rw [← Complex.ofReal_mul, mul_inv_cancel₀ hX0.ne', Complex.ofReal_one]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX0]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hX0)]
      calc X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX
        _ ≤ X := hX
    · rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow]
