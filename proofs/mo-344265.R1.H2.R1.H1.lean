import OMAReductions.R_mo_344265_R1_H2_R1
import Mathlib

open Filter OMA.S_mo_344265 in
theorem OMA.solution : OMA.R_mo_344265_R1_H2_R1.H1 := by
  rintro s a b z hs ⟨hz, hcases⟩ hconv
  rw [one_div, ← Complex.ofReal_inv] at hconv
  let c : ℕ → ℝ := fun n => (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval (1 / (s : ℝ)) *
    (ascPochhammer ℝ n).eval (1 - 1 / (s : ℝ)) / ((ascPochhammer ℝ n).eval 1) ^ 3
  have hc : ∀ n, 0 < c n * (z : ℝ) ^ n := fun n => by
    refine mul_pos ?_ (pow_pos (Rat.cast_pos.2 hz) n)
    rcases n with _ | n
    · simp [c]
    · exact lt_of_lt_of_le (by positivity) (OMA.R_mo_344265_R1.pochhammer_ratio_ge hs n.succ_pos)
  have key : ∀ f : ℂ →L[ℝ] ℝ, 0 ≤ f a → 0 ≤ f b →
      c 1 * z ^ 1 * (f b + f a) ≤ f (Real.pi⁻¹ : ℝ) := fun f ha hb => by
    have e : ∀ n : ℕ, f (summand s a b z n) = c n * z ^ n * (n * f b + f a) := fun n => by
      rw [show summand s a b z n = (c n * (z : ℝ) ^ n) • ((n : ℝ) • b + a) by
        rw [OMA.R_mo_344265_R1.summand_eq_real_mul]; simp [c]; ring]
      simp only [map_smul, map_add, smul_eq_mul]
    have h0 : ∀ n, 0 ≤ f (summand s a b z n) := fun n =>
      e n ▸ mul_nonneg (hc n).le (add_nonneg (mul_nonneg n.cast_nonneg hb) ha)
    simpa [e] using le_hasSum ((hasSum_iff_tendsto_nat_of_nonneg h0 (f (Real.pi⁻¹ : ℝ))).2 (by
      simpa [Function.comp_def] using (f.continuous.tendsto _).comp hconv)) 1 fun n _ => h0 n
  have im : ∀ f : ℂ →L[ℝ] ℝ, f (Real.pi⁻¹ : ℝ) = 0 → 0 ≤ f a → 0 ≤ f b → f b ≠ 0 ∨ f a ≠ 0 → False :=
    fun f h ha hb hne => by
    have := nonpos_of_mul_nonpos_right (h ▸ key f ha hb) (hc 1)
    rcases hne with h | h <;> exact h (by linarith)
  rcases hcases with ⟨hb, ha⟩ | ⟨hb, ha, h⟩ | ⟨hb, ha, h⟩
  · have := key (-Complex.reCLM) (by simpa) (by simpa)
    simp at this
    nlinarith [hc 1, inv_pos.2 Real.pi_pos]
  · exact im Complex.imCLM (by simp) ha hb h
  · exact im (-Complex.imCLM) (by simp) (by simpa) (by simpa) (by simpa)
