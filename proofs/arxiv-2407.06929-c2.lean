import OMAStatements.S_arxiv_2407_06929_c2
import Mathlib

namespace KC1WaveHoltz

open Real

lemma int_cos_mul (ω : ℝ) (hω : 0 < ω) (n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * π / ω), Real.cos ((n : ℝ) * ω * t) =
      if n = 0 then 2 * π / ω else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hc : ((n : ℝ) * ω) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hω.ne'
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    have : (n : ℝ) * ω * (2 * π / ω) = ((2 * n : ℤ) : ℝ) * π := by
      push_cast; field_simp
    rw [this, Real.sin_int_mul_pi]; simp

lemma beta_nat (ω : ℝ) (hω : 0 < ω) (k : ℕ) :
    OMA.S_arxiv_2407_06929_c2.beta ω (k * ω) =
      (2 / (2 * π / ω)) *
        ((1 / 2) * (if ((k : ℤ) - 1) = 0 then 2 * π / ω else 0)
          + (1 / 2) * (if ((k : ℤ) + 1) = 0 then 2 * π / ω else 0)
          - (1 / 4) * (if (k : ℤ) = 0 then 2 * π / ω else 0)) := by
  unfold OMA.S_arxiv_2407_06929_c2.beta
  congr 1
  have hpt : ∀ t : ℝ, (Real.cos (ω * t) - 1 / 4) * Real.cos (k * ω * t) =
      (1 / 2) * Real.cos ((((k : ℤ) - 1 : ℤ) : ℝ) * ω * t)
        + (1 / 2) * Real.cos ((((k : ℤ) + 1 : ℤ) : ℝ) * ω * t)
        - (1 / 4) * Real.cos ((((k : ℤ)) : ℝ) * ω * t) := by
    intro t
    push_cast
    have h1 : ((k : ℝ) - 1) * ω * t = k * ω * t - ω * t := by ring
    have h2 : ((k : ℝ) + 1) * ω * t = k * ω * t + ω * t := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hpt]
  have hi : ∀ m : ℤ, IntervalIntegrable (fun t : ℝ => Real.cos ((m : ℝ) * ω * t))
      MeasureTheory.volume 0 (2 * π / ω) := fun m =>
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos_mul ω hω, int_cos_mul ω hω, int_cos_mul ω hω]
  · exact (hi _).const_mul _
  · exact (hi _).const_mul _
  · exact ((hi _).const_mul _).add ((hi _).const_mul _)
  · exact (hi _).const_mul _

end KC1WaveHoltz

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06929_c2.main := by
  intro ω hω
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l
    unfold OMA.S_arxiv_2407_06929_c2.beta
    congr 1
    congr 1
    funext t
    rw [neg_mul, Real.cos_neg]
  · have := KC1WaveHoltz.beta_nat ω hω 1
    simp only [Nat.cast_one, one_mul] at this
    rw [this]; norm_num; field_simp
  · have := KC1WaveHoltz.beta_nat ω hω 0
    simp only [Nat.cast_zero, zero_mul] at this
    rw [this]; norm_num; field_simp; ring
  · intro k hk
    rw [KC1WaveHoltz.beta_nat ω hω k]
    have h1 : ((k : ℤ) - 1) ≠ 0 := by omega
    have h2 : ((k : ℤ) + 1) ≠ 0 := by omega
    simp [h1, h2]
    omega
