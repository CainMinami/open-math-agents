import OMAStatements.S_mo_403021_c2
import Mathlib

namespace W2_403021

open OMA.S_mo_403021_c2 MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A contraction does not increase norms. -/
lemma apply_le (S : ℝ → (E →L[ℝ] E)) (hS : ∀ t : ℝ, ‖S t‖ ≤ 1) (t : ℝ) (x : E) :
    ‖(S t) x‖ ≤ ‖x‖ := by
  calc ‖(S t) x‖ ≤ ‖S t‖ * ‖x‖ := (S t).le_opNorm x
    _ ≤ 1 * ‖x‖ := by
        have : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
        exact mul_le_mul_of_nonneg_right (hS t) this
    _ = ‖x‖ := one_mul _

/-- The Duhamel integral is bounded by the integral of the norms of the source. -/
lemma duhamel_le (S : ℝ → (E →L[ℝ] E)) (f : ℝ → E) (hS : ∀ t : ℝ, ‖S t‖ ≤ 1)
    (hint : ∀ t : ℝ, IntervalIntegrable (fun s => (S (t - s)) (f s)) volume 0 t)
    (hfint : ∀ t : ℝ, IntervalIntegrable (fun s => ‖f s‖) volume 0 t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, (S (t - s)) (f s)‖ ≤ ∫ s in (0 : ℝ)..t, ‖f s‖ := by
  calc ‖∫ s in (0 : ℝ)..t, (S (t - s)) (f s)‖
      ≤ ∫ s in (0 : ℝ)..t, ‖(S (t - s)) (f s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, ‖f s‖ := by
        refine intervalIntegral.integral_mono_on ht ((hint t).norm) (hfint t) ?_
        intro s _
        exact apply_le S hS (t - s) (f s)

end W2_403021

open W2_403021 OMA.S_mo_403021_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_403021_c2.main := by
  intro E _ _ S u₀ f M hS hint hfint t ht
  have hbound : ‖mild S u₀ f t‖ ≤ ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ := by
    unfold mild
    calc ‖(S t) u₀ + ∫ s in (0 : ℝ)..t, (S (t - s)) (f s)‖
        ≤ ‖(S t) u₀‖ + ‖∫ s in (0 : ℝ)..t, (S (t - s)) (f s)‖ := norm_add_le _ _
      _ ≤ ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ :=
          add_le_add (apply_le S hS t u₀) (duhamel_le S f hS hint hfint ht)
  refine ⟨hbound, ?_⟩
  intro hM
  have hMint : ∫ s in (0 : ℝ)..t, ‖f s‖ ≤ M * t := by
    have hmono : ∫ s in (0 : ℝ)..t, ‖f s‖ ≤ ∫ _s in (0 : ℝ)..t, M := by
      refine intervalIntegral.integral_mono_on ht (hfint t) intervalIntegrable_const ?_
      intro s _
      exact hM s
    have hconst : ∫ _s in (0 : ℝ)..t, M = M * t := by
      rw [intervalIntegral.integral_const]
      simp [mul_comm]
    linarith [hmono, hconst.le, hconst.ge]
  linarith
