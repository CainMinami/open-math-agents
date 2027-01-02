import OMAStatements.S_mo_312087_c2
import Mathlib

open Complex Metric

namespace Mo312087Aux

/-- Off the pole, `z ↦ (z - w)⁻¹ • f z` is holomorphic. -/
theorem diff_off_pole {X : Set ℂ} {f : ℂ → ℂ} {w : ℂ} (hX : IsOpen X)
    (hf : DifferentiableOn ℂ f X) {s : Set ℂ} (hs : s ⊆ X \ {w}) :
    DifferentiableOn ℂ (fun z => (z - w)⁻¹ • f z) s := by
  intro z hz
  have hzX : z ∈ X := (hs hz).1
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr (by simpa using (hs hz).2)
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (z - w)⁻¹) z :=
    ((differentiableAt_id.sub_const w).inv hzw)
  have h2 : DifferentiableAt ℂ f z := hf.differentiableAt (hX.mem_nhds hzX)
  exact ((h1.smul h2)).differentiableWithinAt

end Mo312087Aux

open Mo312087Aux

theorem OMA.solution : type_of% @OMA.S_mo_312087_c2.main := by
  intro X f w hX hw hf
  have key : ∀ r : ℝ, 0 < r → closedBall w r ⊆ X →
      (∮ z in C(w, r), (z - w)⁻¹ • f z) = (2 * Real.pi * Complex.I) • f w := by
    intro r hr hsub
    exact (hf.mono hsub).circleIntegral_sub_inv_smul (mem_ball_self hr)
  refine ⟨key, ?_, ?_⟩
  · intro r hr hsub
    rw [key r hr hsub, smul_eq_mul, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h Complex.two_pi_I_ne_zero
      · exact h
    · intro h; exact Or.inr h
  · intro w' r hr hsub
    have hd : DifferentiableOn ℂ (fun z => (z - w)⁻¹ • f z) (closedBall w' r) :=
      diff_off_pole hX hf hsub
    exact ((hd.mono closure_ball_subset_closedBall).diffContOnCl).circleIntegral_eq_zero hr.le
