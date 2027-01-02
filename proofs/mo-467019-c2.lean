import OMAStatements.S_mo_467019_c2
import Mathlib

namespace OneForm
open Real OMA.S_mo_467019_c2
open scoped ContDiff

private lemma deriv_periodic (u : ℝ → ℝ) (c : ℝ) (h : ∀ x, u (x + c) = u x) :
    ∀ x, deriv u (x + c) = deriv u x := by
  intro x
  have : u = fun y => u (y + c) := funext fun y => (h y).symm
  conv_rhs => rw [this]
  rw [deriv_comp_add_const]

private lemma d1 : deriv u₀ = fun x => -sin x * exp (cos x) := by
  funext x
  have : HasDerivAt (fun x => exp (cos x)) (exp (cos x) * -sin x) x := (hasDerivAt_cos x).exp
  rw [show u₀ = fun x => exp (cos x) from rfl, this.deriv]
  ring

private lemma d2 (x : ℝ) : deriv (deriv u₀) x = (sin x ^ 2 - cos x) * exp (cos x) := by
  rw [d1]
  have : HasDerivAt (fun x => -sin x * exp (cos x))
      (-cos x * exp (cos x) + -sin x * (exp (cos x) * -sin x)) x :=
    ((hasDerivAt_sin x).neg).mul ((hasDerivAt_cos x).exp)
  rw [this.deriv]
  ring

end OneForm

open scoped ContDiff in
open Real OneForm OMA.S_mo_467019_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_467019_c2.main := by
  refine ⟨fun u hu hne => ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => -deriv (deriv u) x / u x, ?_, fun x => ?_, fun hp x => ?_⟩
    · have h2 : ContDiff ℝ ∞ (deriv^[2] u) := hu.iterate_deriv 2
      exact (h2.neg).div hu hne
    · field_simp [hne x]
    · simp only [hp x, deriv_periodic _ _ (deriv_periodic u _ hp)]
  · exact (contDiff_cos).exp
  · intro x; simp [u₀, cos_add_two_pi]
  · intro x; rw [d2, u₀]; ring
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc π
    rw [d2, u₀] at h0 h1
    simp only [sin_zero, cos_zero, sin_pi, cos_pi] at h0 h1
    have e0 : (0 : ℝ) < exp 1 := exp_pos 1
    have e1 : (0 : ℝ) < exp (-1) := exp_pos (-1)
    have hc1 : c = 1 := by nlinarith
    subst hc1
    nlinarith
