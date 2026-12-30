import OMAStatements.S_mo_172232_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-172232-c2.lean (declaration OMA.S_mo_172232_c2.main)
-- Credit: @TataSatyaPratheek
-- Disproof. Fix x and put f(r) = u(r, x), w = f'. With transport coefficient 0 the equation reads
-- w' = -a(·, x) w, and f(0) = w(0) = 0. For t ≥ 0 the continuous s ↦ a(s, x) is bounded by some K
-- on [0, t], so |w'| ≤ K |w| there and w = 0 on [0, t] by Mathlib's Grönwall lemma
-- `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`; the same lemma with K = 0 gives f = 0
-- on [0, t]. So two solutions with zero data agree at every t > 0. (Route as sketched in review
-- issue #362198.)

namespace W62mo172232

open OMA.S_mo_172232_c2 Set

/-- With continuous `a`, a solution with zero Cauchy data vanishes at every time `t ≥ 0`. -/
theorem sol_zero {a u : ℝ → ℝ → ℝ} (ha : Continuous (fun p : ℝ × ℝ => a p.1 p.2))
    (hu : Sol a (fun _ _ => 0) u) (t : ℝ) (ht : 0 ≤ t) (x : ℝ) : u t x = 0 := by
  obtain ⟨hsm, heq, hinit⟩ := hu
  set f : ℝ → ℝ := fun r => u r x with hfdef
  have hf : ContDiff ℝ ⊤ f := hsm.comp (contDiff_id.prodMk contDiff_const)
  have hf2 : ContDiff ℝ 2 f := hf.of_le le_top
  set w : ℝ → ℝ := deriv f with hwdef
  have hw1 : ContDiff ℝ 1 w := by
    have := hf2.iterate_deriv' 1 1
    simpa using this
  have hfd : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hwd : Differentiable ℝ w := hw1.differentiable (by norm_num)
  have hode : ∀ s, deriv w s = -(a s x * w s) := by
    intro s
    have := heq s x
    simp only [zero_mul, add_zero] at this
    linarith
  have hac : Continuous fun s => a s x := ha.comp (continuous_id.prodMk continuous_const)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hac.continuousOn
  have hw0 : ∀ s ∈ Icc 0 t, w s = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K) hwd.continuous.continuousOn
      (fun s _ => (hwd s).hasDerivAt.hasDerivWithinAt) (hinit x).2
      (fun s hs => by
        rw [hode s, norm_neg, norm_mul]
        exact mul_le_mul_of_nonneg_right (hK s (Ico_subset_Icc_self hs)) (norm_nonneg _))
  have hf0 : ∀ s ∈ Icc 0 t, f s = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0) hfd.continuous.continuousOn
      (fun s _ => (hfd s).hasDerivAt.hasDerivWithinAt) (hinit x).1
      (fun s hs => by
        have : deriv f s = 0 := hw0 s (Ico_subset_Icc_self hs)
        rw [this]; simp)
  exact hf0 t ⟨ht, le_rfl⟩

end W62mo172232

open W62mo172232 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172232_c2.main) := by
  rintro ⟨a, u, v, ha, hu, hv, t, ht, x, hne⟩
  exact hne ((sol_zero ha hu t ht.le x).trans (sol_zero ha hv t ht.le x).symm)
