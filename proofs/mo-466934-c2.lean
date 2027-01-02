import OMAStatements.S_mo_466934_c2
import Mathlib

namespace W466934
open OMA.S_mo_466934_c2 Real

private lemma dot (s r t : ℝ) : F s r ⬝ᵥ F t 0 = cos r * cos (s - t) := by
  simp [F, dotProduct, Fin.sum_univ_three, cos_sub]; ring

private lemma dist (s r : ℝ) (hr : |r| ≤ π / 2) :
    (∀ t, |r| ≤ arccos (F s r ⬝ᵥ F t 0)) ∧ arccos (F s r ⬝ᵥ F s 0) = |r| := by
  have hpi := pi_pos
  have hc : cos r = cos |r| := (cos_abs r).symm
  have h0 : arccos (cos r) = |r| := by rw [hc, arccos_cos (abs_nonneg r) (by linarith)]
  have hcr : 0 ≤ cos r := by
    rw [hc]; exact cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg r], hr⟩
  refine ⟨fun t => ?_, by rw [dot, sub_self, cos_zero, mul_one, h0]⟩
  rw [dot, ← h0]
  have h1 := cos_le_one (s - t)
  have h2 := neg_one_le_cos (s - t)
  have h3 := cos_le_one r
  exact arccos_le_arccos (by nlinarith)

private lemma inj : Set.InjOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Ioc (-π) π ×ˢ Set.Ioo (-(π / 2)) (π / 2)) := by
  rintro ⟨s, r⟩ ⟨hs, hr⟩ ⟨s', r'⟩ ⟨hs', hr'⟩ e
  simp only [Set.mem_Ioc, Set.mem_Ioo] at hs hr hs' hr'
  have e1 := congrFun e 0
  have e2 := congrFun e 1
  have e3 := congrFun e 2
  simp [F] at e1 e2 e3
  have hrr : r = r' := injOn_sin ⟨hr.1.le, hr.2.le⟩ ⟨hr'.1.le, hr'.2.le⟩ e3
  subst hrr
  have hc : cos r ≠ 0 := (cos_pos_of_mem_Ioo hr).ne'
  have c1 : cos s = cos s' := mul_left_cancel₀ hc e1
  have c2 : sin s = sin s' := mul_left_cancel₀ hc e2
  have a1 := Complex.arg_cos_add_sin_mul_I ⟨hs.1, hs.2⟩
  have a2 := Complex.arg_cos_add_sin_mul_I ⟨hs'.1, hs'.2⟩
  have : Complex.cos s + Complex.sin s * Complex.I = Complex.cos s' + Complex.sin s' * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, c1, c2]
  rw [Prod.mk.injEq]
  exact ⟨by rw [← a1, ← a2, this], rfl⟩

end W466934

open OMA.S_mo_466934_c2 W466934 Real in
theorem OMA.solution : type_of% @OMA.S_mo_466934_c2.main := by
  refine ⟨fun s r => ?_, inj, fun s r => ?_, dist⟩
  · simp [F, dotProduct, Fin.sum_univ_three]
    nlinarith [sin_sq_add_cos_sq r, sin_sq_add_cos_sq s]
  · refine ⟨![-(cos r * sin s), cos r * cos s, 0], ![-(sin r * cos s), -(sin r * sin s), cos r], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hasDerivAt_pi]
      intro i; fin_cases i
      · simpa [F] using (hasDerivAt_cos s).const_mul (cos r)
      · simpa [F] using (hasDerivAt_sin s).const_mul (cos r)
      · simpa [F] using hasDerivAt_const s (sin r)
    · rw [hasDerivAt_pi]
      intro i; fin_cases i
      · simpa [F] using (hasDerivAt_cos r).mul_const (cos s)
      · simpa [F] using (hasDerivAt_cos r).mul_const (sin s)
      · simpa [F] using hasDerivAt_sin r
    · simp [dotProduct, Fin.sum_univ_three]
      nlinarith [sin_sq_add_cos_sq s]
    · simp [dotProduct, Fin.sum_univ_three]
      nlinarith [sin_sq_add_cos_sq r, sin_sq_add_cos_sq s]
    · simp [dotProduct, Fin.sum_univ_three]; ring
