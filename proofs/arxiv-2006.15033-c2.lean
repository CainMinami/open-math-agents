import OMAStatements.S_arxiv_2006_15033_c2
import Mathlib

namespace ABCWork

open OMA.S_arxiv_2006_15033_c2

lemma d_sin (a c y : ℝ) : deriv (fun t => a * Real.sin t + c) y = a * Real.cos y := by
  have h := ((Real.hasDerivAt_sin y).const_mul a).add_const c
  simpa using h.deriv

lemma d_cos (a c y : ℝ) : deriv (fun t => a * Real.cos t + c) y = -(a * Real.sin y) := by
  have h := ((Real.hasDerivAt_cos y).const_mul a).add_const c
  simpa [mul_neg] using h.deriv

lemma d_sin' (a c y : ℝ) : deriv (fun t => c + a * Real.sin t) y = a * Real.cos y := by
  have h := ((Real.hasDerivAt_sin y).const_mul a).const_add c
  simpa using h.deriv

lemma d_cos' (a c y : ℝ) : deriv (fun t => c + a * Real.cos t) y = -(a * Real.sin y) := by
  have h := ((Real.hasDerivAt_cos y).const_mul a).const_add c
  simpa [mul_neg] using h.deriv

end ABCWork

open OMA.S_arxiv_2006_15033_c2 ABCWork in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_15033_c2.main := by
  intro A B C x y z
  have e1 : deriv (fun t => u3 A B C x t z) y = C * Real.cos y := d_sin C _ y
  have e2 : deriv (fun t => u2 A B C x y t) z = -(A * Real.sin z) := d_cos' A _ z
  have e3 : deriv (fun t => u1 A B C x y t) z = A * Real.cos z := d_sin A _ z
  have e4 : deriv (fun t => u3 A B C t y z) x = -(B * Real.sin x) := d_cos' B _ x
  have e5 : deriv (fun t => u2 A B C t y z) x = B * Real.cos x := d_sin B _ x
  have e6 : deriv (fun t => u1 A B C x t z) y = -(C * Real.sin y) := d_cos' C _ y
  have z1 : deriv (fun t => u1 A B C t y z) x = 0 := by
    simp [u1]
  have z2 : deriv (fun t => u2 A B C x t z) y = 0 := by
    simp [u2]
  have z3 : deriv (fun t => u3 A B C x y t) z = 0 := by
    simp [u3]
  have h1 : deriv (fun t => H A B t y z) x = B * Real.cos x := d_sin B _ x
  have h2 : deriv (fun t => H A B x t z) y = 0 := by
    simp [H]
  have h3 : deriv (fun t => H A B x y t) z = -(A * Real.sin z) := d_cos' A _ z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2]; simp only [u1]; ring
  · rw [e3, e4]; simp only [u2]; ring
  · rw [e5, e6]; simp only [u3]; ring
  · rw [z1, z2, z3]; ring
  · intro hC
    subst hC
    rw [h1, h2, h3]
    simp only [u1, u2, u3]
    ring
