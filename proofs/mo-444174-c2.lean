import OMAStatements.S_mo_444174_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-444174-c2.lean (declaration OMA.S_mo_444174_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. A smooth f is differentiable with continuous derivative, so the fundamental theorem of
-- calculus gives ∫ₐᵇ f′ = f(b) − f(a); negate the integral.

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_444174_c2.main := by
  intro a b _ f hf
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable a b)]
  ring
