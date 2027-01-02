-- corrects: mo-244868
import Mathlib

/-!
MathOverflow 244868. Take the norm-one torus of ℚ(i), with real group
G = K = ℝ / (2πℤ) and arithmetic subgroup Γ = {1,i,-1,-i}, the units
of norm one in ℤ[i]. Functions on Γ ∖ G are represented by their lifts
to ℝ with period π/2 (which also implies period 2π). The complexified
Lie algebra is one-dimensional and abelian, so Z = U = ℂ[X], X = d/dt.
The compact group has height one. We use standard uniform moderate growth
with a common exponent and operator-dependent constants. The negative
result also covers the question's literal single-constant bound.
-/

namespace OMA.S_mo_244868_c2

open Polynomial

noncomputable def act (p : ℂ[X]) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  p.sum fun n c => c * (deriv^[n] f) t

def annihilates (I : Ideal ℂ[X]) (f : ℝ → ℂ) : Prop :=
  ∀ p ∈ I, ∀ t, act p f t = 0

def finiteOrbit {α : Type} (v : α → ℝ → ℂ) : Prop :=
  ∃ s : Set (ℝ → ℂ), s.Finite ∧ ∀ a, v a ∈ Submodule.span ℂ s

def formAt (d : ℕ) (f : ℝ → ℂ) : Prop :=
  Function.Periodic f (Real.pi / 2) ∧
  (∀ n : ℕ, Differentiable ℝ (deriv^[n] f)) ∧
  finiteOrbit (fun a : ℝ => fun t => f (t + a)) ∧
  finiteOrbit (fun p : ℂ[X] => act p f) ∧
  ∀ p : ℂ[X], ∃ C : ℝ, 0 < C ∧ ∀ t, ‖act p f t‖ ≤ C * (1 : ℝ)^d

def separates (I J : Ideal ℂ[X]) (f : ℝ → ℂ) : Prop :=
  annihilates I f ∧ ¬ annihilates J f

/-- One pair fails on all of A, hence at every degree. For arbitrary
nested cofinite ideals, separation at the trivial character suffices
at every degree under standard growth. The last clause handles the
literal bound independent of the operator. -/
theorem main :
    (∃ I J : Ideal ℂ[X], I < J ∧
      FiniteDimensional ℂ (ℂ[X] ⧸ I) ∧ FiniteDimensional ℂ (ℂ[X] ⧸ J) ∧
      ¬ ∃ f : ℝ → ℂ, (∃ d, formAt d f) ∧ separates I J f) ∧
    (∀ I J : Ideal ℂ[X], I < J →
      FiniteDimensional ℂ (ℂ[X] ⧸ I) → FiniteDimensional ℂ (ℂ[X] ⧸ J) →
      (∀ p ∈ I, p.eval 0 = 0) → (∃ p ∈ J, p.eval 0 ≠ 0) →
      ∀ d, ∃ f : ℝ → ℂ, formAt d f ∧ separates I J f) ∧
    (∀ (d : ℕ) (f : ℝ → ℂ),
      (∃ B : ℝ, 0 < B ∧ ∀ (p : ℂ[X]) (t : ℝ), ‖act p f t‖ ≤ B * (1 : ℝ)^d) →
      f = 0) := by sorry

end OMA.S_mo_244868_c2
