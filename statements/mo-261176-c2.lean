-- corrects: mo-261176
import Mathlib

/-!
https://mathoverflow.net/questions/261176

We ask whether the proposed implication holds even for elementary integrands
and pure drift Lévy processes. A negative answer here disproves the general
claim for the suggested interpretation of convergence in distribution at
each fixed time. No convergence of joint laws is assumed.

Bool carries the fair coin law and the full sigma algebra at every time.
All coefficients are thus known initially. The two-sided process L(t) = c t
starts at zero and has continuous paths and deterministic stationary
independent increments, also independent of the full past.
-/

namespace OMA.S_mo_261176_c2

open Filter Topology

abbrev RV := Bool → ℝ

noncomputable def expectation (Y : RV) : ℝ := (Y false + Y true) / 2

/-- Weak convergence of laws by bounded continuous test functions. -/
def inLaw (Y : ℕ → RV) (Z : RV) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun n => expectation (f ∘ Y n)) atTop (𝓝 (expectation (f ∘ Z)))

structure StepProcess where
  first : RV
  second : RV

/-- Càdlàg process supported on [0,2). -/
noncomputable def value (X : StepProcess) (t : ℝ) : RV :=
  if t < 0 then 0 else if t < 1 then X.first else if t < 2 then X.second else 0

def drift (c t : ℝ) : RV := fun _ => c * t

/-- Elementary stochastic integral from minus infinity to 2.
The left limits give the predictable intervals (0,1] and (1,2]. -/
def integral (L : ℝ → RV) (X : StepProcess) : RV := fun ω =>
  X.first ω * (L 1 ω - L 0 ω) + X.second ω * (L 2 ω - L 1 ω)

/-- Even with pathwise monotonicity of the sequence and the limit law
as a stochastic upper bound at each time, do the integral laws converge? -/
theorem main : ∀ (c : ℝ) (X : ℕ → StepProcess) (Z : StepProcess),
    (∀ t ω, Monotone fun n => value (X n) t ω) →
    (∀ t n (f : ℝ → ℝ), Monotone f →
      expectation (f ∘ value (X n) t) ≤ expectation (f ∘ value Z t)) →
    (∀ t, inLaw (fun n => value (X n) t) (value Z t)) →
    inLaw (fun n => integral (drift c) (X n)) (integral (drift c) Z) := by sorry

end OMA.S_mo_261176_c2
