-- corrects: mo-429566
import Mathlib

noncomputable section
namespace OMA.S_mo_429566_c2

abbrev V (n : ℕ) := Fin n → ℝ
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {n m : ℕ}

def clip (u : Fin m → Bool) (x : E m) : E m :=
  WithLp.toLp 2 fun i => if u i then (x i + |x i|) / 2 else x i

open Matrix Filter
open scoped NNReal Topology

abbrev Mat (r s : ℕ) := Matrix (Fin r) (Fin s) ℝ

def velocity (B : Mat n m) (p : V n) (x : E m) : V n :=
  p + B *ᵥ x.ofLp

def constraintResidual (J : Mat m n) (b : V m) (v : V n) : V m :=
  J *ᵥ v - b

def sweep (u : Fin m → Bool) (J : Mat m n) (B : Mat n m)
    (p : V n) (b : V m) (ρ : ℝ) (x : E m) : E m :=
  clip u (WithLp.toLp 2 fun i =>
    x i - ρ * constraintResidual J b (velocity B p x) i)

/-!
MathOverflow 429566. One frozen-configuration frictionless inelastic step.
Each spatial body contributes three linear and three angular velocities.
M is the generalized inertia, p the free Lagrange velocity after external
impulses. Rows of J are joint or normal relative velocity Jacobians.
For a contact (u i = true), b i can be minus the current gap divided by
the time step, so Jv ≥ b enforces linearized nonpenetration. Other rows
prescribe bilateral velocities. B converts impulses to velocity changes.
The Euclidean bound on I - ρ J B is a step-size and independence condition.
The same matrix operations and componentwise absolute values are used
on every sweep, without testing gaps or selecting an active set.
-/
theorem main :
    ∀ (N m : ℕ) (M : Mat (6*N) (6*N)) (J : Mat m (6*N)) (B : Mat (6*N) m)
      (p : V (6*N)) (b : V m) (u : Fin m → Bool) (ρ : ℝ) (c : ℝ≥0),
    M.PosDef → M * B = Jᵀ → 0 < ρ → c < 1 →
    (∀ z : E m, ‖(WithLp.toLp 2 fun i =>
      z i - ρ * (J *ᵥ (B *ᵥ z.ofLp)) i : E m)‖ ≤ (c : ℝ) * ‖z‖) →
    ∃ x : E m, (∀ y, Tendsto (fun k : ℕ => (sweep u J B p b ρ)^[k] y)
      atTop (𝓝 x)) ∧
    let v := velocity B p x
    M *ᵥ (v - p) = Jᵀ *ᵥ x.ofLp ∧
    (∀ i, if u i then 0 ≤ x i ∧ 0 ≤ constraintResidual J b v i ∧
        x i * constraintResidual J b v i = 0 else constraintResidual J b v i = 0) ∧
    (∀ w, (∀ i, if u i then 0 ≤ constraintResidual J b w i else constraintResidual J b w i = 0) →
      0 ≤ (M *ᵥ (v - p)) ⬝ᵥ (w - v)) := by sorry

end OMA.S_mo_429566_c2
