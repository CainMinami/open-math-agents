-- corrects: mo-385298
import Mathlib

/-!
MathOverflow 385298. A Hamiltonian realization by reduction at the unit sphere.
Work on all homogeneous representatives, hence also on every projective toric
closure, including its boundary. The phase-preserving radial change descends
modulo common phase and intertwines all diagonal rotations. On the sphere
the quadratic Hamiltonians descend to the algebraic map under this change.
We use ω = 2 ∑ dx ∧ dy and dH(v) = ω(v,X). The constant form is closed.
This interpretation does not assert smoothness in the original charts.
-/
noncomputable section
namespace OMA.S_mo_385298_c2

variable {r n : ℕ}

def radial (z : ℂ) : ℂ := z / (Real.sqrt ‖z‖ : ℂ)

def liftSphere (x : Fin r → ℂ) (i : Fin r) : ℂ :=
  radial (x i) / (Real.sqrt (∑ j, ‖x j‖) : ℂ)

def omega (v w : Fin r → ℂ) : ℝ :=
  ∑ i, 2 * ((v i).re * (w i).im - (v i).im * (w i).re)

def energy (a : Fin r → ℝ) (z : Fin r → ℂ) : ℝ :=
  ∑ i, a i * ‖z i‖ ^ 2

def generator (a : Fin r → ℝ) (z : Fin r → ℂ) (i : Fin r) : ℂ :=
  Complex.I * a i * z i

def alg (A : Fin r → Fin n → ℤ) (x : Fin r → ℂ) (j : Fin n) : ℝ :=
  (∑ i, ‖x i‖ * (A i j : ℝ)) / (∑ i, ‖x i‖)

/-- Restriction to the real axis of the affine chart [1:t] for weights 0,1. -/
def chart (t : ℝ) : ℝ := alg ![![0], ![1]] ![1, (t : ℂ)] 0

theorem main :
    (¬ DifferentiableAt ℝ chart 0) ∧
    (∀ (r : ℕ) (v : Fin r → ℂ), omega v v = 0 ∧
      ((∀ w, omega v w = 0) → v = 0)) ∧
    (∀ (r : ℕ) (a : Fin r → ℝ) (z v : Fin r → ℂ),
      (∀ i, HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * a i * t) * z i)
        (generator a z i) 0) ∧
      HasDerivAt (fun t : ℝ => energy a (z + t • v)) (omega v (generator a z)) 0) ∧
    (∀ (r n : ℕ) (A : Fin r → Fin n → ℤ) (x : Fin r → ℂ), x ≠ 0 →
      (∑ i, ‖liftSphere x i‖ ^ 2) = 1 ∧
      (∀ (c : ℂ), c ≠ 0 → ∀ u : Fin r → ℂ, (∀ i, ‖u i‖ = 1) →
        ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ i,
          liftSphere (fun k => c * u k * x k) i = d * u i * liftSphere x i) ∧
      (∀ j, energy (fun i => (A i j : ℝ)) (liftSphere x) = alg A x j)) := by sorry

end OMA.S_mo_385298_c2
