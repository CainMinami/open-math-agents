-- corrects: mo-376074
import Mathlib

/-!
Variations on Gauss' trick (https://mathoverflow.net/questions/376074).
Use the radial Fourier transform directly. In angular frequency the Fourier
weight of the Gaussian kernel is the law of t times a N(0,2) variable.
The inner ball is cut out where the kernel exceeds its cube average.
Its volume and the relative error from keeping only this ball both decay
exponentially, with an explicit rate given by two different error integrals.
-/
open MeasureTheory ProbabilityTheory Set Filter
namespace OMA.S_mo_376074_c2
noncomputable section

def cube (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Ioc (0 : ℝ) 1))

def radius {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

def E (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, Real.exp (-(y ^ 2))

def innerBall (t : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (E t / t) ^ n ≤ Real.exp (-((t * radius x) ^ 2))}

def pairing (t : ℝ) (n : ℕ) (s : Set (Fin n → ℝ)) : ℂ :=
  ∫ k : ℝ, (∫ x in s, Complex.exp (↑(t * radius x) * (k : ℂ) * Complex.I) ∂cube n)
    ∂gaussianReal 0 2

theorem main : ∀ t : ℝ, 0 < t →
    let z := E t / t
    let q := (E (t / Real.sqrt 2) / (t / Real.sqrt 2)) / Real.sqrt z
    0 < z ∧ q ∈ Ioo (0 : ℝ) 1 ∧
    (∀ n : ℕ, pairing t n univ = (z : ℂ) ^ n ∧
      (cube n).real (innerBall t n) ≤ q ^ n ∧
      ‖pairing t n (innerBall t n) / (z : ℂ) ^ n - 1‖ ≤ q ^ n) ∧
    Tendsto (fun n => (cube n).real (innerBall t n)) atTop (nhds 0) ∧
    Tendsto (fun n => pairing t n (innerBall t n) / (z : ℂ) ^ n) atTop (nhds 1) := by sorry

end
end OMA.S_mo_376074_c2
