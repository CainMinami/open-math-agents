-- corrects: mo-138630
import Mathlib

/-!
# Closed-form approximations to two Gaussian expectations

https://mathoverflow.net/questions/138630 asks for analytic evaluations or
closed-form approximations. At each order n the two approximants and their
common absolute error certificate use only finite polynomial arithmetic,
square roots, π and exp(4). The certificate tends to zero.

On [-√(2n), √(2n)] replace exp(a x²) by (1 + a x²/n)^n. The resulting
lower density gives lower estimates of both Gaussian tails. A geometric
sum in the right tail approximates 1/Φ. The left tail and the positive
exponential polynomial certify the fraction of the integrand captured.
-/

namespace OMA.S_mo_138630_c2
open Real MeasureTheory Set Polynomial Filter
open scoped Topology
noncomputable section

def c : ℝ := (√(2 * π))⁻¹
def φ (x : ℝ) : ℝ := c * exp (-(1 / 2) * x ^ 2)
def Φ (x : ℝ) : ℝ := ∫ t in Iic x, φ t

def radius (n : ℕ) : ℝ := √(2 * (n : ℝ))

def binomExp (n : ℕ) (a : ℝ) : ℝ[X] :=
  (1 + C (a / (n : ℝ)) * X ^ 2) ^ n

def density (n : ℕ) : ℝ[X] := C c * binomExp n (-(1 / 2))

def prim (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ p.support, C (p.coeff i / ((i : ℝ) + 1)) * X ^ (i + 1)

def area (n : ℕ) (p : ℝ[X]) : ℝ :=
  (prim p).eval (radius n) - (prim p).eval (-radius n)

def leftMass (n : ℕ) : ℝ[X] :=
  prim (density n) - C ((prim (density n)).eval (-radius n))

def rightMass (n : ℕ) : ℝ[X] :=
  C ((prim (density n)).eval (radius n)) - prim (density n)

def reciprocal (n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range n, rightMass n ^ i

def approx (n : ℕ) : ℝ[X] := density n ^ 2 * reciprocal n

def captured (n : ℕ) : ℝ[X] :=
  C (c * exp 4) * binomExp n (-(1 / 8)) *
    (binomExp n (-(1 / 2)) * binomExp n (1 / 2)) ^ 2 *
    leftMass n * reciprocal n

def errorBound (n : ℕ) : ℝ :=
  c * exp 4 * √(π / (1 / 8)) - area n (captured n)

theorem main :
    Integrable (fun x => φ x ^ 2 / Φ x) ∧
    Integrable (fun x => x * φ x ^ 2 / Φ x) ∧
    (∀ n : ℕ,
      |(∫ x, φ x ^ 2 / Φ x) - area n (approx n)| ≤ errorBound n ∧
      |(∫ x, x * φ x ^ 2 / Φ x) - area n (X * approx n)| ≤ errorBound n) ∧
    Tendsto errorBound atTop (𝓝 0) := by sorry

end
end OMA.S_mo_138630_c2
