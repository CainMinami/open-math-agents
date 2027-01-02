-- corrects: mo-260100
import Mathlib

/-!
An Euler-type answer to https://mathoverflow.net/questions/260100.
For x = q^(n+1), put rₙ = q (1+qx) (1+x+x²)/(1+x).
The expansion is 1 + (q+q²)/(1 - r₀/(1+r₀ - r₁/(1+r₁ - ...))).
We use the standard numerator and denominator continuants, so no evaluation
of an intermediate tail at a pole is required. The exponential prefactor
uses τ itself to fix the branch.
-/
namespace OMA.S_mo_260100_c2
noncomputable section
open Filter Topology

def ratio (q : ℂ) (n : ℕ) : ℂ :=
  let x := q ^ (n+1)
  q * (1 + q*x) * (1+x+x^2) / (1+x)

def continuant (q u v : ℂ) : ℕ → ℂ
  | 0 => u
  | 1 => v
  | n+2 => (1 + ratio q n) * continuant q u v (n+1) -
      ratio q n * continuant q u v n

theorem main : ∀ τ : ℂ, 0 < τ.im →
    let q := Complex.exp (2 * Real.pi * Complex.I * τ)
    (∀ n, continuant q 1 1 n ≠ 0) ∧
    Tendsto (fun n => continuant q 1 (1+q+q^2) n / continuant q 1 1 n)
      atTop (𝓝 (Complex.exp (-(2 * Real.pi * Complex.I * τ) / 12) *
        ModularForm.eta (3*τ) / ModularForm.eta τ)) := by sorry

end
end OMA.S_mo_260100_c2
