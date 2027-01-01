-- corrects: mo-236806
import Mathlib

/-!
MathOverflow 236806. The quotient rule implemented on polynomial coefficients
gives an exact finite expression away from poles. For large N in the open
unit disk one can instead use only m(N) factors, for any cutoff tending to
infinity (for instance floor √N). The absolute error is o(2⁻ᴺ).
-/
namespace OMA.S_mo_236806_c2
open Filter Topology Polynomial
noncomputable section

def F (N : ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.range N, 1 / (2 - z ^ (i+1))

def den (N : ℕ) : ℂ[X] :=
  ∏ i ∈ Finset.range N, (2 - X ^ (i+1))

def value : ℕ → ℂ[X] → ℂ[X] → ℂ → ℂ
  | 0, p, q, z => p.eval z / q.eval z
  | k+1, p, q, z => value k (derivative p * q - p * derivative q) (q^2) z

theorem main :
    (∀ (N k : ℕ) (z : ℂ), (den N).eval z ≠ 0 →
      iteratedDeriv k (F N) z = value k 1 (den N) z) ∧
    (∀ (k : ℕ) (z : ℂ), ‖z‖ < 1 → ∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      Tendsto (fun N : ℕ => (2 : ℂ)^N * (iteratedDeriv k (F N) z -
        (2 : ℂ)^(m N) / 2^N * value k 1 (den (m N)) z)) atTop (𝓝 0)) := by sorry

end
end OMA.S_mo_236806_c2
