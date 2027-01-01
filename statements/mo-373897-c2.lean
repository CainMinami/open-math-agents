-- corrects: mo-373897
import Mathlib

/-! Selberg–Delange coefficients, MathOverflow 373897.
H is the regular factor of the Dirichlet series after removal of ζ(s)^z.
Only its local joint analyticity is needed. The radius may depend on H
but is independent of both indices. -/
namespace OMA.S_mo_373897_c2
noncomputable section

def regularZeta (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

def kernel (s z : ℂ) : ℂ := Complex.exp (z * Complex.log (regularZeta s)) / s

/-- γⱼ(z) divided by j! is the j-th Taylor coefficient at s = 1. -/
def gamma (j : ℕ) (z : ℂ) : ℂ := iteratedDeriv j (fun s => kernel s z) 1

/-- The weight choose(k,n)/k! equals 1/(n!(k-n)!). -/
def coefficient (H : ℂ → ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (Complex.Gamma (z - (k : ℂ)))⁻¹ *
    ((∑ n ∈ Finset.range (k + 1), (k.choose n : ℂ) *
      iteratedDeriv n (fun s => H s z) 1 * gamma (k - n) z) / (k.factorial : ℂ))

theorem main :
    ∀ H : ℂ → ℂ → ℂ, AnalyticAt ℂ (Function.uncurry H) (1, 0) →
      ∃ r : ℝ, 0 < r ∧ ∀ k m : ℕ,
        ‖iteratedDeriv m (coefficient H k) 0‖ ≤
          (m.factorial : ℝ) * ((k + 1).factorial : ℝ) * (‖H 1 0‖ + 1) / r ^ (k + m) := by
  sorry

end
end OMA.S_mo_373897_c2
