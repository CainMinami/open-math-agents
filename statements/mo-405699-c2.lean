-- corrects: mo-405699
import Mathlib

/-!
# The factorial series as a Le Roy type function
For arbitrary positive real exponent s, including 1/2, the answer is
the Le Roy function, the α = β = 1 case of the three-parameter
Le Roy type function F_{α,β}^{(s)}.

Source: https://mathoverflow.net/questions/405699
Reference: Garrappa, Rogosin and Mainardi, https://arxiv.org/abs/2007.05925
-/

namespace OMA.S_mo_405699_c2

/-- The Le Roy type function for positive real parameters α, β, s. -/
noncomputable def leRoyType (α β s : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / ((Real.Gamma (α * k + β) ^ s : ℝ) : ℂ)

theorem main : ∀ s : ℝ, 0 < s → ∀ z : ℂ,
    HasSum (fun k : ℕ => z ^ k / (((k.factorial : ℝ) ^ s : ℝ) : ℂ))
      (leRoyType 1 1 s z) := by sorry

end OMA.S_mo_405699_c2
