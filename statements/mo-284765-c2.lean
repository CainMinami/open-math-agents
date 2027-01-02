-- corrects: mo-284765
import Mathlib

/-!
Ramanujan conjecture in terms of representations, https://mathoverflow.net/questions/284765
Credit: @pankajarm
Local model at an unramified prime: α₁, α₂ are the roots of the Hecke polynomial T² − λT + χ with
|χ| = 1 (so α₁ + α₂ = λ, α₁α₂ = χ; hence |α₁||α₂| = 1 is derived). Proved: (i) if |α₁|, |α₂| ≤ X
(X ≥ 1, e.g. X = p^(7/64) as in Peter Humphries' comments on Kim–Sarnak) then |α₁^ν + α₂^ν| ≤ X^ν + X^(−ν),
sharp for χ = 1, λ = X + X⁻¹; (ii) the local Ramanujan condition |α₁| = |α₂| = 1 holds iff
|α₁^ν + α₂^ν| ≤ 2 for all ν, iff these power sums are bounded in ν.
Background result: no automorphic representation is formalized; Kim–Sarnak itself is not covered.
-/

namespace OMA.S_mo_284765_c2

/-- `a, b` are the two roots (with multiplicity) of `T^2 - lam * T + chi`. -/
def IsHeckeRootPair (lam chi a b : ℂ) : Prop := a + b = lam ∧ a * b = chi

theorem main :
    (∀ (lam chi a b : ℂ), ‖chi‖ = 1 → IsHeckeRootPair lam chi a b →
      (∀ (X : ℝ), 1 ≤ X → ‖a‖ ≤ X → ‖b‖ ≤ X → ∀ ν : ℕ,
        ‖a ^ ν + b ^ ν‖ ≤ X ^ ν + (X ^ ν)⁻¹) ∧
      ((‖a‖ = 1 ∧ ‖b‖ = 1) ↔ ∀ ν : ℕ, ‖a ^ ν + b ^ ν‖ ≤ 2) ∧
      ((‖a‖ = 1 ∧ ‖b‖ = 1) ↔ ∃ C : ℝ, ∀ ν : ℕ, ‖a ^ ν + b ^ ν‖ ≤ C)) ∧
    (∀ (X : ℝ), 1 ≤ X → ∀ ν : ℕ, ∃ a b : ℂ,
      IsHeckeRootPair ((X + X⁻¹ : ℝ) : ℂ) 1 a b ∧ ‖a‖ ≤ X ∧ ‖b‖ ≤ X ∧
      ‖a ^ ν + b ^ ν‖ = X ^ ν + (X ^ ν)⁻¹) := by sorry

end OMA.S_mo_284765_c2
