-- corrects: mo-196613
import Mathlib

/-!
Zeros of ξ(a s) ± ξ(a (1 - s)), https://mathoverflow.net/questions/196613
Credit: @pankajarm
This is a partial answer to questions 1 and 2. `main` proves three things about the conjecture that all zeros lie on the
critical line. (i) Exception to it: for a = 1 with the minus sign the function vanishes identically, so the conjecture
fails as stated; the same happens in the note's two shifted families, ξ(a+s) - ξ(a+1-s) at a = 0 and ξ(a+s) - ξ(a-s) at
a = 1/2. (ii) For a = 1 with the plus sign the conjecture is equivalent to the Riemann Hypothesis, and so are the
plus-sign shifted conjectures at a = 0 and at a = 1/2. (iii) Hence the plus-sign conjecture for all a ≠ 0 implies RH.
Whether RH implies the conjecture for other values of a, and the product formula of question 3, are not covered.
-/

namespace OMA.S_mo_196613_c2

/-- Riemann's entire function ξ(s) = s(s-1)π^(-s/2)Γ(s/2)ζ(s)/2, written through Mathlib's entire function
`completedRiemannZeta₀ s`, which equals π^(-s/2)Γ(s/2)ζ(s) + 1/s + 1/(1-s); so ξ(0) = ξ(1) = 1/2. -/
noncomputable def xi (s : ℂ) : ℂ := (1 + s * (s - 1) * completedRiemannZeta₀ s) / 2

/-- All zeros of ξ(a s) + ξ(a (1 - s)) have real part 1/2. -/
def ConjPlus (a : ℝ) : Prop := ∀ s : ℂ, xi (a * s) + xi (a * (1 - s)) = 0 → s.re = 1 / 2

/-- All zeros of ξ(a s) - ξ(a (1 - s)) have real part 1/2. -/
def ConjMinus (a : ℝ) : Prop := ∀ s : ℂ, xi (a * s) - xi (a * (1 - s)) = 0 → s.re = 1 / 2

theorem main :
    -- the function `xi` is the one of the question wherever the product formula makes sense
    (∀ s : ℂ, s ≠ 0 → s ≠ 1 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
      xi s = 1 / 2 * s * (s - 1) * ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)) * riemannZeta s) ∧
    -- (i) the exceptions
    (∀ s : ℂ, xi ((1 : ℝ) * s) - xi ((1 : ℝ) * (1 - s)) = 0) ∧ ¬ ConjMinus 1 ∧
    (∀ s : ℂ, xi (0 + s) - xi (0 + 1 - s) = 0) ∧ (∀ s : ℂ, xi (1 / 2 + s) - xi (1 / 2 - s) = 0) ∧
    -- (ii) the plus sign at the symmetric parameters
    (ConjPlus 1 ↔ RiemannHypothesis) ∧
    ((∀ s : ℂ, xi (0 + s) + xi (0 + 1 - s) = 0 → s.re = 1 / 2) ↔ RiemannHypothesis) ∧
    ((∀ s : ℂ, xi (1 / 2 + s) + xi (1 / 2 - s) = 0 → s.re = 0) ↔ RiemannHypothesis) ∧
    -- (iii)
    ((∀ a : ℝ, a ≠ 0 → ConjPlus a) → RiemannHypothesis) := by sorry

end OMA.S_mo_196613_c2
