-- corrects: mo-220167
import Mathlib

/-!
# Post-composition of an integral with a diffeomorphism

Source: https://mathoverflow.net/questions/220167
Credit: parent mo-220167 (asked by MathOverflow user AB_IM) + @yhay81

The MathOverflow question asks (Question 1) whether `g (∫_Ω f dμ) = ∫_Ω (g ∘ f) dμ` holds for
every diffeomorphism `g : E → E'` between Banach spaces, and (Question 2) for which
diffeomorphisms `g` this identity holds. The parent statement `mo-220167` stated only Question 1
for an arbitrary measure `μ` (without requiring `IsProbabilityMeasure μ`) and was refuted in
three lines using the zero measure `μ = 0` and `g(x) = x + 1`; it also omitted Question 2.

This corrected edition states the exact characterization (Question 2, which also settles
Question 1 in the negative for non-affine diffeomorphisms) for finite-dimensional real normed
spaces `E, E'` and probability measures `μ`: a `C^∞` diffeomorphism `g : E → E'` commutes with
the Bochner integral for every probability space `(Ω, μ)` and every integrable `f : Ω → E`
(with `g ∘ f` integrable) if and only if `g` is affine (`∃ L : E →ₗ[ℝ] E', ∃ b, ∀ x, g x = L x + b`).

Not covered: infinite-dimensional Banach spaces and Pettis integrals (as opposed to Bochner
integrals on finite-dimensional spaces).
-/

namespace OMA.S_mo_220167_c2

open MeasureTheory

/-- A `C^∞` diffeomorphism `g : E → E'` between finite-dimensional real normed spaces commutes
with the Bochner integral over every probability space if and only if `g` is affine. -/
theorem main :
    ∀ (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
      (g : E → E'), ContDiff ℝ (⊤ : ℕ∞) g →
      (∃ h : E' → E, ContDiff ℝ (⊤ : ℕ∞) h ∧ Function.LeftInverse h g ∧
        Function.RightInverse h g) →
      ((∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (f : Ω → E), Integrable f μ → Integrable (fun ω => g (f ω)) μ →
          g (∫ ω, f ω ∂μ) = ∫ ω, g (f ω) ∂μ) ↔
        ∃ (L : E →ₗ[ℝ] E') (b : E'), ∀ x : E, g x = L x + b) := by
  sorry

end OMA.S_mo_220167_c2
