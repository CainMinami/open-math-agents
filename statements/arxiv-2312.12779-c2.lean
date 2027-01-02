-- corrects: arxiv-2312.12779
import Mathlib

/-!
# Weighted restriction on separated sets: the circle against the parabola

Source: https://arxiv.org/abs/2312.12779, Section 4, Questions 4.1 and 4.2: "Let Y be a set of
points in B_R ⊂ ℝ² such that there is at most one y ∈ Y in any R^(1/2)-ball. What is
‖E_{S¹}‖_{L²(ds_C) → l²(Y)} and ‖E_{P¹}‖_{L²(ds_P) → l²(Y)}?" and "Are the two operator norms in
Question 4.1 different?" The abstract conjectures that the circle is generally better.
The precise form is in a later paper with a common author, https://arxiv.org/abs/2612.42554,
Conjecture 1.2: "For every ε > 0 and every R ≥ 2, N_{S¹}(R) ≲_ε R^ε, N_{P¹}(R) ≲_ε R^(1/8+ε)."

**What was wrong.** The statement was a count of incidences on a grid, a known lemma. It had no
Fourier extension operator and no circle.

**What changed.** Conjecture 1.2 of the later paper is stated, for the sets Y of Question 4.1.

Notes.
* E_Σ f(x) is the integral over Σ of f(ξ) e^(2πi x·ξ) for the arc length. S¹ is the unit circle and
  P¹ is the set of the points (t, t²) with |t| ≤ 1. Here a curve is given by a parameter t in an
  interval and by its speed: 1 for the circle, √(1 + 4t²) for the parabola. So f is a function of
  the parameter.
* N_Σ(R) is the supremum of the norms of E_Σ from L²(Σ) to ℓ²(Y) over all finite sets Y in the open
  ball of radius R with at most one point in every open ball of radius R^(1/2). N_Σ(R) ≤ A is
  written as an inequality for all Y and all f. The constant C depends on ε only.
* The two bounds give the distinction that the source asks for. The source shows, in (2.13), that
  the norm for the parabola is at least of order R^(1/2 - 3β/4) for the lattice R^β ℤ² in the
  square [-R, R]². For β = 1/2 this is R^(1/8), for a set Y that is separated as above up to
  constants.
* The later paper proves the exponent 1/6 for both curves.
-/

namespace OMA.S_arxiv_2312_12779_c2

/-- The Fourier extension of f at x, for the curve (γ₁(t), γ₂(t)) with a ≤ t ≤ b and speed s. -/
noncomputable def extension (a b : ℝ) (γ₁ γ₂ s : ℝ → ℝ) (f : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ t in Set.Icc a b,
    f t * Complex.exp (2 * Real.pi * Complex.I * ((x 0 * γ₁ t + x 1 * γ₂ t : ℝ) : ℂ)) * (s t : ℂ)

/-- Y is in the ball of radius R and has at most one point in every ball of radius √R. -/
def IsSeparated (R : ℝ) (Y : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ y ∈ Y, ‖y‖ < R) ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ y ∈ Y, ∀ z ∈ Y,
    dist y x < Real.sqrt R → dist z x < Real.sqrt R → y = z

/-- N_Σ(R) ≤ A for the curve (γ₁(t), γ₂(t)) with a ≤ t ≤ b and speed s. -/
def NormBound (a b : ℝ) (γ₁ γ₂ s : ℝ → ℝ) (R A : ℝ) : Prop :=
  ∀ Y : Finset (EuclideanSpace ℝ (Fin 2)), IsSeparated R Y →
    ∀ f : ℝ → ℂ, MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc a b)) →
      ∑ y ∈ Y, ‖extension a b γ₁ γ₂ s f y‖ ^ 2 ≤ A ^ 2 * ∫ t in Set.Icc a b, ‖f t‖ ^ 2 * s t

/-- N(R) is at most C R^ε for the circle and at most C R^(1/8 + ε) for the parabola. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
    NormBound 0 (2 * Real.pi) Real.cos Real.sin (fun _ => 1) R (C * R ^ ε) ∧
    NormBound (-1) 1 (fun t => t) (fun t => t ^ 2) (fun t => Real.sqrt (1 + 4 * t ^ 2)) R
      (C * R ^ (1 / 8 + ε)) := by
  sorry

end OMA.S_arxiv_2312_12779_c2
