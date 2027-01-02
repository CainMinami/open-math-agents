-- corrects: arxiv-2501.05437
import Mathlib

/-!
# SU(3)-invariant expanders of the Laplacian flow

Source: https://arxiv.org/abs/2501.05437 (version 2), Introduction, Conjecture 3: "There exists a
1-parameter family of complete SU(3)-invariant expanders defined on Λ²₋CP² all with
quadratic-exponential volume growth", and Conjecture 1: "There exists an SU(3)-invariant (but not
SU(3) × Z₂-invariant) complete AC expander on Λ²₋CP² that matches the explicit SU(3) ×
Z₂-invariant AC shrinker on Λ²₋CP²." These are the two conjectures of the abstract. AC means
asymptotically conical.

**What was wrong.** The statement was a lemma of the source on limits of a real function. Solitons
did not appear.

**What changed.** Both conjectures are stated, for the equations of SU(3)-invariant solitons.

Notes.
* The equations are (5.6) and (4.27b) of arXiv:2112.09095 (version 4), from which the source takes
  its setting (Section 9.1). An invariant closed G₂-structure is given by three positive functions
  f₁, f₂, f₃ of the arc length t. Its torsion is given by τ₁, τ₂, τ₃, and the soliton vector field
  is u ∂/∂t. The soliton is an expander if the dilation constant l is positive.
* The structure extends smoothly over CP² at t = 0, where f₁ vanishes, if and only if it has the
  form (6.3) in Theorem 6.2 of arXiv:2112.09095, with smooth coefficient functions, b > 0 and c
  real. The other choices, f₂ or f₃ in place of f₁, are the same up to the names. For every b and
  c there is one local solution. The solutions for (b, c) and (b, -c) differ by an isometry, hence
  c > 0 below. For different pairs with c > 0 the solutions are different.
* Complete means that the solution exists for all t > 0.
* The volume of the orbit at t is a constant times (f₁ f₂ f₃)². Quadratic-exponential growth means
  that log (f₁ f₂ f₃) / t² has a positive limit, as for the explicit model (7.6) of the source.
* A cone is given by f_i = c_i t. The explicit shrinker is f₁ = t, f₂ = f₃ = √(9 + t²) / 2, so its
  cone is (1, 1/2, 1/2). CP² can be glued in in three ways, so the cone of the expander is this
  triple up to the order. The source expects that (1, 1/2, 1/2) itself does not occur if f₁
  vanishes at t = 0, and that the other two do (Conjecture 9.13).
* An expander with this cone is not SU(3) × Z₂-invariant, by Corollary C of the source.
-/

namespace OMA.S_arxiv_2501_05437_c2

open Filter Topology
open scoped ContDiff

/-- The product f₁ f₂ f₃. -/
def prod (f : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ := f 0 t * f 1 t * f 2 t

/-- The sum f₁² + f₂² + f₃². -/
def sumSq (f : Fin 3 → ℝ → ℝ) (t : ℝ) : ℝ := f 0 t ^ 2 + f 1 t ^ 2 + f 2 t ^ 2

/-- SU(3)-invariant closed Laplacian solitons with dilation constant l, for all t > 0. -/
def IsSoliton (l : ℝ) (f τ : Fin 3 → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    (∀ i, 0 < f i t) ∧
    HasDerivAt (fun s => 2 * prod f s) (sumSq f t) t ∧
    (∀ i, HasDerivAt (fun s => f i s ^ 2)
      (τ i t - f i t ^ 2 / prod f t * (2 * f i t ^ 2 - sumSq f t)) t) ∧
    (∀ i, HasDerivAt (fun s => τ i s - u s * f i s ^ 2) (l * f i t ^ 2) t) ∧
    τ 0 t + τ 1 t + τ 2 t = u t * sumSq f t + 2 * l * prod f t

/-- The solution closes smoothly over CP² at t = 0, with the parameters b and c. -/
def ClosesSmoothly (b c : ℝ) (f τ : Fin 3 → ℝ → ℝ) : Prop :=
  ∃ p q : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (p i) ∧ ContDiff ℝ ∞ (q i)) ∧
    ∀ t : ℝ, 0 < t →
      f 0 t = t + t ^ 3 * p 0 t ∧ f 1 t = b + t * p 1 t ∧ f 2 t = b + t * p 2 t ∧
      τ 0 t = t ^ 3 * q 0 t ∧ τ 1 t = c + t * q 1 t ∧ τ 2 t = -c + t * q 2 t

/-- f belongs to a complete soliton on the bundle over CP², with the parameters b and c. -/
def IsCompleteSoliton (l b c : ℝ) (f : Fin 3 → ℝ → ℝ) : Prop :=
  0 < b ∧ ∃ (τ : Fin 3 → ℝ → ℝ) (u : ℝ → ℝ), IsSoliton l f τ u ∧ ClosesSmoothly b c f τ

/-- Quadratic-exponential volume growth. -/
def HasQuadraticExponentialGrowth (f : Fin 3 → ℝ → ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ Tendsto (fun t => Real.log (prod f t) / t ^ 2) atTop (𝓝 k)

/-- f is asymptotic, with a negative rate r, to the cone with the coefficients a. -/
def IsAsymptoticToCone (a : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) : Prop :=
  ∃ C r : ℝ, r < 0 ∧ ∀ i, ∀ t : ℝ, 1 ≤ t → |f i t - a i * t| ≤ C * t ^ (1 + r)

/-- For every l > 0: a 1-parameter family of complete expanders with quadratic-exponential volume
growth, and a complete expander asymptotic to the cone of the explicit shrinker. -/
theorem main : ∀ l : ℝ, 0 < l →
    (∃ b c : ℝ → ℝ, Continuous b ∧ Continuous c ∧ Function.Injective (fun s => (b s, c s)) ∧
      ∀ s, 0 < c s ∧ ∃ f, IsCompleteSoliton l (b s) (c s) f ∧ HasQuadraticExponentialGrowth f) ∧
    (∃ (b c : ℝ) (f : Fin 3 → ℝ → ℝ) (a : Fin 3 → ℝ), IsCompleteSoliton l b c f ∧
      (a = ![1, 1 / 2, 1 / 2] ∨ a = ![1 / 2, 1, 1 / 2] ∨ a = ![1 / 2, 1 / 2, 1]) ∧
      IsAsymptoticToCone a f) := by
  sorry

end OMA.S_arxiv_2501_05437_c2
