-- corrects: arxiv-2506.23498
import Mathlib

/-!
# An infinite staircase for a convex toric domain of infinite complexity

Source: https://arxiv.org/abs/2506.23498 (version 2), Section 1.3, Question 1.3.1: "Is there any Ω
with an infinite weight expansion that has an infinite staircase?"

**What was wrong.** The statement was the warm-up lemma on summable sequences of the source, which
is proved there. Toric domains did not appear.

**What changed.** The question is stated, as an existence claim. The source does not say which
answer it expects. A proof that no such Ω exists answers the question as well.

Notes.
* Ω is a compact convex set with interior points in the quadrant x ≥ 0, y ≥ 0, without any other
  condition. X_Ω is the set of all (z₁, z₂) in ℂ² with (π |z₁|², π |z₂|²) in Ω.
* By Section 2.1 of the source, the weight expansion is finite if and only if Ω is rational: a
  polygon all of whose edges have rational slopes (vertical edges included). Equivalently, Ω is a
  finite intersection of half-planes m x + n y ≤ r with integers m, n and real r.
* c(a) is the infimum of the numbers l > 0 such that the ellipsoid E(1, a) embeds symplectically
  in l X_Ω (equation (1.1.1)). Here l X_Ω is X_Ω with the symplectic form multiplied by l, which
  is the toric domain of l Ω. The embeddings below go from the interior to the interior. This does
  not change the infimum.
* Infinite staircase means that c has infinitely many points where it is not smooth. The function
  is considered for a ≥ 1, as in the source. The point a = 1 plays no role.
* Rational Ω must be excluded: the ball has an infinite staircase. The source proves that there is
  no infinite staircase if the boundary of Ω has a smooth point with positive curvature, or if Ω
  has no edge with rational slope.
-/

namespace OMA.S_arxiv_2506_23498_c2

open scoped ContDiff

/-- The toric domain of Ω. -/
def toricDomain (Ω : Set (ℝ × ℝ)) : Set (ℂ × ℂ) :=
  {z | (Real.pi * ‖z.1‖ ^ 2, Real.pi * ‖z.2‖ ^ 2) ∈ Ω}

/-- The ellipsoid E(1, a). -/
def ellipsoid (a : ℝ) : Set (ℂ × ℂ) :=
  {z | Real.pi * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 / a) ≤ 1}

/-- The standard symplectic form on ℂ². -/
def symplecticForm (v w : ℂ × ℂ) : ℝ :=
  (v.1.re * w.1.im - v.1.im * w.1.re) + (v.2.re * w.2.im - v.2.im * w.2.re)

/-- There is a symplectic embedding of the open set U into the open set V. -/
def SymplecticallyEmbeds (U V : Set (ℂ × ℂ)) : Prop :=
  ∃ f : ℂ × ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ f U ∧ Set.InjOn f U ∧ Set.MapsTo f U V ∧
    ∀ z ∈ U, ∀ v w, symplecticForm (fderiv ℝ f z v) (fderiv ℝ f z w) = symplecticForm v w

/-- The ellipsoid embedding function of the toric domain of Ω. -/
noncomputable def embeddingFunction (Ω : Set (ℝ × ℝ)) (a : ℝ) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ SymplecticallyEmbeds (interior (ellipsoid a))
    (interior (toricDomain ((fun p : ℝ × ℝ => (l * p.1, l * p.2)) '' Ω)))}

/-- Compact convex sets with interior points in the closed quadrant. -/
def IsConvexRegion (Ω : Set (ℝ × ℝ)) : Prop :=
  IsCompact Ω ∧ Convex ℝ Ω ∧ (interior Ω).Nonempty ∧ ∀ p ∈ Ω, 0 ≤ p.1 ∧ 0 ≤ p.2

/-- Finite weight expansion: Ω is a finite intersection of half-planes with integer normals. -/
def IsRational (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ H : Finset (ℤ × ℤ × ℝ), Ω = {p | ∀ h ∈ H, (h.1 : ℝ) * p.1 + (h.2.1 : ℝ) * p.2 ≤ h.2.2}

/-- The embedding function has infinitely many points where it is not smooth. -/
def HasInfiniteStaircase (Ω : Set (ℝ × ℝ)) : Prop :=
  {a : ℝ | 1 < a ∧ ¬ ContDiffAt ℝ ∞ (embeddingFunction Ω) a}.Infinite

/-- There is a region with infinite weight expansion that has an infinite staircase. -/
theorem main : ∃ Ω : Set (ℝ × ℝ), IsConvexRegion Ω ∧ ¬ IsRational Ω ∧ HasInfiniteStaircase Ω := by
  sorry

end OMA.S_arxiv_2506_23498_c2
