-- corrects: mo-375339
import Mathlib

/-!
# Non-degenerate subsets of the plane similar to all their affine images

Source: https://mathoverflow.net/questions/375339

The question asks which subsets of the plane are similar to all their affine images,
listing the parabola (and its complement / connected components of its complement)
together with four "degenerate" families (subsets of a line, supersets of the complement
of a line, an open half-plane together with any subset of its boundary, and products of
a line with any subset of a line), and asks whether there are other non-degenerate examples.

We formalize this question by asserting the existence of a subset `S ⊆ ℝ × ℝ` that is
similar to all of its invertible affine images, yet is neither one of the four degenerate
families nor an affine image of the parabola, its complement, or a connected component
of its complement.
-/

namespace OMA.S_mo_375339_c2

/-- The affine map `(x, y) ↦ (a x + b y + e, c x + d y + f)`. -/
def aff (a b c d e f : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun p => (a * p.1 + b * p.2 + e, c * p.1 + d * p.2 + f)

/-- Squared Euclidean distance on `ℝ × ℝ`. -/
def distSq (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- A similarity of the Euclidean plane is a bijection scaling all distances by a positive factor `r`. -/
def IsSimilarity (T : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Function.Bijective T ∧ ∃ r : ℝ, 0 < r ∧ ∀ p q : ℝ × ℝ, distSq (T p) (T q) = r ^ 2 * distSq p q

/-- `S` is similar to all of its invertible affine images. -/
def IsAffinelySelfSimilar (S : Set (ℝ × ℝ)) : Prop :=
  ∀ a b c d e f : ℝ, a * d - b * c ≠ 0 →
    ∃ T : ℝ × ℝ → ℝ × ℝ, IsSimilarity T ∧ T '' S = aff a b c d e f '' S

/-- The line `α x + β y = γ`. -/
def Line (α β γ : ℝ) : Set (ℝ × ℝ) :=
  {p | α * p.1 + β * p.2 = γ}

/-- The open half-plane `α x + β y > γ`. -/
def OpenHalfPlane (α β γ : ℝ) : Set (ℝ × ℝ) :=
  {p | α * p.1 + β * p.2 > γ}

/-- The closed half-plane `α x + β y ≥ γ`. -/
def ClosedHalfPlane (α β γ : ℝ) : Set (ℝ × ℝ) :=
  {p | α * p.1 + β * p.2 ≥ γ}

/-- The four degenerate families listed in the question. -/
def IsDegenerate (S : Set (ℝ × ℝ)) : Prop :=
  (∃ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ S ⊆ Line α β γ) ∨
  (∃ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ (Line α β γ)ᶜ ⊆ S) ∨
  (∃ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ OpenHalfPlane α β γ ⊆ S ∧ S ⊆ ClosedHalfPlane α β γ) ∨
  (∃ v : ℝ × ℝ, v ≠ (0, 0) ∧ ∀ p ∈ S, ∀ t : ℝ, (p.1 + t * v.1, p.2 + t * v.2) ∈ S)

/-- The parabola examples listed in the question (parabola, its complement, or a component of its complement). -/
def IsParabolaExample (S : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c d e f : ℝ, a * d - b * c ≠ 0 ∧
    (S = aff a b c d e f '' {p | p.2 = p.1 ^ 2} ∨
     S = aff a b c d e f '' {p | p.2 ≠ p.1 ^ 2} ∨
     S = aff a b c d e f '' {p | p.2 > p.1 ^ 2} ∨
     S = aff a b c d e f '' {p | p.2 < p.1 ^ 2})

theorem main :
    ∃ S : Set (ℝ × ℝ), IsAffinelySelfSimilar S ∧ ¬ IsDegenerate S ∧ ¬ IsParabolaExample S := by
  sorry

end OMA.S_mo_375339_c2
