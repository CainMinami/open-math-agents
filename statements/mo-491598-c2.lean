-- corrects: mo-491598
import Mathlib

/-!
MathOverflow 491598 asks for the extreme points of the real James and James tree balls.
We give a finite segment criterion. At each coordinate, express its unit mass exactly
as a finite combination of weighted disjoint segment indicators. The infimum of the
total slack of these expressions must be zero. This uses only finite sums of entries
of the candidate and does not require a partition attaining the norm.

We use the coefficient models of the spaces. On the line, gaps between disjoint
intervals can be filled by extra intervals, which only increase the sum of squares.
On the binary tree we use finite paths in the prefix order. The finite-norm model
agrees with the completion model: if tails beyond finite levels did not tend to zero
in norm, one could successively choose families in disjoint level bands with energies
bounded below by a fixed positive constant, contradicting the finite norm.
-/

namespace OMA.S_mo_491598_c2
noncomputable section

variable {ι : Type}

/-- A finite family of pairwise disjoint nonempty order segments. -/
def admissible (R : ι → ι → Prop) (P : Finset (Finset ι)) : Prop :=
  (∀ S ∈ P, ∃ a b, R a b ∧ ∀ j, j ∈ S ↔ R a j ∧ R j b) ∧
  ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T

/-- All finite segment energies must be at most one. -/
def segmentBall (R : ι → ι → Prop) : Set (ι → ℝ) :=
  {x | ∀ P, admissible R P → ∑ S ∈ P, (∑ j ∈ S, x j) ^ 2 ≤ 1}

def jamesBall : Set (ℕ → ℝ) := segmentBall (· ≤ ·)

def treeBall : Set (List Bool → ℝ) := segmentBall List.IsPrefix

/-- A finitely supported coefficient vector and the Euclidean length of its
segment weights. The weights are arbitrary real numbers. -/
def blockTest (R : ι → ι → Prop) (u : ι →₀ ℝ) (b : ℝ) : Prop :=
  ∃ (P : Finset (Finset ι)) (w : Finset ι → ℝ), admissible R P ∧
    u = ∑ S ∈ P, w S • (∑ j ∈ S, Finsupp.single j (1 : ℝ)) ∧
    b = Real.sqrt (∑ S ∈ P, w S ^ 2)

/-- Each generator records a block test and its slack at x. Cone hull means
finite nonnegative combinations, so the last component adds the weighted slacks. -/
def slackCone (R : ι → ι → Prop) (x : ι → ℝ) : PointedCone ℝ ((ι →₀ ℝ) × ℝ) :=
  PointedCone.hull ℝ {p | ∃ u b, blockTest R u b ∧
    p = (u, b - |Finsupp.linearCombination ℝ x u|)}

/-- Every coordinate admits exact finite representations of arbitrarily small cost. -/
def zeroCost (R : ι → ι → Prop) (x : ι → ℝ) : Prop :=
  ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, t < ε ∧
    (Finsupp.single i (1 : ℝ), t) ∈ slackCone R x

theorem main :
    jamesBall.extremePoints ℝ = {x ∈ jamesBall | zeroCost (· ≤ ·) x} ∧
    treeBall.extremePoints ℝ = {x ∈ treeBall | zeroCost List.IsPrefix x} := by sorry

end
end OMA.S_mo_491598_c2
