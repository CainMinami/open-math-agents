-- corrects: mo-450236
import Mathlib

/-!
MathOverflow 450236 asks for two distinct embedding curvatures from the
distance matrix of an arbitrary four-point metric. We ask even for an
unrestricted pair of functions of the six entries. A negative answer rules
out explicit formulas as well. The generic case mentioned in the linked
discussion is distinct from this universal question.

The finite models use Cartesian coordinates, unit sphere coordinates and
upper unit hyperboloid coordinates. For inverse radius s, their curved
distance equations use cos and cosh on their injective ranges. At minus
infinity we use the four-point criterion for isometric embedding in a real
tree (on four points the largest opposite-pair sum must occur twice).
-/

namespace OMA.S_mo_450236_c2

abbrev Distances := Fin 4 → Fin 4 → ℝ

def IsFourMetric (d : Distances) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, i ≠ j → 0 < d i j) ∧
  (∀ i j, d i j = d j i) ∧ (∀ i j k, d i k ≤ d i j + d j k)

def treeModel (d : Distances) : Prop :=
  ∀ i j k l, d i j + d k l ≤ max (d i k + d j l) (d i l + d j k)

def flatModel (d : Distances) : Prop :=
  ∃ x y : Fin 4 → ℝ, ∀ i j,
    (x i - x j)^2 + (y i - y j)^2 = d i j ^ 2

def sphereModel (d : Distances) (s : ℝ) : Prop :=
  ∃ x y z : Fin 4 → ℝ, ∀ i j, s * d i j ≤ Real.pi ∧
    x i * x j + y i * y j + z i * z j = Real.cos (s * d i j)

def hyperbolicModel (d : Distances) (s : ℝ) : Prop :=
  ∃ t x y : Fin 4 → ℝ, (∀ i, 0 < t i) ∧ ∀ i j,
    t i * t j - x i * x j - y i * y j = Real.cosh (s * d i j)

def embeds (d : Distances) (K : WithBot ℝ) : Prop :=
  (K = ⊥ ∧ treeModel d) ∨ (K = ↑(0 : ℝ) ∧ flatModel d) ∨
  (∃ s : ℝ, 0 < s ∧ K = ↑(s^2) ∧ sphereModel d s) ∨
  (∃ s : ℝ, 0 < s ∧ K = ↑(-(s^2)) ∧ hyperbolicModel d s)

theorem main : ∃ f g : Distances → WithBot ℝ, ∀ d, IsFourMetric d →
    f d ≠ g d ∧ embeds d (f d) ∧ embeds d (g d) := by sorry

end OMA.S_mo_450236_c2
