-- corrects: mo-434222
import Mathlib

/-!
Has the nodal map been studied?, https://mathoverflow.net/questions/434222
Credit: @pankajarm
Background result in the planar unit disk, on first-degree harmonic data u(x,y) = a x + b y with (a,b) ≠ 0:
such u is harmonic, and two such functions have the same nodal set {u = 0} in the open disk if and only if
their coefficient vectors are nonzero multiples of each other. So the nodal map is injective on the
projectivized space of degree-one data. The literature question itself, general Hölder data, higher
dimensions and continuity of the nodal map are not covered.
-/

namespace OMA.S_mo_434222_c2

def Disk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

def Harmonic (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Disk ∧ ∀ p ∈ Disk,
    deriv (deriv (fun x : ℝ => u (x, p.2))) p.1 +
      deriv (deriv (fun y : ℝ => u (p.1, y))) p.2 = 0

def Nodes (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) := {p ∈ Disk | u p = 0}

def linearData (a b : ℝ) : ℝ × ℝ → ℝ := fun p => a * p.1 + b * p.2

theorem main :
    ∀ a b c d : ℝ, (a, b) ≠ (0, 0) → (c, d) ≠ (0, 0) →
      Harmonic (linearData a b) ∧
      (Nodes (linearData a b) = Nodes (linearData c d) ↔
        ∃ l : ℝ, l ≠ 0 ∧ c = l * a ∧ d = l * b) := by sorry

end OMA.S_mo_434222_c2
