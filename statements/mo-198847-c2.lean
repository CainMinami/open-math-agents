-- corrects: mo-198847
import Mathlib

/-!
# Neighborly family of coins

Source: https://mathoverflow.net/questions/198847
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

Question 1 asks whether six identical coins can touch pairwise in Euclidean three-space.
The revised definition uses thin coins. The post deletes the earlier flat-disk definition.

A coin is an isometric image of the closed cylinder `B₁² × B_ε¹` in `ℝ³`. All six coins
have radius one and the same positive half-thickness `ε`, and each may be placed
independently. Two coins touch if they intersect and their ambient interiors are disjoint.
A single point of contact suffices.

`main` states the proposed impossibility for all sufficiently small positive `ε`.
There is a threshold `ε₀ > 0` such that for every `0 < ε < ε₀` no such arrangement exists.
Question 2 on the maximum number of coins in higher dimensions is separate.
-/

namespace OMA.S_mo_198847_c2

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The standard closed unit 2-disk `{x² + y² ≤ 1, z = 0}` in `ℝ³`. -/
def stdDisk : Set E3 := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ p 2 = 0}

/-- The standard thin coin `B₁² × B_ε¹ = {x² + y² ≤ 1, |z| ≤ ε}` in `ℝ³`. -/
def stdThinCoin (ε : ℝ) : Set E3 := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ |p 2| ≤ ε}

/-- An isometric copy of the flat disk from the deleted definition, unused by `main`. -/
def IsDiskCoin (D : Set E3) : Prop :=
  ∃ g : E3 → E3, Isometry g ∧ D = g '' stdDisk

/-- A coin of half-thickness `ε` is an isometric copy of `B₁² × B_ε¹` in `ℝ³`. -/
def IsThinCoin (ε : ℝ) (C : Set E3) : Prop :=
  ∃ g : E3 → E3, Isometry g ∧ C = g '' stdThinCoin ε

theorem main :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ¬ ∃ C : Fin 6 → Set E3, (∀ i, IsThinCoin ε (C i)) ∧
        ∀ i j, i ≠ j → (C i ∩ C j).Nonempty ∧
          Disjoint (interior (C i)) (interior (C j))) := by
  sorry

end OMA.S_mo_198847_c2
