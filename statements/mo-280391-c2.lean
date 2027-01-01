-- corrects: mo-280391
import Mathlib

/-!
# Covering a space by cones
https://mathoverflow.net/questions/280391

The question leaves aperture unspecified. We give a sharp universal bound
using solid circular cones of half-angle arccos (1/3). Only the vertices
must belong to X. The lower bound for open X allows even wider cones,
with arbitrary half-angle strictly below π/2.
-/
namespace OMA.S_mo_280391_c2
open scoped RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cone {n : ℕ} (v d : E n) (c : ℝ) : Set (E n) :=
  {x | c * ‖d‖ * ‖x - v‖ ≤ ⟪d, x - v⟫}

theorem main :
    ∀ (n : ℕ) [NeZero n] (X : Set (E n)),
      IsConnected X → Bornology.IsBounded X →
      (IsOpen X ∨ Nonempty (ChartedSpace (EuclideanHalfSpace n) X)) →
      (∃ a ∈ X, ∃ b ∈ X, ∃ d : E n, d ≠ 0 ∧
        X ⊆ cone a d (1/3) ∪ cone b (-d) (1/3)) ∧
      (IsOpen X → ∀ v ∈ X, ∀ d : E n, d ≠ 0 → ∀ c : ℝ, 0 < c →
        ¬ X ⊆ cone v d c) := by
  sorry

end OMA.S_mo_280391_c2
