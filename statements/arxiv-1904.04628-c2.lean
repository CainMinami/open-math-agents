-- corrects: arxiv-1904.04628
import Mathlib

/-!
The Hantzsche-Wendt group is not left-orderable, https://arxiv.org/abs/1904.04628
Credit: @pankajarm
The question is the L-space conjecture: for a rational homology 3-sphere, left-orderable fundamental group, not an
L-space, and a co-orientable taut foliation should be equivalent. `main` proves the group side for the flat rational
homology sphere of Hantzsche and Wendt: any group with two nontrivial elements `x, y` satisfying
`x y² x⁻¹ y² = 1` and `y x² y⁻¹ x² = 1` is not left-orderable, in particular the group with this presentation
(the fundamental group of that manifold), in which `x` and `y` are nontrivial.
Partial answer: one instance of the direction "L-space implies not left-orderable"; that this group is `π₁` of the
manifold, the Floer homology and the foliations are not covered. Its non-orderability is a known fact from the
literature on orderable groups (the proof is the usual positive-cone argument).
-/

namespace OMA.S_arxiv_1904_04628_c2

/-- Left-orderable group (as in the parent statement). -/
def IsLeftOrderable (G : Type) [Group G] : Prop :=
  ∃ order : LinearOrder G, letI := order
  ∀ (a : G) {b c : G}, b < c → a * b < a * c

/-- The two relators of the Hantzsche-Wendt group in the free group on `x = of 0`, `y = of 1`. -/
def hwRels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 ^ 2 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 ^ 2,
   FreeGroup.of 1 * FreeGroup.of 0 ^ 2 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 ^ 2}

/-- The Hantzsche-Wendt group. -/
abbrev HW : Type := PresentedGroup hwRels

theorem main :
    (∀ (G : Type) [Group G] (x y : G), x ≠ 1 → y ≠ 1 →
      x * y ^ 2 * x⁻¹ * y ^ 2 = 1 → y * x ^ 2 * y⁻¹ * x ^ 2 = 1 → ¬ IsLeftOrderable G) ∧
    (PresentedGroup.of 0 : HW) ≠ 1 ∧ (PresentedGroup.of 1 : HW) ≠ 1 ∧ ¬ IsLeftOrderable HW := by sorry

end OMA.S_arxiv_1904_04628_c2
