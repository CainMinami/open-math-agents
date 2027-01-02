-- corrects: mo-315059
import Mathlib

/-!
A combinatorial gadget for smoothly slice knots, https://mathoverflow.net/questions/315059
Credit: @pankajarm
Partial answer: the classical ribbon criterion is a three-dimensional certificate for smooth sliceness.
If a knot `K` bounds a smoothly immersed disk `f` in 3-space whose double points are all of ribbon type (each pair of
distinct points with the same image has one point in a compact set `A` inside the open disk and the other in a
closed set `B` disjoint from `A`), then `K` bounds a smooth neatly embedded disk in the upper half of 4-space, and this disk can be
chosen to lie over `f`, that is, to have the form `u ↦ (f u, h u)`. The converse (the slice-ribbon conjecture) and an algorithm
that finds `f` from a knot diagram are not treated.
-/

namespace OMA.S_mo_315059_c2

/-- The plane containing the parameter disk. -/
abbrev Plane := ℝ × ℝ

/-- Three-dimensional space. -/
abbrev Space := ℝ × ℝ × ℝ

/-- The closed unit disk. -/
def disk : Set Plane := {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1}

/-- The open unit disk. -/
def openDisk : Set Plane := {u | u.1 ^ 2 + u.2 ^ 2 < 1}

/-- The unit circle, which parametrizes knots. -/
def circle : Set Plane := {u | u.1 ^ 2 + u.2 ^ 2 = 1}

/-- `f` is a smoothly immersed disk in 3-space with boundary `K` and only ribbon double points: for every pair of
distinct points of the disk with the same image, one lies in `A` (compact, inside the open disk) and
the other in `B` (closed, disjoint from `A`). -/
structure IsRibbonDisk (K : Plane → Space) (f : Plane → Space) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  immersion : ∀ u ∈ disk, Function.Injective (fderiv ℝ f u)
  boundary : Set.EqOn f K circle
  knot : Set.InjOn K circle
  ribbon : ∃ A B : Set Plane, IsCompact A ∧ A ⊆ openDisk ∧ IsClosed B ∧ Disjoint A B ∧
    ∀ u ∈ disk, ∀ v ∈ disk, u ≠ v → f u = f v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)

/-- `F` is a smooth neatly embedded disk in the upper half `{(x, t) | 0 ≤ t}` of 4-space with boundary `K` at height
`t = 0`: injective and immersive on the closed disk, of positive height on the open disk, and
transverse to the boundary hyperplane along the circle. -/
structure IsSliceDisk (K : Plane → Space) (F : Plane → Space × ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) F
  injective : Set.InjOn F disk
  immersion : ∀ u ∈ disk, Function.Injective (fderiv ℝ F u)
  boundary : ∀ u ∈ circle, F u = (K u, 0)
  interior : ∀ u ∈ openDisk, 0 < (F u).2
  neat : ∀ u ∈ circle, fderiv ℝ (fun v => (F v).2) u ≠ 0

theorem main : ∀ (K f : Plane → Space), IsRibbonDisk K f →
    ∃ h : Plane → ℝ, IsSliceDisk K (fun u => (f u, h u)) := by sorry

end OMA.S_mo_315059_c2
