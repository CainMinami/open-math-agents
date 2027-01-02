-- corrects: mo-201374
import Mathlib

namespace OMA.S_mo_201374_c2

/-! https://mathoverflow.net/questions/201374
Coordinates put the target in z = 0. The disk is centered at the origin.
The rectangles have common y-range [-b,b], width w and gap 2g.
We give implicit loci by one-dimensional quadrature. Coplanar eyes outside
the target see zero solid angle, and eyes on the target are excluded. -/

abbrev Eye := EuclideanSpace ℝ (Fin 3)

/-- Solid angle in steradians by projected area divided by squared distance,
integrated over horizontal slices [l y, r y] of the planar target. -/
noncomputable def omega (p : Eye) (b : ℝ) (l r : ℝ → ℝ) : ℝ :=
  if p 2 = 0 then 0 else
  ∫ y in -b..b, ∫ x in l y..r y,
    |p 2| / (Real.sqrt ((x - p 0)^2 + (y - p 1)^2 + (p 2)^2))^3

noncomputable def edge (p : Eye) (y x : ℝ) : ℝ :=
  let d := (y - p 1)^2 + (p 2)^2
  |p 2| * ((x - p 0) / Real.sqrt ((x - p 0)^2 + d)) / d

noncomputable def strip (p : Eye) (b : ℝ) (l r : ℝ → ℝ) : ℝ :=
  ∫ y in -b..b, edge p y (r y) - edge p y (l y)

theorem main : ∀ q : ℝ, 0 < q → ∀ R b w g : ℝ,
    0 < R → 0 < b → 0 < w → 0 < g →
    let L := fun y : ℝ => -Real.sqrt (R^2 - y^2)
    let U := fun y : ℝ => Real.sqrt (R^2 - y^2)
    ∀ p : Eye,
    (omega p R L U = q ↔ p 2 ≠ 0 ∧ strip p R L U = q) ∧
    (omega p b (fun _ => -g-w) (fun _ => -g) +
     omega p b (fun _ => g) (fun _ => g+w) = q ↔
     p 2 ≠ 0 ∧ strip p b (fun _ => -g-w) (fun _ => -g) +
     strip p b (fun _ => g) (fun _ => g+w) = q) := by sorry

end OMA.S_mo_201374_c2
