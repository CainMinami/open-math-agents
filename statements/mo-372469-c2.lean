-- corrects: mo-372469
import Mathlib

/-!
# Exact law of the angle under a Gaussian projection
https://mathoverflow.net/questions/372469

The matrix is represented by its rows. The law on the right uses just two
independent standard normals Gᵢ,Hᵢ per row. The projected coordinates have
the representation (a Gᵢ, b Gᵢ + c Hᵢ), including c = 0 for collinear inputs.
The angle formula uses Lean's total division on zero images.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_372469_c2

noncomputable def theta {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  Real.arccos ((∑ i, u i * v i) /
    (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2)))

noncomputable def rows (n m : ℕ) (v : ℝ≥0) : Measure (Fin n → Fin m → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 v

theorem main : ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (x y : Fin m → ℝ), x ≠ 0 → y ≠ 0 →
    let v : ℝ≥0 := (m : ℝ≥0)⁻¹
    let a := Real.sqrt ((v : ℝ) * ∑ j, x j ^ 2)
    let b := (v : ℝ) * (∑ j, x j * y j) / a
    let c := Real.sqrt ((v : ℝ) * (∑ j, y j ^ 2) - b ^ 2)
    (rows n m v).map (fun W =>
      theta (fun i => ∑ j, W i j * x j) (fun i => ∑ j, W i j * y j)) =
    (rows n 2 1).map (fun Z =>
      theta (fun i => a * Z i 0) (fun i => b * Z i 0 + c * Z i 1)) := by
  sorry

end OMA.S_mo_372469_c2
