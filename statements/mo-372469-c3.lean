-- corrects: mo-372469-c2
import Mathlib

/-!
# Exact distribution and expectation of the angle under a Gaussian projection

Original question: https://mathoverflow.net/questions/372469

Given positive integers `m` and `n`, an `n × m` matrix `W` with i.i.d. `N(0, 1/m)` entries,
and nonzero deterministic vectors `x, y ∈ ℝ^m`, let `θ_W(x, y)` be the angle between `Wx`
and `Wy`. The previous edition `mo-372469-c2` reduced the matrix projection to two
independent standard normals per row without determining the resulting probability law or
expectation of `θ_W(x, y)`. This edition reuses the `theta` and `rows` definitions from
`mo-372469-c2` and states both the exact probability distribution of `θ_W(x, y)` (Dirac
atoms for collinear inputs, the explicit two-point law for `n = 1`, and the explicit
Lebesgue probability density on `(0, π)` for `n ≥ 2`) and the exact expectation
`𝔼[θ_W(x, y)] = θ(x, y)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_372469_c3

noncomputable def theta {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  Real.arccos ((∑ i, u i * v i) /
    (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2)))

noncomputable def rows (n m : ℕ) (v : ℝ≥0) : Measure (Fin n → Fin m → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 v

noncomputable def anglePDF (n : ℕ) (α θ : ℝ) : ℝ :=
  if θ ∈ Set.Ioo 0 Real.pi then
    ((n : ℝ) - 1) / Real.pi * (Real.sin α) ^ n * (Real.sin θ) ^ (n - 2) *
      ∫ ψ in Set.Ioo 0 (Real.pi / 2),
        (Real.sin ψ) ^ (n - 1) / (1 - Real.cos α * Real.cos θ * Real.sin ψ) ^ n
  else 0

noncomputable def angleLaw (n : ℕ) (α : ℝ) : Measure ℝ :=
  if α = 0 then Measure.dirac 0
  else if α = Real.pi then Measure.dirac Real.pi
  else if n = 1 then
    ENNReal.ofReal (1 - α / Real.pi) • Measure.dirac 0 +
      ENNReal.ofReal (α / Real.pi) • Measure.dirac Real.pi
  else
    volume.withDensity (fun θ => ENNReal.ofReal (anglePDF n α θ))

theorem main : ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (x y : Fin m → ℝ), x ≠ 0 → y ≠ 0 →
    let v : ℝ≥0 := (m : ℝ≥0)⁻¹
    let μ := rows n m v
    let θW : (Fin n → Fin m → ℝ) → ℝ := fun W =>
      theta (fun i => ∑ j, W i j * x j) (fun i => ∑ j, W i j * y j)
    μ.map θW = angleLaw n (theta x y) ∧
    ∫ W, θW W ∂μ = theta x y := by
  sorry

end OMA.S_mo_372469_c3
