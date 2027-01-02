-- corrects: mo-265318
import Mathlib

/-!
An inequality about the volume of convex body, https://mathoverflow.net/questions/265318
Credit: @pankajarm
The question (Feng Wang) asks whether `∫₀¹ a(t) dt ≥ n! 2^n / (n+1)^(n+1)` for every convex body `Ω` with
barycenter `0`, where `a(t) = vol(tΩ ∩ -(2-t)Ω) / vol(Ω)`.
This is a partial answer. Part 1: if `-Ω ⊆ κΩ` with `κ ≥ 1`, then
`∫₀¹ a(t) dt ≥ (2^(n+1)/(κ+1)^n - 1/κ^n) / (n+1)`, in every dimension.
Part 2: the conjectured inequality holds in every dimension `n ≥ 2` for every convex body with `-Ω ⊆ (4/3)Ω`; this
includes all centrally symmetric bodies. The barycenter hypothesis is not needed for these bodies.
Bodies that are less symmetric than that (for example triangles) stay open here.
-/

namespace OMA.S_mo_265318_c2

open MeasureTheory Pointwise

/-- The normalized volume `a(t) = vol(tΩ ∩ -(2-t)Ω) / vol(Ω)` of the question. -/
noncomputable def a {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ :=
  volume.real ((t • Ω) ∩ ((-(2 - t)) • Ω)) / volume.real Ω

theorem main :
    (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (κ : ℝ),
      Convex ℝ Ω → IsCompact Ω → (interior Ω).Nonempty → 1 ≤ κ → -Ω ⊆ κ • Ω →
      (2 ^ (n + 1) / (κ + 1) ^ n - 1 / κ ^ n) / (n + 1) ≤ ∫ t in (0 : ℝ)..1, a Ω t) ∧
    (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))), 2 ≤ n →
      Convex ℝ Ω → IsCompact Ω → (interior Ω).Nonempty → -Ω ⊆ (4 / 3 : ℝ) • Ω →
      (n.factorial : ℝ) * 2 ^ n / (n + 1) ^ (n + 1) ≤ ∫ t in (0 : ℝ)..1, a Ω t) := by sorry

end OMA.S_mo_265318_c2
