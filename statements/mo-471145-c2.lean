-- corrects: mo-471145
import Mathlib

/-!
MathOverflow 471145.  We take the maximal domain of separate ordinary
L² convergence of the two series (no absolute convergence requirement).
The test uses uniform control of finite truncations in the graph norm,
or in the ambient norm on the kernel. Index zero denotes coefficient a₁.
-/
namespace OMA.S_mo_471145_c2
open MeasureTheory Filter Topology
noncomputable abbrev H := Lp ℝ 2 (volume : Measure ℝ)
noncomputable def shift (t : ℝ) : H →L[ℝ] H :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x + t)
    (measurePreserving_add_right volume t)).toContinuousLinearMap

noncomputable def trunc (a : ℕ → ℝ) (N : ℕ) : H →L[ℝ] H × H :=
  ∑ n ∈ Finset.range N, a n • ((shift (n + 1 : ℝ)).prod (shift (-(n + 1 : ℝ))))

def graph (a : ℕ → ℝ) : Set (H × H) :=
  {p | ∃ q : H × H, Tendsto (fun n => trunc a n p.1) atTop (𝓝 q) ∧ q.1 + q.2 = p.2}

def kernel (a : ℕ → ℝ) : Set H := {f | (f, (0 : H)) ∈ graph a}

theorem main : ∀ a : ℕ → ℝ, ¬ Summable (fun n => |a n|) →
    (IsClosed (graph a) ↔ ∃ C : ℝ, ∀ p ∈ graph a, ∀ N, ‖trunc a N p.1‖ ≤ C * ‖p‖) ∧
    (IsClosed (kernel a) ↔ ∃ C : ℝ, ∀ f ∈ kernel a, ∀ N, ‖trunc a N f‖ ≤ C * ‖f‖) := by
  sorry
end OMA.S_mo_471145_c2
