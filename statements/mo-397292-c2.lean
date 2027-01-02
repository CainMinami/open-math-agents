-- corrects: mo-397292
import Mathlib

/-!
A sufficient condition for MathOverflow 397292, with p = ∞.
On the unit interval with Neumann boundary conditions, the ground state
is characterized by the strictly positive eigenfunction (regular
Sturm–Liouville problem). We choose its positive, L²-normalized representative.
Values of the functions outside the interval are immaterial.
-/
namespace OMA.S_mo_397292_c2
open MeasureTheory Filter Set Topology
open scoped ENNReal

def Ground (V u : ℝ → ℝ) : Prop :=
  ContinuousOn V (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 < u x) ∧
  (∫ x in Icc (0 : ℝ) 1, u x ^ 2) = 1 ∧
  ∃ (E : ℝ) (d : ℝ → ℝ), d 0 = 0 ∧ d 1 = 0 ∧
    ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (d x) x ∧
      HasDerivAt d ((V x - E) * u x) x

theorem main : ∀ (V : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (u : ℝ → ℝ) (v : ℕ → ℝ → ℝ),
    Ground V u → (∀ n, Ground (W n) (v n)) →
    TendstoUniformlyOn W V atTop (Icc 0 1) →
    Tendsto (fun n => eLpNorm (fun x => v n x - u x) ∞
      (volume.restrict (Icc 0 1))) atTop (𝓝 0) := by sorry

end OMA.S_mo_397292_c2
