-- corrects: mo-343476
import Mathlib

/-!
MathOverflow 343476, the series in Lan's Theorem 2.1.
We group the coordinates of Z × Z as (x,x'), (t,t') and index from zero.
Only unit L² norms of the spatial basis vectors are needed. We prove
summability with the absolute value inside the integral, and convergence in L¹.
-/
namespace OMA.S_mo_343476_c2

open MeasureTheory

def term {X T : Type} (φ : ℕ → X → ℝ) (a : ℕ → T → ℝ)
    (C : T × T → ℝ) (n : ℕ) (z : (X × X) × (T × T)) : ℝ :=
  (φ n z.1.1 * φ n z.1.2) * ((a n z.2.1 * a n z.2.2) * C z.2)

theorem main : ∀ (X T : Type) [MeasurableSpace X] [MeasurableSpace T]
    (μ : Measure X) (ν : Measure T) [IsFiniteMeasure μ] [SigmaFinite ν]
    (φ : ℕ → X → ℝ) (a : ℕ → T → ℝ) (C : T × T → ℝ),
    (∀ n, MemLp (φ n) 2 μ) → (∀ n, (∫ x, φ n x ^ 2 ∂μ) = 1) →
    (∀ n, MemLp (a n) 2 ν) → Summable (fun n => ∫ t, a n t ^ 2 ∂ν) →
    MemLp C 2 (ν.prod ν) →
    let ρ := (μ.prod μ).prod (ν.prod ν)
    ∃ h : ∀ n, Integrable (term φ a C n) ρ,
      Summable (fun n => ∫ z, |term φ a C n z| ∂ρ) ∧
      Summable (fun n => (h n).toL1 (term φ a C n)) := by sorry

end OMA.S_mo_343476_c2
