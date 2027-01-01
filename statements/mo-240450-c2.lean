-- corrects: mo-240450
import Mathlib

/-!
MathOverflow 240450 asks for methods of estimating E[X; A] and allows the
statistician to choose A. This is a finite-sample answer to that option.
Use the largest rounded absolute observation in a pilot sample, with one
extra unit to ensure positive radius. On independent fresh data, average
the observations with values outside A replaced by zero. The confidence
interval has observable half-width t times the pilot radius.
-/
namespace OMA.S_mo_240450_c2
open MeasureTheory
noncomputable section

def sample (μ : Measure ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => μ)

def radius {m : ℕ} (x : Fin m → ℝ) : ℕ :=
  Finset.univ.sup (fun i => ⌈|x i|⌉₊) + 1

def band (k : ℕ) : Set ℝ := Set.Icc (-(k : ℝ)) k

def trimmed (k : ℕ) : ℝ → ℝ := (band k).indicator id

def estimate {n : ℕ} (k : ℕ) (y : Fin n → ℝ) : ℝ :=
  (∑ i, trimmed k (y i)) / n

theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m n : ℕ), 0 < m → 0 < n → ∀ p t : ℝ, 0 < p → p < 1 → 0 < t →
    ((sample μ m).prod (sample μ n))
      {z | μ.real (band (radius z.1)) < p ∨
        t * (radius z.1 : ℝ) ≤
          |estimate (radius z.1) z.2 - ∫ u, trimmed (radius z.1) u ∂μ|} ≤
      ENNReal.ofReal (p ^ m + 1 / (n * t ^ 2)) := by sorry

end
end OMA.S_mo_240450_c2
