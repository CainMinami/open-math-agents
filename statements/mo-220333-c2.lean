-- corrects: mo-220333
import Mathlib

/-!
https://mathoverflow.net/questions/220333

Discrete time. In the observed word at times 0 through n, each maximal
nonempty block of hits is one visit, including blocks cut by either endpoint.
Its start is either an initial hit or an outside-to-inside transition.
For a nontrivial set we give both the frequency of visit starts and the
arithmetic mean of the observed visit lengths. Transition frequencies
themselves also cover null and conull sets.
-/
namespace OMA.S_mo_220333_c2
open MeasureTheory Filter
noncomputable section
variable {X : Type}

def hits (T : X → X) (A : Set X) (x : X) (n : ℕ) : ℝ :=
  birkhoffSum T (A.indicator (fun _ => (1 : ℝ))) n x

def entries (T : X → X) (A : Set X) : Set X := (T ⁻¹' A) \ A

def visits (T : X → X) (A : Set X) (x : X) (n : ℕ) : ℝ :=
  A.indicator (fun _ => (1 : ℝ)) x + hits T (entries T A) x n

theorem main : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (A : Set X), Ergodic T μ → MeasurableSet A →
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ => hits T (entries T A) x n / n) atTop
      (nhds (μ.real (entries T A)))) ∧
    (μ A ≠ 0 → μ Aᶜ ≠ 0 →
      0 < μ.real (entries T A) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => hits T A x (n+1) / visits T A x n)
        atTop (nhds (μ.real A / μ.real (entries T A)))) := by sorry
end
end OMA.S_mo_220333_c2
