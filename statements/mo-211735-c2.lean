-- corrects: mo-211735
import Mathlib

/-!
https://mathoverflow.net/questions/211735
We characterize real pointwise algebras of locally essentially bounded
measurable functions on the real line (including all continuous functions),
without assuming a unit or any topological closure. The other factor ranges
over all compactly supported L¹ kernels, written on arbitrary windows [-N,N]
and extended by zero. This convention accommodates unbounded polynomials.

One countable family of bounded continuous profiles per window works for
every algebra. Only their moving averages are needed, combined by binary
series with arbitrary repetitions and no conditions on the index sequence.
The sum must belong to the algebra even when it is not closed.
-/
namespace OMA.S_mo_211735_c2
open MeasureTheory
open scoped ENNReal
noncomputable section

abbrev win (N : ℕ) : Measure ℝ :=
  volume.restrict (Set.Icc (-(N : ℝ)) (N : ℝ))

def avg (N : ℕ) (k g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t, k t * g (x - t) ∂win N

/-- Local L∞ expressed on translated, reflected windows. -/
def regular (g : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, ∀ x : ℝ, MemLp (fun t => g (x - t)) ∞ (win N)

def absorbs (A : NonUnitalSubalgebra ℝ (ℝ → ℝ)) : Prop :=
  ∀ g ∈ A, ∀ N : ℕ, ∀ k : ℝ → ℝ, Integrable k (win N) →
    (∀ x : ℝ, Integrable (fun t => k t * g (x - t)) (win N)) ∧ avg N k g ∈ A

def binaryTest (D : ℕ → ℕ → BoundedContinuousFunction ℝ ℝ)
    (A : NonUnitalSubalgebra ℝ (ℝ → ℝ)) : Prop :=
  ∀ g ∈ A, ∀ N : ℕ, ∀ i : ℕ → ℕ,
    ∃ h ∈ A, ∀ x : ℝ, HasSum
      (fun n : ℕ => (1 / 2 : ℝ)^n * avg N (D N (i n)) g x) (h x)

theorem main : ∃ D : ℕ → ℕ → BoundedContinuousFunction ℝ ℝ,
    (∀ N j : ℕ, (∫ t, ‖D N j t‖ ∂win N) ≤ 3) ∧
    ∀ A : NonUnitalSubalgebra ℝ (ℝ → ℝ), (∀ g ∈ A, regular g) →
      (absorbs A ↔ binaryTest D A) := by
  sorry

end
end OMA.S_mo_211735_c2
