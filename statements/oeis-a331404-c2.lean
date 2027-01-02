-- corrects: oeis-a331404
import Mathlib

/-!
Jianing Song's conjecture, https://oeis.org/A331404/internal (30 September 2024).
The published list begins 1, 1, -1, -7, 19. In particular the negative
second derivative is part of the source data. We specify the sequence
by the original inclusive sum, with no shift of the summation variable.
-/

namespace OMA.S_oeis_a331404_c2
open Finset Filter
open scoped Topology
noncomputable section

def series (a : ℕ → ℤ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  .ofScalars ℂ (fun n => (a n : ℂ) / n.factorial)

def h (z : ℂ) := z - z⁻¹ - Complex.log z

theorem main :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧
      (∀ n : ℕ, 0 < n → a n = ∑ k ∈ Icc 1 n,
        (-1 : ℤ) ^ (n - k) * n.choose k * a (k - 1) * a (n - k)) ∧
      (∃ F : ℂ → ℂ, HasFPowerSeriesAt F (series a) 0 ∧
        h ∘ F =ᶠ[𝓝 0] id ∧ F ∘ h =ᶠ[𝓝 1] id) ∧
      (series a).radius = ENNReal.ofReal (Real.sqrt 3 - Real.pi / 3) := by sorry

end
end OMA.S_oeis_a331404_c2
