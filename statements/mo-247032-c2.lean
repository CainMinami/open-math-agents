-- corrects: mo-247032
import Mathlib

/-!
# Bounded continuous or Lipschitz multipliers on BMO

Source: https://mathoverflow.net/questions/247032
Credit: @yhay81

The question asks whether every bounded continuous function, or every bounded Lipschitz
function, is a bounded pointwise multiplier on `BMO(ℝ)`.

The parent statement `mo-247032` used only the `BMO` seminorm `bmo g` on the right-hand side,
which vanishes on nonzero constant functions (`bmo 1 = 0`), allowing a trivial disproof using
`g = 1` and any nonconstant bounded 1-Lipschitz function.

`main` states the corrected claim using the full `BMO` norm
`bmoNorm g = bmo g + |∫_0^1 g|` (which is nonzero on nonzero constants) on the right-hand side.
Not covered: characterizing the exact space of `BMO` multipliers (Nakai–Yabuta / Stegenga).
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_247032_c2

noncomputable def intervalMean (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ x in a..b, f x

noncomputable def bmo (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ I : {I : ℝ × ℝ // I.1 < I.2},
    ENNReal.ofReal (intervalMean (fun x => |f x - intervalMean f I.1.1 I.1.2|) I.1.1 I.1.2)

noncomputable def bmoNorm (f : ℝ → ℝ) : ℝ≥0∞ :=
  bmo f + ENNReal.ofReal |∫ x in (0 : ℝ)..1, f x|

/-- Does each bounded continuous multiplier, or even each bounded 1-Lipschitz multiplier,
give a bounded multiplication operator with respect to the BMO norm? -/
theorem main :
    (∀ f : ℝ → ℝ, Continuous f → BddAbove (Set.range fun x => |f x|) →
      ∃ C : ℝ≥0, ∀ g : ℝ → ℝ, LocallyIntegrable g volume → bmo g ≠ ⊤ →
        bmo (fun x => g x * f x) ≤ (C : ℝ≥0∞) * bmoNorm g) ∨
    (∀ f : ℝ → ℝ, LipschitzWith 1 f → BddAbove (Set.range fun x => |f x|) →
      ∃ C : ℝ≥0, ∀ g : ℝ → ℝ, LocallyIntegrable g volume → bmo g ≠ ⊤ →
        bmo (fun x => g x * f x) ≤ (C : ℝ≥0∞) * bmoNorm g) := by
  sorry

end OMA.S_mo_247032_c2
