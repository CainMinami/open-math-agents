-- corrects: mo-481487
import Mathlib

/-!
Minimizing vertical integral of a Mellin transform, https://mathoverflow.net/questions/481487
Credit: @pankajarm
For continuous `η : [0,∞) → [0,∞)` with `η(0) = 1`, `∫ η = 1` and `(1 - η(x)) x^(-ε-1)` integrable on `(0,1]`, let
`J ε η ∈ [0,∞]` be the integral of `|Mη(s)| |ds|` over `Re s = -ε`, with `Mη` continued past its pole at `0` by the usual
formula `mellinExt` (it is proved equal to `Mη` for `0 < Re s ≤ 1`; that it is holomorphic is standard and not part of `main`).
Proved for every `ε > 0`: `J ε η ≥ 2π (ε/(1+ε))^ε` for all such `η`, and the explicit `η = max(0, 1 - (x/L)^(2ε))`,
`L = (1+2ε)/(2ε)`, has `J ε η = 2π (2ε/(1+2ε))^ε`. So the infimum is known within the factor `2^ε` and tends to `2π`
as `ε → 0`; in particular it does not grow like `c log(1/ε)` as the post's EDIT expects.
This is a partial answer: the exact minimum and a minimizer for a fixed `ε` are not determined.
-/

namespace OMA.S_mo_481487_c2

open MeasureTheory Set Filter Topology

/-- Admissible weights for the line `Re s = -ε`. -/
structure Adm (ε : ℝ) (η : ℝ → ℝ) : Prop where
  cont : ContinuousOn η (Ici 0)
  nonneg : ∀ x, 0 ≤ x → 0 ≤ η x
  zero : η 0 = 1
  integrable : IntegrableOn η (Ioi 0)
  mass : ∫ x in Ioi (0 : ℝ), η x = 1
  near : IntegrableOn (fun x : ℝ => (1 - η x) * x ^ (-ε - 1)) (Ioc 0 1)

/-- The Mellin transform of `η`, continued to the left of its pole at `s = 0`. -/
noncomputable def mellinExt (η : ℝ → ℝ) (s : ℂ) : ℂ :=
  (∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * ((η x : ℂ) - 1)) + 1 / s +
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * (η x : ℂ)

/-- The integral of `|Mη(s)| |ds|` over the line `Re s = -ε`. -/
noncomputable def J (ε : ℝ) (η : ℝ → ℝ) : ENNReal :=
  ∫⁻ t : ℝ, ‖mellinExt η (-(ε : ℂ) + t * Complex.I)‖ₑ

/-- The explicit near-minimizer. -/
noncomputable def etaOpt (ε : ℝ) (x : ℝ) : ℝ :=
  max 0 (1 - (x / ((1 + 2 * ε) / (2 * ε))) ^ (2 * ε))

theorem main :
    (∀ ε : ℝ, 0 < ε → ∀ η : ℝ → ℝ, Adm ε η →
      (∀ s : ℂ, 0 < s.re → s.re ≤ 1 → mellinExt η s = mellin (fun x => (η x : ℂ)) s) ∧
      ENNReal.ofReal (2 * Real.pi * (ε / (1 + ε)) ^ ε) ≤ J ε η) ∧
    (∀ ε : ℝ, 0 < ε → Adm ε (etaOpt ε) ∧
      J ε (etaOpt ε) = ENNReal.ofReal (2 * Real.pi * (2 * ε / (1 + 2 * ε)) ^ ε)) ∧
    Tendsto (fun ε : ℝ => ⨅ η : {η : ℝ → ℝ // Adm ε η}, J ε η.1) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (2 * Real.pi))) := by sorry

end OMA.S_mo_481487_c2
