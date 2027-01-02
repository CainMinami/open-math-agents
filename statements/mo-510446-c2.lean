-- corrects: mo-510446
import Mathlib

/-!
# Statistics of truncated unitary symmetric matrix

Source: https://mathoverflow.net/questions/510446 (score 3, 0 answers, 0 comments)
Credit: @yhay81

Corrected edition of `mo-510446`, which only stated the deterministic remark that `1` is an
eigenvalue of `S S^†` for the `2 × 2` top-left truncation `S` of a `3 × 3` unitary matrix `U`,
leaving unstated the COE eigenvalue law, the law of `Tr(S S^†)`, and the probability density of
the twisted trace `T` asked for in the question.

This edition states:
1. For every `U ∈ U(3)`, both `1` and `λ = ‖U 2 2‖ ^ 2` are eigenvalues of `S S^†`, with
   `Tr(S S^†) = 1 + λ` and `det(S S^†) = λ` (so `1` and `λ` are the exact eigenvalues of `S S^†`).
2. There exists a left-invariant Borel probability measure `μ` on the unitary group `U(3)`, and
   for every such normalized Haar measure `μ`, writing `U = V Vᵀ` and `S = trunc U` for `V ~ μ`:
   - the second eigenvalue `λ = ‖U 2 2‖ ^ 2` has the uniform distribution on `(0, 1)`;
   - `Re Tr(S S^†)` has the uniform distribution on `(1, 2)`;
   - the twisted trace `T = (1 / 2) Re Tr(S σ S^† σ)` (with `σ = diag(1, -1)`) has exact
     probability density `P(x) = 2 - √(2(1 - x))` for `-1 < x < 1 / 2`, `P(x) = √(2(1 - x))`
     for `1 / 2 ≤ x < 1`, and `P(x) = 0` otherwise, expressed as equality of pushforward measures
     with `volume.withDensity (ENNReal.ofReal ∘ pdfT)`.

Not covered: general `N × N` truncated circular orthogonal ensembles (the question focuses on the
`3 × 3` case).
-/

namespace OMA.S_mo_510446_c2

open MeasureTheory Matrix

/-- The truncation of a `3 × 3` matrix: delete the third row and the third column. -/
def trunc (U : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => U (Fin.castSucc i) (Fin.castSucc j)

/-- The Pauli matrix `σ = diag(1, -1)`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 0], ![0, -1]]

/-- The symmetric unitary matrix `U = V Vᵀ` associated with `V ∈ U(3)` (circular orthogonal ensemble). -/
def coeSym (V : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  V.1 * V.1.transpose

/-- The twisted trace `T = (1 / 2) Re Tr(S σ S^† σ)`. -/
noncomputable def twistedTrace (S : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((S * pauliZ * S.conjTranspose * pauliZ).trace).re

/-- The probability density of `T` for the truncated `3 × 3` COE matrix. -/
noncomputable def pdfT (x : ℝ) : ℝ :=
  if -1 < x ∧ x < 1 / 2 then 2 - Real.sqrt (2 * (1 - x))
  else if 1 / 2 ≤ x ∧ x < 1 then Real.sqrt (2 * (1 - x))
  else 0

/-- For every `3 × 3` unitary `U`, `S S^†` has eigenvalues `1` and `λ = ‖U 2 2‖ ^ 2`; and for
every left-invariant Borel probability measure `μ` on `U(3)` (which exists), the COE matrix
`U = V Vᵀ` with `S = trunc U` has `λ ~ Unif(0, 1)`, `Re Tr(S S^†) ~ Unif(1, 2)`, and twisted
trace `T` with exact density `pdfT`. -/
theorem main :
    (∀ U ∈ Matrix.unitaryGroup (Fin 3) ℂ,
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (trunc U * (trunc U).conjTranspose).mulVec v = v) ∧
      (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
        (trunc U * (trunc U).conjTranspose).mulVec w = ((‖U 2 2‖ ^ 2 : ℝ) : ℂ) • w) ∧
      (trunc U * (trunc U).conjTranspose).trace = 1 + ((‖U 2 2‖ ^ 2 : ℝ) : ℂ) ∧
      (trunc U * (trunc U).conjTranspose).det = ((‖U 2 2‖ ^ 2 : ℝ) : ℂ)) ∧
    (letI : MeasurableSpace (Matrix.unitaryGroup (Fin 3) ℂ) := borel _
    (∃ μ : Measure (Matrix.unitaryGroup (Fin 3) ℂ),
      IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant) ∧
    (∀ μ : Measure (Matrix.unitaryGroup (Fin 3) ℂ),
      IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
      Measure.map (fun V => ‖coeSym V 2 2‖ ^ 2) μ =
        volume.withDensity (fun x : ℝ => ENNReal.ofReal (if 0 < x ∧ x < 1 then 1 else 0)) ∧
      Measure.map (fun V => ((trunc (coeSym V) * (trunc (coeSym V)).conjTranspose).trace).re) μ =
        volume.withDensity (fun x : ℝ => ENNReal.ofReal (if 1 < x ∧ x < 2 then 1 else 0)) ∧
      Measure.map (fun V => twistedTrace (trunc (coeSym V))) μ =
        volume.withDensity (fun x : ℝ => ENNReal.ofReal (pdfT x)))) := by
  sorry

end OMA.S_mo_510446_c2
