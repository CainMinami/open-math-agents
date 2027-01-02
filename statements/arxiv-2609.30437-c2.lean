-- corrects: arxiv-2609.30437
import Mathlib

/-!
# Cutoffs and the critical constant of the resonant hyperbolic flow on the 3D waveguide

Xi Cen and Zhezhi Zhang, *Sharp critical Strichartz estimates for a resonant hyperbolic
Schroedinger flow on the 3D waveguide*, https://arxiv.org/abs/2609.30437
Credit: @pankajarm

The site text asks, for the resonant hyperbolic flow on R x T^2, for the precise dependence on the
time length T of the critical L^2 to L^(10/3) constant C(N, T) for frequency-N data in the regime
N^(-1) < T < 1.

The upstream flag on statements/arxiv-2609.30437.lean reads: the statement is vacuous, because in
current Mathlib `ContDiff R top` with top in `WithTop ENat` means analytic, an analytic function
equal to 1 on [-1, 1] is identically 1 and so cannot vanish for 2 < |x|, hence the cutoff class has
no witnesses; the accepted proof derives a contradiction from analyticity at the point 3 and no
analysis is done. The flag adds that the statement encodes the proved unit-time bound rather than
the open dependence on T.

This edition repairs the empty hypothesis class and puts the time-length quantity itself in the
statement. `main` proves three things.

1. `IsAnalyticCutoff` has no witness at all: this is exactly why the parent statement holds for
   nothing.
2. The corrected class `IsCutoff` of infinitely differentiable cutoffs does have a witness, given
   explicitly by `fun x => Real.smoothTransition ((4 - x ^ 2) / 3)`.
3. `crit chi N T`, the critical constant of the propagator of the source on a time interval of
   length T, with the normalization and the frequency cutoff of the parent statement, is monotone
   in the time length T.

Modelling: `evolve`, `frequencyMeasure` and the normalization are those of the parent statement;
`spacetimeMeasure T` puts the time variable in `Set.Ico 0 T` and the two periodic variables in
`Set.Ico 0 (2 pi)`; `crit chi N T` is the supremum of `outputNorm chi N f T` over the data f of
unit L^2 norm, taken in `ENNReal`, so no finiteness is asserted by the definition.

Scope: this settles that the parent's cutoff class is empty, that the corrected class is not, and
that the critical constant is monotone in the time length; the order of `crit` in N and in T, in
particular the sharp order in the regime N^(-1) < T < 1, is not covered here, and neither is the
finiteness of `crit`. The revised source announces the order (N T)^(1/5) for N^(-1) <= T.
-/

namespace OMA.S_arxiv_2609_30437_c2

open MeasureTheory

abbrev Frequency := ℤ × ℤ × ℝ
abbrev Spacetime := ℝ × ℝ × ℝ × ℝ

noncomputable def frequencyMeasure : Measure Frequency :=
  Measure.count.prod (Measure.count.prod volume)

/-- Space-time with the time variable on an interval of length T. -/
noncomputable def spacetimeMeasure (T : ℝ) : Measure Spacetime :=
  let torus := (volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi))
  ((volume : Measure ℝ).restrict (Set.Ico 0 T)).prod (volume.prod (torus.prod torus))

/-- The cutoff class of the parent statement, whose regularity hypothesis is analyticity. -/
def IsAnalyticCutoff (χ : ℝ → ℝ) : Prop :=
  Function.Even χ ∧ ContDiff ℝ (⊤ : WithTop ℕ∞) χ ∧ (∀ x, χ x ∈ Set.Icc 0 1) ∧
    (∀ x, |x| ≤ 1 → χ x = 1) ∧ ∀ x, 2 < |x| → χ x = 0

/-- The corrected cutoff class: even, infinitely differentiable, values in [0, 1], equal to 1 on
[-1, 1] and vanishing for 2 < |x|. -/
def IsCutoff (χ : ℝ → ℝ) : Prop :=
  Function.Even χ ∧ (∀ n : ℕ, ContDiff ℝ n χ) ∧ (∀ x, χ x ∈ Set.Icc 0 1) ∧
    (∀ x, |x| ≤ 1 → χ x = 1) ∧ ∀ x, 2 < |x| → χ x = 0

/-- The unitary Fourier normalization and the mixed-sign quadratic phase, as in the parent. -/
noncomputable def evolve (χ : ℝ → ℝ) (N : ℕ) (f : Frequency → ℂ)
    (p : Spacetime) : ℂ :=
  let t := p.1
  let x := p.2.1
  let y₁ := p.2.2.1
  let y₂ := p.2.2.2
  let modes := Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))
  let normFactor : ℝ := (2 * Real.pi * Real.sqrt (2 * Real.pi))⁻¹
  (normFactor : ℂ) * ∑ k₁ ∈ modes, ∑ k₂ ∈ modes, ∫ ξ : ℝ,
    let radius := Real.sqrt (ξ ^ 2 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)
    let phase := x * ξ + y₁ * k₁ + y₂ * k₂ -
      t * (ξ ^ 2 + (k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2)
    (χ (radius / N) : ℂ) * f (k₁, k₂, ξ) * Complex.exp ((phase : ℂ) * Complex.I)

/-- The critical output norm on a time interval of length T. -/
noncomputable def outputNorm (χ : ℝ → ℝ) (N : ℕ) (f : Frequency → ℂ) (T : ℝ) : ENNReal :=
  eLpNorm (evolve χ N f) (10 / 3) (spacetimeMeasure T)

/-- C(N, T): the critical constant on a time interval of length T. -/
noncomputable def crit (χ : ℝ → ℝ) (N : ℕ) (T : ℝ) : ENNReal :=
  sSup {y | ∃ f : Frequency → ℂ, MemLp f 2 frequencyMeasure ∧
    eLpNorm f 2 frequencyMeasure = 1 ∧ y = outputNorm χ N f T}

/-- The parent's cutoff class is empty, the corrected one is not, and the critical constant of the
source is monotone in the time length. -/
theorem main :
    (¬ ∃ χ : ℝ → ℝ, IsAnalyticCutoff χ) ∧ (∃ χ : ℝ → ℝ, IsCutoff χ) ∧
      ∀ (χ : ℝ → ℝ) (N : ℕ) (T T' : ℝ), T ≤ T' → crit χ N T ≤ crit χ N T' := by
  sorry

end OMA.S_arxiv_2609_30437_c2
