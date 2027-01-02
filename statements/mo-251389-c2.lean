-- corrects: mo-251389
import Mathlib

/-!
Minimizing `E[(φ∘g(X_s) - φ(X_s))²]` over constrained pairs `(φ, g)`: the case `ε = 0`
https://mathoverflow.net/questions/251389
Credit: @pankajarm
Defect of the parent: it only proves Gibbs' inequality for finite distributions; the minimization problem over pairs
`(φ, g)`, which is the question, does not occur.
Proved here, for the version with `φ(g(X)) - φ(X)` in place of `D_KL` (allowed by the asker), `P ≥ 0` and `ε = 0`:
let `K φ = {y | P(y, φ) = 0}` and `V φ = E ∫₀ᵗ dist(φ(X_s), φ(K φ))² ds`. Then
(1) for each bijective `φ ∈ C²` the infimum over admissible Borel `g` is `V φ`, and the infimum over all pairs is the
infimum of `V φ` over `φ`;
(2) if `φ(K φ)` is nonempty, closed and convex, the infimum over `g` is attained by `g = φ⁻¹ ∘ proj ∘ φ`, with `proj` the
metric projection onto `φ(K φ)`;
(3) if the constraint does not see the scale of `φ`, i.e. `P(y, cφ) = P(y, φ)` for `c > 0`, and some `V φ` is finite, then
the infimum over all pairs is `0`: the problem is degenerate unless `φ` is normalized.
Modelling: `X` is any jointly measurable process, in particular a measurable solution of the SDE, whose dynamics enter
only through its law; `g : H → H` is Borel and depends on neither time nor `ω`; the free time `s` of the cost is averaged over `[0, t]`, as in the constraint; the constraint holds
almost surely. This is a partial answer: `ε > 0` and the Kullback-Leibler cost are not covered.
-/

namespace OMA.S_mo_251389_c2

open MeasureTheory ENNReal Set

variable {H H' Ω : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [MeasurableSpace Ω]

/-- The admissible `φ`: bijective and `C²`. -/
def Maps (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] : Set (H → H') :=
  {φ | Function.Bijective φ ∧ ContDiff ℝ 2 φ}

/-- The set of admissible pairs: `∫₀ᵗ P(g(X_s), φ) ds ≤ ε` almost surely. -/
def Adm (μ : Measure Ω) (X : ℝ → Ω → H) (P : H → (H → H') → ℝ≥0∞) (t : ℝ) (ε : ℝ≥0∞) :
    Set ((H → H') × (H → H)) :=
  {p | p.1 ∈ Maps H H' ∧ Measurable p.2 ∧ ∀ᵐ ω ∂μ, ∫⁻ s in Icc 0 t, P (p.2 (X s ω)) p.1 ≤ ε}

/-- The cost `E ∫₀ᵗ ‖φ(g(X_s)) - φ(X_s)‖² ds`. -/
noncomputable def cost (μ : Measure Ω) (X : ℝ → Ω → H) (t : ℝ) (φ : H → H') (g : H → H) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ s in Icc 0 t, ‖φ (g (X s ω)) - φ (X s ω)‖ₑ ^ 2) ∂μ

/-- The image under `φ` of the zero set of the constraint functional. -/
def target (P : H → (H → H') → ℝ≥0∞) (φ : H → H') : Set H' := φ '' {y | P y φ = 0}

/-- `V φ = E ∫₀ᵗ dist(φ(X_s), φ(K φ))² ds`. -/
noncomputable def V (μ : Measure Ω) (X : ℝ → Ω → H) (P : H → (H → H') → ℝ≥0∞) (t : ℝ)
    (φ : H → H') : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ s in Icc 0 t, Metric.infEDist (φ (X s ω)) (target P φ) ^ 2) ∂μ

theorem main : ∀ (H H' Ω : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [SecondCountableTopology H']
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → H) (P : H → (H → H') → ℝ≥0∞) (t : ℝ),
    Measurable (Function.uncurry X) → (∀ φ ∈ Maps H H', Measurable fun y => P y φ) → 0 < t →
    (∀ φ ∈ Maps H H', ⨅ g ∈ {g | (φ, g) ∈ Adm μ X P t 0}, cost μ X t φ g = V μ X P t φ) ∧
    (⨅ p ∈ Adm μ X P t 0, cost μ X t p.1 p.2 = ⨅ φ ∈ Maps H H', V μ X P t φ) ∧
    (∀ φ ∈ Maps H H', (target P φ).Nonempty → IsClosed (target P φ) → Convex ℝ (target P φ) →
      ∃ g, (φ, g) ∈ Adm μ X P t 0 ∧ cost μ X t φ g = V μ X P t φ ∧
        ∀ x, φ (g x) ∈ target P φ ∧ ‖φ x - φ (g x)‖ = Metric.infDist (φ x) (target P φ)) ∧
    ((∀ φ ∈ Maps H H', ∀ c : ℝ, 0 < c → ∀ y, P y (c • φ) = P y φ) →
      (∃ φ ∈ Maps H H', V μ X P t φ ≠ ∞) → ⨅ p ∈ Adm μ X P t 0, cost μ X t p.1 p.2 = 0) := by
  sorry

end OMA.S_mo_251389_c2
