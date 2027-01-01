-- corrects: mo-436603-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/436603/training-an-energy-based-model-ebm-using-mcmc
and Section 3 of https://arxiv.org/html/2101.03288.

The differentiation and local ascent arguments use mo-436603-c2. The state
space is independent of the dimension of the parameter. Lebesgue measure
gives the vector data model, and counting measure allows discrete data.
The observations are fixed. The parameter is updated using the empirical
mean of the score estimates, with one Markov chain endpoint per observation.
The initial laws may differ and include point masses at the observations.
Each chain keeps the parameter fixed during sampling. Endpoint dependence
does not affect the expectation. The formula gives finite-step bias,
and stationarity yields exact unbiasedness. Couplings to the target law
give a quantitative mixing bound for bounded energy derivatives.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace OMA.S_mo_436603_c3

/-- The marginal law after exactly k transitions, including k = 0. -/
noncomputable def chainLaw {X : Type} [MeasurableSpace X] (K : Kernel X X)
    (ν : Measure X) : ℕ → Measure X
  | 0 => ν
  | k + 1 => K ∘ₘ chainLaw K ν k

theorem main :
    ∀ (X : Type) [MeasurableSpace X] [MeasurableEq X] (μ : Measure X)
    (n m : ℕ),
    let V := EuclideanSpace ℝ (Fin n)
    ∀ (E : V → X → ℝ) (D : V → X → (V →L[ℝ] ℝ))
      (θ : V) (x : Fin (m + 1) → X) (s : Set V) (bound : X → ℝ),
    let w := fun t y => Real.exp (-E t y)
    let Z := fun t => ∫ y, w t y ∂μ
    let p := fun t y => w t y / Z t
    let π := μ.withDensity (fun y => ENNReal.ofReal (p θ y))
    let c := ((m : ℝ) + 1)⁻¹
    let likelihood := fun t => ∏ i, p t (x i)
    let L := fun t => c * ∑ i, Real.log (p t (x i))
    let R := (InnerProductSpace.toDual ℝ V).symm
    let modelMean := ∫ y, D θ y ∂π
    let score := c • ∑ i, (-D θ (x i) + modelMean)
    let step := fun (η : ℝ) (y : Fin (m + 1) → X) =>
      θ + η • R (c • ∑ i, (-D θ (x i) + D θ (y i)))
    s ∈ 𝓝 θ →
    (∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (w t) μ) →
    Integrable (w θ) μ → 0 < Z θ →
    StronglyMeasurable (D θ) →
    (∀ᵐ y ∂μ, ∀ t ∈ s, ‖w t y • D t y‖ ≤ bound y) →
    Integrable bound μ →
    (∀ᵐ y ∂μ, ∀ t ∈ s, HasFDerivAt (fun u => E u y) (D t y) t) →
    (∀ i, HasFDerivAt (fun t => E t (x i)) (D θ (x i)) θ) →
    IsProbabilityMeasure π ∧ Integrable (D θ) π ∧
    (∀ t u, 0 < Z t → 0 < Z u → (L t ≤ L u ↔ likelihood t ≤ likelihood u)) ∧
    HasFDerivAt (fun t => Real.log (Z t)) (-modelMean) θ ∧
    HasFDerivAt L score θ ∧
    (R score ≠ 0 → ∀ᶠ η : ℝ in 𝓝[>] 0, L θ < L (θ + η • R score)) ∧
    ∀ (K : Kernel X X) [IsMarkovKernel K],
      (Measure.map Prod.swap (π ⊗ₘ K) = π ⊗ₘ K → K ∘ₘ π = π) ∧
      (K ∘ₘ π = π → ∀ k, chainLaw K π k = π) ∧
      ∀ (ν : Fin (m + 1) → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
        (k : ℕ) (ρ : Measure (Fin (m + 1) → X)) [IsProbabilityMeasure ρ],
        (∀ i, Measure.map (fun y => y i) ρ = chainLaw K (ν i) k) →
        (∀ i, Integrable (D θ) (chainLaw K (ν i) k)) →
        ∀ η : ℝ,
          let bias := c • ∑ i, ((∫ y, D θ y ∂(chainLaw K (ν i) k)) - modelMean)
          (∫ y, step η y ∂ρ) = θ + η • R (score + bias) ∧
          ((∀ i, chainLaw K (ν i) k = π) →
            (∫ y, step η y ∂ρ) = θ + η • R score) ∧
          ∀ (M : ℝ) (_ : ∀ y, ‖D θ y‖ ≤ M)
            (q : Fin (m + 1) → Measure (X × X)),
            (∀ i, (q i).fst = chainLaw K (ν i) k) →
            (∀ i, (q i).snd = π) →
            ‖(∫ y, step η y ∂ρ) - (θ + η • R score)‖ ≤
              |η| * c * ∑ i, (2 * M * (q i).real {z | z.1 ≠ z.2}) := by
  sorry

end OMA.S_mo_436603_c3
