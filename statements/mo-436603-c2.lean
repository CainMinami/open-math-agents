-- corrects: mo-436603
import Mathlib

/-!
Training an energy-based model by maximum likelihood (MathOverflow 436603).

The observations stay fixed. The parameter θ of E is trained to maximize
the joint log likelihood L of independent observations. R identifies a
parameter differential with its Euclidean gradient. A single model draw y
is shared across the batch in the stochastic gradient ascent step.
The expectation uses the target marginal p θ, as for stationary MCMC.
The strict improvement concerns the mean step at nonzero gradient, with
no claim of improvement for each draw or of finite-time mixing.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace OMA.S_mo_436603_c2

theorem main :
    ∀ (n m : ℕ),
    let V := EuclideanSpace ℝ (Fin n)
    ∀ (E : V → V → ℝ) (D : V → V → (V →L[ℝ] ℝ))
      (θ : V) (x : Fin (m + 1) → V) (s : Set V) (bound : V → ℝ),
    let w := fun t y => Real.exp (-E t y)
    let Z := fun t => ∫ y, w t y ∂volume
    let p := fun t y => w t y / Z t
    let L := fun t => ∑ i, Real.log (p t (x i))
    let R := (InnerProductSpace.toDual ℝ V).symm
    let score := ∑ i, (-D θ (x i) + ∫ y, p θ y • D θ y ∂volume)
    let estimate := fun y => ∑ i, (-D θ (x i) + D θ y)
    let step := fun (η : ℝ) y => θ + η • R (estimate y)
    s ∈ 𝓝 θ →
    (∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (w t) volume) →
    Integrable (w θ) volume → 0 < Z θ →
    AEStronglyMeasurable (fun y => w θ y • D θ y) volume →
    (∀ᵐ y ∂volume, ∀ t ∈ s, ‖w t y • D t y‖ ≤ bound y) →
    Integrable bound volume →
    (∀ᵐ y ∂volume, ∀ t ∈ s, HasFDerivAt (fun u => E u y) (D t y) t) →
    (∀ i, HasFDerivAt (fun t => E t (x i)) (D θ (x i)) θ) →
    HasFDerivAt L score θ ∧
    (∀ η : ℝ, (∫ y, p θ y • step η y ∂volume) = θ + η • R score) ∧
    (R score ≠ 0 → ∀ᶠ η : ℝ in 𝓝[>] 0, L θ < L (θ + η • R score)) := by
  sorry

end OMA.S_mo_436603_c2
