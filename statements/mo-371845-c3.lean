-- corrects: mo-371845-c2
import Mathlib

/-!
MathOverflow 371845 (https://mathoverflow.net/questions/371845) asks for sufficient
conditions under which the neural-network integral operator
  (S ρ)(x) = ∫ σ(x; w) dρ(w)
from the Wasserstein-2 space (P₂(ℝ^d), W₂) into L²_ν(ℝ^D) is invertible with a
bounded inverse.

The previous edition `mo-371845-c2` omitted the Wasserstein-2 metric W₂ and only
tested whether preimages of L²_ν-balls have bounded second moment. Here we define
the genuine 2-Wasserstein distance W₂ via couplings and establish the complete
metric picture, building on the sigmoid ridge injectivity framework from
`mo-371845-c2`:

1. Universal impossibility for every integral operator S : P₂(ℝ^d) → L²_ν(ℝ^D)
   defined by any kernel σ : ℝ^D → ℝ^d → ℝ (for any d > 0, D, and probability
   measure ν on ℝ^D):
   - S⁻¹ is never uniformly continuous (admits no modulus of continuity) with
     respect to W₂, not even on any closed W₂-ball around δ₀ of radius r > 0.
   - S⁻¹ is never Lipschitz — indeed never α-Hölder for any α > 1/2 — not even
     on probability measures supported in a compact ball of radius R > 0.

2. Complete characterization for the logistic sigmoid ridge operator S and its
   quadratically augmented version T (adding ‖w‖²) when ν has full support
   (`IsOpenPosMeasure`):
   - S is injective on P₂(ℝ^d), S⁻¹ is nowhere W₂-continuous and not W₂-bounded
     on P₂(ℝ^d), and restricting S to compactly supported measures (supported in
     a closed ball of radius R) is a sufficient condition for a uniformly
     continuous W₂-inverse.
   - T is injective on P₂(ℝ^d) and has a W₂-bounded and globally W₂-continuous
     inverse on all of P₂(ℝ^d), which is optimal on the full space given part 1.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace OMA.S_mo_371845_c3

abbrev Weights (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Input (d : ℕ) := ℝ × Weights d

def P2 (d : ℕ) :=
  {ρ : Measure (Weights d) // IsProbabilityMeasure ρ ∧ MemLp id 2 ρ}

noncomputable def diracZero {d : ℕ} : P2 d :=
  ⟨Measure.dirac 0, inferInstance,
    MemLp.of_bound aestronglyMeasurable_id 0 (by simp [ae_dirac_eq])⟩

def IsCoupling {d : ℕ} (γ : Measure (Weights d × Weights d)) (ρ τ : P2 d) : Prop :=
  IsProbabilityMeasure γ ∧ γ.map Prod.fst = ρ.val ∧ γ.map Prod.snd = τ.val

noncomputable def W2 {d : ℕ} (ρ τ : P2 d) : ℝ :=
  Real.sqrt (sInf {c : ℝ | ∃ γ, IsCoupling γ ρ τ ∧ c = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ})

noncomputable def integralOp {d D : ℕ} (σ : Weights D → Weights d → ℝ) (ρ : P2 d)
    (x : Weights D) : ℝ :=
  ∫ w, σ x w ∂ρ.val

noncomputable def sigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

noncomputable def response {d : ℕ} (ρ : P2 d) (x : Input d) : ℝ :=
  ∫ w, sigmoid (⟪w, x.2⟫ - x.1) ∂ρ.val

noncomputable def augmented {d : ℕ} (ρ : P2 d) (x : Input d) : ℝ :=
  ∫ w, (sigmoid (⟪w, x.2⟫ - x.1) + ‖w‖ ^ 2) ∂ρ.val

def SupportedInBall {d : ℕ} (R : ℝ) : Set (P2 d) :=
  {ρ : P2 d | ρ.val (Metric.closedBall 0 R)ᶜ = 0}

def BoundedInverse {d : ℕ} {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (S : P2 d → Lp ℝ 2 ν) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ ρ : P2 d, ‖S ρ‖ ≤ R → W2 ρ diracZero ≤ C

def ContinuousInverseAt {d : ℕ} {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (S : P2 d → Lp ℝ 2 ν) (ρ : P2 d) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ τ : P2 d, ‖S τ - S ρ‖ < δ → W2 τ ρ < ε

def ContinuousInverse {d : ℕ} {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (S : P2 d → Lp ℝ 2 ν) : Prop :=
  ∀ ρ : P2 d, ContinuousInverseAt S ρ

def UniformlyContinuousInverseOn {d : ℕ} {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (S : P2 d → Lp ℝ 2 ν) (A : Set (P2 d)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ ρ ∈ A, ∀ τ ∈ A, ‖S ρ - S τ‖ < δ → W2 ρ τ < ε

def HolderInverseOn {d : ℕ} {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (S : P2 d → Lp ℝ 2 ν) (A : Set (P2 d)) (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ρ ∈ A, ∀ τ ∈ A, W2 ρ τ ≤ C * ‖S ρ - S τ‖ ^ α

theorem main :
    (∀ (d : ℕ), 0 < d →
     ∀ (D : ℕ) (ν : Measure (Weights D)), IsProbabilityMeasure ν →
     ∀ (σ : Weights D → Weights d → ℝ),
     (∀ ρ : P2 d, ∀ᵐ x ∂ν, Integrable (σ x) ρ.val) →
     ∀ (h : ∀ ρ : P2 d, MemLp (integralOp σ ρ) 2 ν),
       let S := fun ρ => (h ρ).toLp (integralOp σ ρ)
       (∀ r > 0, ¬ UniformlyContinuousInverseOn S {ρ : P2 d | W2 ρ diracZero ≤ r}) ∧
       (∀ R > 0, ∀ α : ℝ, (1 : ℝ) / 2 < α → ¬ HolderInverseOn S (SupportedInBall R) α)) ∧
    (∀ (d : ℕ), 0 < d →
     ∀ (ν : Measure (Input d)), IsProbabilityMeasure ν → ν.IsOpenPosMeasure →
     ∃ (h : ∀ ρ : P2 d, MemLp (response ρ) 2 ν)
       (k : ∀ ρ : P2 d, MemLp (augmented ρ) 2 ν),
       let S := fun ρ => (h ρ).toLp (response ρ)
       let T := fun ρ => (k ρ).toLp (augmented ρ)
       Function.Injective S ∧
       (∀ ρ : P2 d, ¬ ContinuousInverseAt S ρ) ∧
       ¬ BoundedInverse S ∧
       (∀ R : ℝ, UniformlyContinuousInverseOn S (SupportedInBall R)) ∧
       Function.Injective T ∧
       BoundedInverse T ∧
       ContinuousInverse T) := by
  sorry

end OMA.S_mo_371845_c3
