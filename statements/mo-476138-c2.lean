-- corrects: mo-476138
import Mathlib

/-!
MathOverflow 476138, Identification of Maharam extension.
We use the sigma-finite setting and measurable representatives modulo null sets.
The density identity specifies the logarithmic Radon–Nikodym cocycle with
the convention μ(g A) = ∫_A exp(α(g,x)) dμ(x). Invariance is tested on the
whole skew product. Conjugacy is an isomorphism modulo null sets preserving
the specified measure and intertwining both actions.
-/

open MeasureTheory
namespace OMA.S_mo_476138_c2

noncomputable def fiber : Measure ℝ :=
  volume.withDensity (fun t : ℝ => ENNReal.ofReal (Real.exp (-t)))

variable {G X : Type} [Group G] [MeasurableSpace X] [MulAction G X]

def Cocycle (μ : Measure X) (a : G → X → ℝ) : Prop :=
  (∀ g, Measurable (a g)) ∧
  ∀ g h, ∀ᵐ x ∂μ, a (g * h) x = a g (h • x) + a h x

def skew (a : G → X → ℝ) (g : G) (p : X × ℝ) : X × ℝ :=
  (g • p.1, a g p.1 + p.2)

def vertical (s : ℝ) (p : X × ℝ) : X × ℝ := (p.1, s + p.2)

def Invariant (ν : Measure (X × ℝ)) (a : G → X → ℝ) (F : X × ℝ → ℂ) : Prop :=
  ∀ g, F ∘ skew a g =ᵐ[ν] F

def Conjugate (ν : Measure (X × ℝ)) (a b : G → X → ℝ) : Prop :=
  ∃ e d : X × ℝ → X × ℝ, MeasurePreserving e ν ν ∧ MeasurePreserving d ν ν ∧
    d ∘ e =ᵐ[ν] id ∧ e ∘ d =ᵐ[ν] id ∧
    (∀ s, e ∘ vertical s =ᵐ[ν] vertical s ∘ e) ∧
    ∀ g, e ∘ skew a g =ᵐ[ν] skew b g ∘ e

theorem main :
    ∀ (G X : Type) [Group G] [Countable G] [MeasurableSpace X] [MulAction G X]
      (μ : Measure X) [SigmaFinite μ] (α τ : G → X → ℝ),
      (∀ g : G, Measure.QuasiMeasurePreserving (fun x : X => g • x) μ μ) →
      Cocycle μ α → Cocycle μ τ →
      (∀ g : G, μ.map (fun x : X => g⁻¹ • x) =
        μ.withDensity (fun x => ENNReal.ofReal (Real.exp (α g x)))) →
      (∃ g, ¬ (τ g =ᵐ[μ] α g)) →
      (∀ F : X × ℝ → ℂ, Measurable F →
        (∃ C : ℝ, ∀ᵐ p ∂μ.prod fiber, ‖F p‖ ≤ C) →
        Invariant (μ.prod fiber) α F → Invariant (μ.prod fiber) τ F) →
      (∃ g, ¬ (skew τ g =ᵐ[μ.prod fiber] skew α g)) ∧
        ¬ Conjugate (μ.prod fiber) α τ := by sorry

end OMA.S_mo_476138_c2
