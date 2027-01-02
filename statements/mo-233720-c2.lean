-- corrects: mo-233720
import Mathlib

/-!
Griffiths–Harris, p. 81. https://mathoverflow.net/questions/233720

Write the two degrees as (p,q) for η and (p,q+1) for ψ. The change of
representative is ∂̄η. A closed η gives the very same representative.
The strict comparison in the book requires ∂̄η ≠ 0.

We take the Dolbeault operators, their complex identity, the L² products
and the formal adjoint as given, specifying their defining formulas.
No boundedness on L² or completeness of the smooth forms is required.
-/

namespace OMA.S_mo_233720_c2

open scoped Manifold ComplexConjugate ContDiff
open MeasureTheory
noncomputable section

abbrev Model (n : ℕ) := Fin n → ℂ

/-- The second tuple consists of coordinates in the conjugate vector space. -/
abbrev Tensor (n p q : ℕ) :=
  Model n [⋀^Fin p]→L[ℂ] (Model n [⋀^Fin q]→L[ℂ] ℂ)

variable {n p q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- Complex Jacobian of the change from the chart at a to the chart at b. -/
def transition (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    (a b x : X) : Model n →L[ℂ] Model n :=
  fderiv ℂ (chartAt (Model n) b ∘ (chartAt (Model n) a).symm) (chartAt (Model n) a x)

/-- Smooth (p,q)-forms, given by compatible local tensors. Zero extension
outside each chart target makes the family of representatives unique. -/
def forms (n p q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Model n) M] :
    Submodule ℂ (M → Model n → (Fin p → Model n) → (Fin q → Model n) → ℂ) where
  carrier := {σ |
    (∀ a z, ∃ t : Tensor n p q, ∀ u v, σ a z u v = t u v) ∧
    (∀ a u v, ContDiffOn ℝ ∞ (fun z => σ a z u v) (chartAt (Model n) a).target) ∧
    (∀ a z, z ∉ (chartAt (Model n) a).target → σ a z = 0) ∧
    ∀ a b x, x ∈ (chartAt (Model n) a).source → x ∈ (chartAt (Model n) b).source →
      ∀ u v, σ a (chartAt (Model n) a x) u v =
        σ b (chartAt (Model n) b x) (fun i => transition n a b x (u i))
          (fun j => star (transition n a b x (star (v j))))}
  zero_mem' := by
    exact ⟨fun _ _ => ⟨0, fun _ _ => rfl⟩, fun _ _ _ => contDiffOn_const,
      fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨tf, hf, hf₀, hf'⟩ ⟨tg, hg, hg₀, hg'⟩
    refine ⟨?_, fun a u v => (hf a u v).add (hg a u v), ?_, ?_⟩
    · intro a z
      obtain ⟨s, hs⟩ := tf a z
      obtain ⟨t, ht⟩ := tg a z
      exact ⟨s + t, fun u v => congrArg₂ (· + ·) (hs u v) (ht u v)⟩
    · intro a z hz
      simp only [Pi.add_apply, hf₀ a z hz, hg₀ a z hz, add_zero]
    · intro a b x ha hb u v
      exact congrArg₂ (· + ·) (hf' a b x ha hb u v) (hg' a b x ha hb u v)
  smul_mem' := by
    rintro c f ⟨tf, hf, hf₀, hf'⟩
    refine ⟨?_, fun a u v => (contDiffOn_const (c := c)).mul (hf a u v), ?_, ?_⟩
    · intro a z
      obtain ⟨s, hs⟩ := tf a z
      exact ⟨c • s, fun u v => congrArg (c * ·) (hs u v)⟩
    · intro a z hz
      simp only [Pi.smul_apply, hf₀ a z hz, smul_zero]
    · intro a b x ha hb u v
      exact congrArg (c * ·) (hf' a b x ha hb u v)

/-- Wirtinger derivative along an antiholomorphic vector w. -/
def antiDeriv (f : Model n → ℂ) (z w : Model n) : ℂ :=
  (fderiv ℝ f z (star w) + Complex.I * fderiv ℝ f z (Complex.I • star w)) / 2

/-- Local formula for ∂̄ with the holomorphic slots first. -/
def IsDbar (D : forms n p q M →ₗ[ℂ] forms n p (q+1) M) : Prop :=
  ∀ σ a z, z ∈ (chartAt (Model n) a).target → ∀ u v,
    (D σ).val a z u v = ∑ i : Fin (q+1), (-1 : ℂ) ^ (p + i.val) *
      antiDeriv (fun t => σ.val a t u (i.removeNth v)) z (v i)

/-- Components in a unitary frame expressed in the chart centred at x. -/
def component (e : ∀ _ : M, Module.Basis (Fin n) ℂ (Model n))
    (σ : forms n p q M) (x : M) (i : Fin p → Fin n) (j : Fin q → Fin n) : ℂ :=
  σ.val x (chartAt (Model n) x x) (fun k => e x (i k)) (fun k => star (e x (j k)))

/-- L² pairing for the given volume and frame. Summing over all ordered
indices counts each pair of increasing multi-indices p! q! times. -/
def IsL2 [MeasurableSpace M] (μ : Measure M)
    (e : ∀ _ : M, Module.Basis (Fin n) ℂ (Model n))
    (H : InnerProductSpace.Core ℂ (forms n p q M)) : Prop :=
  ∀ α β, H.inner α β = ∫ x, (∑ i : Fin p → Fin n, ∑ j : Fin q → Fin n,
      conj (component e α x i j) * component e β x i j) /
        ((p.factorial : ℂ) * q.factorial) ∂μ

def norm₂ {V : Type} [AddCommGroup V] [Module ℂ V]
    (H : InnerProductSpace.Core ℂ V) (v : V) : ℝ := Real.sqrt (H.inner v v).re

set_option maxHeartbeats 600000 in
theorem main :
    ∀ (n p q : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Model n) M] [IsManifold 𝓘(ℂ, Model n) ∞ M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
      [Measure.IsOpenPosMeasure μ] (e : ∀ _ : M, Module.Basis (Fin n) ℂ (Model n))
      (H : InnerProductSpace.Core ℂ (forms n p q M))
      (K : InnerProductSpace.Core ℂ (forms n p (q+1) M))
      (dbar : forms n p q M →ₗ[ℂ] forms n p (q+1) M)
      (next : forms n p (q+1) M →ₗ[ℂ] forms n p (q+1+1) M)
      (adj : forms n p (q+1) M →ₗ[ℂ] forms n p q M),
      IsL2 μ e H → IsL2 μ e K → IsDbar dbar → IsDbar next →
      (∀ η, next (dbar η) = 0) →
      (∀ φ η, K.inner φ (dbar η) = H.inner (adj φ) η) →
      ∀ ψ, next ψ = 0 →
        (∀ η, next (ψ + dbar η) = 0) ∧
        ((∀ η, norm₂ K ψ ≤ norm₂ K (ψ + dbar η)) ↔ adj ψ = 0) ∧
        (∀ η, dbar η = 0 → ψ + dbar η = ψ ∧
          norm₂ K (ψ + dbar η) ^ 2 = norm₂ K ψ ^ 2) ∧
        (adj ψ = 0 → ∀ η,
          norm₂ K (ψ + dbar η) ^ 2 = norm₂ K ψ ^ 2 + norm₂ K (dbar η) ^ 2 ∧
          (norm₂ K ψ ^ 2 < norm₂ K (ψ + dbar η) ^ 2 ↔ dbar η ≠ 0)) := by sorry

end
end OMA.S_mo_233720_c2
