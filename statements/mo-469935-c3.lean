-- corrects: mo-469935-c2
import Mathlib

/-!
Complete regularity characterization for the exterior elliptic boundary value
problem in https://mathoverflow.net/questions/469935.

Compared to mo-469935-c2, which only stated the conjectured two-supremum
inequality of Question 1 (and omitted both the optimal estimate that holds
and all of Question 2), this edition states the complete sharp answer to both
questions, reusing the spherical-harmonic exterior Laplacian setup from
mo-469935-c2 and extending the spectral Sobolev spaces H^s(S²) to real
exponents s via (1 - Δ_S²)^(s/2):

1. Question 1 (F ∈ L²_{δ-2}(H^{k-2}), g ∈ H^k):
   - Positive sharp estimate: u ∈ C_δ(H^{k-1/2}) and ∂_r u ∈ C_{δ-1}(H^{k-3/2}),
     with a uniform bound by C * (‖F‖_{δ-2, k-2} + ‖g‖_{H^k}).
   - Sharpness (disproving the conjectured H^k / H^{k-1} bound in mo-469935-c2):
     for every α > k - 1/2 and every β > k - 3/2, no uniform weighted bound
     holds for u in H^α or for ∂_r u in H^β.

2. Question 2 (in addition F ∈ C_{δ-2}(H^{k-2})):
   - Positive improvement: for every ε > 0, the continuous second radial
     derivative w₀ of v exists pointwise on (1, ∞), and
     u ∈ C_δ(H^{k-ε}), ∂_r u ∈ C_{δ-1}(H^{k-1-ε}), w₀ ∈ C_{δ-2}(H^{k-2-ε}),
     with a uniform bound by C * (‖F‖_{C_{δ-2}, k-2} + ‖g‖_{H^k}).
   - Endpoint sharpness: at ε = 0, no uniform bound in H^k for u, in H^{k-1}
     for ∂_r u, or in H^{k-2} for ∂_r² u holds even in terms of
     ‖F‖_{δ-2, k-2} + ‖F‖_{C_{δ-2}, k-2} + ‖g‖_{H^k}.
-/
namespace OMA.S_mo_469935_c3
open MeasureTheory Set
noncomputable section

abbrev Mode := Σ l : ℕ, Fin (2 * l + 1)
abbrev Slice := Mode → ℝ
abbrev FieldR := ℝ → Slice

def eigen (i : Mode) : ℝ := (i.1 : ℝ) * ((i.1 : ℝ) + 1)
def energy (s : ℝ) (a : Slice) (i : Mode) : ℝ := (1 + eigen i) ^ s * a i ^ 2
def sob (s : ℝ) (a : Slice) : Prop := Summable (energy s a)
def sq (s : ℝ) (a : Slice) : ℝ := ∑' i, energy s a i
def sobNorm (s : ℝ) (a : Slice) : ℝ := Real.sqrt (sq s a)

def density (τ s : ℝ) (a : FieldR) (r : ℝ) : ℝ :=
  r ^ (-2 * τ - 1) * sq s (a r)

def weightedMem (τ s : ℝ) (a : FieldR) : Prop :=
  (∀ i, AEStronglyMeasurable (fun r => a r i) (volume.restrict (Ici (1 : ℝ)))) ∧
  (∀ᵐ r ∂volume.restrict (Ici (1 : ℝ)), sob s (a r)) ∧
  IntegrableOn (density τ s a) (Ici (1 : ℝ))

def weightedNorm (τ s : ℝ) (a : FieldR) : ℝ :=
  Real.sqrt (∫ r in Ici (1 : ℝ), density τ s a r)

def contMem (τ s : ℝ) (a : FieldR) : Prop :=
  (∀ r ∈ Ici (1 : ℝ), sob s (a r)) ∧
  (∀ r ∈ Ici (1 : ℝ), ∀ ε > 0, ∃ η > 0, ∀ t ∈ Ici (1 : ℝ), |t - r| < η →
    sobNorm s (fun i => a t i - a r i) < ε) ∧
  ∃ M : ℝ, ∀ r ∈ Ici (1 : ℝ), r ^ (-τ) * sobNorm s (a r) ≤ M

def contNorm (τ s : ℝ) (a : FieldR) : ℝ :=
  sSup ((fun r => r ^ (-τ) * sobNorm s (a r)) '' Ici (1 : ℝ))

def radialDerivative (a b : FieldR) : Prop :=
  ∀ i, (∀ R : ℝ, 1 ≤ R → AbsolutelyContinuousOnInterval (fun r => a r i) 1 R) ∧
    ∀ᵐ r ∂volume.restrict (Ioi (1 : ℝ)), HasDerivAt (fun t => a t i) (b r i) r

def secondDeriv (u v F : FieldR) : FieldR :=
  fun r i => F r i - (2 / r) * v r i + (eigen i / r ^ 2) * u r i

def IsSolution (k : ℕ) (δ : ℝ) (u v w F : FieldR) (g : Slice) : Prop :=
  sob (k : ℝ) g ∧
  weightedMem (δ - 2) ((k : ℝ) - 2) F ∧
  weightedMem δ (k : ℝ) u ∧
  weightedMem (δ - 1) ((k : ℝ) - 1) v ∧
  weightedMem (δ - 2) ((k : ℝ) - 2) w ∧
  radialDerivative u v ∧
  radialDerivative v w ∧
  (∀ᵐ r ∂volume.restrict (Ioi (1 : ℝ)), ∀ i,
    r ^ 2 * w r i + 2 * r * v r i - eigen i * u r i = r ^ 2 * F r i) ∧
  u 1 = g

theorem main :
    ∀ k : ℕ, 2 ≤ k → ∀ δ ∈ Ioo (-1 : ℝ) 0,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (u v w F : FieldR) (g : Slice),
        IsSolution k δ u v w F g →
        contMem δ ((k : ℝ) - 1 / 2) u ∧
        contMem (δ - 1) ((k : ℝ) - 3 / 2) v ∧
        ∀ r ∈ Ici (1 : ℝ), ∀ s ∈ Ici (1 : ℝ),
          r ^ (-δ) * sobNorm ((k : ℝ) - 1 / 2) (u r) +
            s ^ (-δ + 1) * sobNorm ((k : ℝ) - 3 / 2) (v s) ≤
            C * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g)) ∧
      (∀ α : ℝ, (k : ℝ) - 1 / 2 < α →
        ∀ C : ℝ, ∃ (u v w F : FieldR) (g : Slice) (r : ℝ),
          IsSolution k δ u v w F g ∧ r ∈ Ici (1 : ℝ) ∧ sob α (u r) ∧
          C * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) <
            r ^ (-δ) * sobNorm α (u r)) ∧
      (∀ β : ℝ, (k : ℝ) - 3 / 2 < β →
        ∀ C : ℝ, ∃ (u v w F : FieldR) (g : Slice) (s : ℝ),
          IsSolution k δ u v w F g ∧ s ∈ Ici (1 : ℝ) ∧ sob β (v s) ∧
          C * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) <
            s ^ (-δ + 1) * sobNorm β (v s)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v w F : FieldR) (g : Slice),
          IsSolution k δ u v w F g →
          contMem (δ - 2) ((k : ℝ) - 2) F →
          (∀ i, ∀ r ∈ Ioi (1 : ℝ), HasDerivAt (fun t => v t i) (secondDeriv u v F r i) r) ∧
          contMem δ ((k : ℝ) - ε) u ∧
          contMem (δ - 1) ((k : ℝ) - 1 - ε) v ∧
          contMem (δ - 2) ((k : ℝ) - 2 - ε) (secondDeriv u v F) ∧
          ∀ r ∈ Ici (1 : ℝ), ∀ s ∈ Ici (1 : ℝ), ∀ t ∈ Ici (1 : ℝ),
            r ^ (-δ) * sobNorm ((k : ℝ) - ε) (u r) +
              s ^ (-δ + 1) * sobNorm ((k : ℝ) - 1 - ε) (v s) +
              t ^ (-δ + 2) * sobNorm ((k : ℝ) - 2 - ε) (secondDeriv u v F t) ≤
              C * (contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g)) ∧
      (∀ C : ℝ, ∃ (u v w F : FieldR) (g : Slice) (r : ℝ),
        IsSolution k δ u v w F g ∧
        contMem (δ - 2) ((k : ℝ) - 2) F ∧
        (∀ i, ∀ t ∈ Ioi (1 : ℝ), HasDerivAt (fun x => v x i) (w t i) t) ∧
        (∀ t ∈ Ici (1 : ℝ), ∀ i,
          t ^ 2 * w t i + 2 * t * v t i - eigen i * u t i = t ^ 2 * F t i) ∧
        r ∈ Ici (1 : ℝ) ∧
        sob (k : ℝ) (u r) ∧ sob ((k : ℝ) - 1) (v r) ∧ sob ((k : ℝ) - 2) (w r) ∧
        let rhs :=
          weightedNorm (δ - 2) ((k : ℝ) - 2) F +
            contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g
        C * rhs < r ^ (-δ) * sobNorm (k : ℝ) (u r) ∧
        C * rhs < r ^ (-δ + 1) * sobNorm ((k : ℝ) - 1) (v r) ∧
        C * rhs < r ^ (-δ + 2) * sobNorm ((k : ℝ) - 2) (w r)) := by sorry

end
end OMA.S_mo_469935_c3
