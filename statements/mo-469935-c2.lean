-- corrects: mo-469935
import Mathlib

/-!
The two-supremum estimate in https://mathoverflow.net/questions/469935.
Use real orthonormal spherical harmonic coordinates on S², with all 2ℓ+1
coordinates of degree ℓ. The spectral H^k norm uses (1 - Δ_S²)^(k/2).
The Euclidean exterior equation is multiplied by r². The first two radial
jets are represented by their locally absolutely continuous coefficients,
with the derivative identities imposed almost everywhere. Separate radii
express the sum of the two suprema without any boundedness convention.
-/
namespace OMA.S_mo_469935_c2
open MeasureTheory Set
noncomputable section

abbrev Mode := Σ l : ℕ, Fin (2*l+1)
abbrev Slice := Mode → ℝ
abbrev FieldR := ℝ → Slice

def eigen (i : Mode) : ℝ := (i.1 : ℝ) * (i.1 + 1 : ℝ)
def energy (k : ℕ) (a : Slice) (i : Mode) : ℝ := (1 + eigen i)^k * a i ^ 2
def sob (k : ℕ) (a : Slice) : Prop := Summable (energy k a)
def sq (k : ℕ) (a : Slice) : ℝ := ∑' i, energy k a i
def density (τ : ℝ) (k : ℕ) (a : FieldR) (r : ℝ) :=
  r ^ (-2 * τ - 1) * sq k (a r)
def weightedMem (τ : ℝ) (k : ℕ) (a : FieldR) : Prop :=
  (∀ i, AEStronglyMeasurable (fun r => a r i) (volume.restrict (Ici 1))) ∧
  (∀ᵐ r ∂volume.restrict (Ici (1 : ℝ)), sob k (a r)) ∧
  IntegrableOn (density τ k a) (Ici 1)
def weightedNorm (τ : ℝ) (k : ℕ) (a : FieldR) : ℝ :=
  Real.sqrt (∫ r in Ici (1 : ℝ), density τ k a r)
def radialDerivative (a b : FieldR) : Prop :=
  ∀ i, (∀ R : ℝ, 1 ≤ R → AbsolutelyContinuousOnInterval (fun r => a r i) 1 R) ∧
    ∀ᵐ r ∂volume.restrict (Ioi (1 : ℝ)), HasDerivAt (fun t => a t i) (b r i) r

theorem main : ∀ k : ℕ, 2 ≤ k → ∀ δ ∈ Ioo (-1 : ℝ) 0,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v w F : FieldR) (g : Slice),
      sob k g → weightedMem (δ - 2) (k - 2) F →
      weightedMem δ k u → weightedMem (δ - 1) (k - 1) v →
      weightedMem (δ - 2) (k - 2) w →
      radialDerivative u v → radialDerivative v w →
      (∀ᵐ r ∂volume.restrict (Ioi (1 : ℝ)), ∀ i,
        r^2 * w r i + 2*r * v r i - eigen i * u r i = r^2 * F r i) →
      u 1 = g →
      ∀ r ∈ Ici (1 : ℝ), ∀ s ∈ Ici (1 : ℝ),
        sob k (u r) ∧ sob (k - 1) (v s) ∧
        r ^ (-δ) * Real.sqrt (sq k (u r)) +
          s ^ (-δ + 1) * Real.sqrt (sq (k - 1) (v s)) ≤
          C * (weightedNorm (δ - 2) (k - 2) F + Real.sqrt (sq k g)) := by sorry
end
end OMA.S_mo_469935_c2
