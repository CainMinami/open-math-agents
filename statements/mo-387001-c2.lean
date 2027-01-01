-- corrects: mo-387001
import Mathlib

/-!
MathOverflow 387001. Integration requires an orientation. Without closedness
there is no restriction on the value coming from the underlying manifold,
even with orientation fixed. We use the coordinate definition of integration
with a finite disjoint measurable subdivision subordinate to positive charts.
In Euclidean space we characterize absence of cancellation of oriented volumes.
-/

namespace OMA.S_mo_387001_c2
open Manifold MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev I := 𝓘(ℝ, V)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M]

abbrev Form (M : Type) [TopologicalSpace M] [ChartedSpace V M] :=
  (x : M) → TangentSpace I x →L[ℝ] ℝ

/-- A covector field with smooth coefficients locally in coordinates. -/
def Smooth (a : Form M) : Prop :=
  ∀ x : M, ∃ e : OpenPartialHomeomorph M V, e ∈ atlas V M ∧ x ∈ e.source ∧
    ∃ g : V → (V →L[ℝ] ℝ), ContDiffAt ℝ ∞ g (e x) ∧
      ∀ᶠ y in 𝓝 x, a y = (g (e y)).comp (mfderiv I I e y)

/-- Coordinate pieces have compact closure in their charts. The subdivision
has a piece with interior, as when taking successive differences of a finite
open shrinking of the atlas. -/
structure Subdivision (M : Type) [TopologicalSpace M] [ChartedSpace V M] (n : ℕ) where
  chart : Fin n → OpenPartialHomeomorph M V
  valid : ∀ i, chart i ∈ atlas V M
  oriented : ∀ i j x, x ∈ (chart i).source → x ∈ (chart j).source →
    0 < (fderiv ℝ ((chart j) ∘ (chart i).symm) (chart i x)).toLinearMap.det
  piece : Fin n → Set V
  measurable : ∀ i, MeasurableSet (piece i)
  compact : ∀ i, IsCompact (closure (piece i))
  inside : ∀ i, closure (piece i) ⊆ (chart i).target
  cover : ∀ x : M, ∃! i, x ∈ (chart i).source ∧ chart i x ∈ piece i
  room : ∃ i, (interior (piece i)).Nonempty

variable {n : ℕ}

/-- Coefficient of the triple wedge on the ordered coordinate vectors. -/
def wedge (a : Fin 3 → Form M) (e : OpenPartialHomeomorph M V) (u : V) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 3 =>
    a i (e.symm u) (mfderiv I I e.symm u (Pi.single j 1)))

def F (D : Subdivision M n) (a : Fin 3 → Form M) : ℝ :=
  ∑ i, ∫ u in D.piece i, wedge a (D.chart i) u

def signedVolume (X Y Z : V → V) (p : V) : ℝ :=
  Matrix.det (Matrix.of ![X p, Y p, Z p])

theorem main :
    (∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
      [ChartedSpace V M] [IsManifold I ∞ M] (n : ℕ) (D : Subdivision M n),
      Function.Surjective (fun a : {a : Fin 3 → Form M // ∀ i, Smooth (a i)} => F D a.val)) ∧
    (∀ X Y Z : V → V, Integrable (signedVolume X Y Z) →
      (|∫ p, signedVolume X Y Z p| = (∫ p, |signedVolume X Y Z p|) ↔
        (∀ᵐ p ∂volume, 0 ≤ signedVolume X Y Z p) ∨
        (∀ᵐ p ∂volume, signedVolume X Y Z p ≤ 0)) ∧
      (Continuous X → Continuous Y → Continuous Z → (∀ p, 0 ≤ signedVolume X Y Z p) →
        (0 < (∫ p, signedVolume X Y Z p) ↔ ∃ p, 0 < signedVolume X Y Z p))) := by sorry

end
end OMA.S_mo_387001_c2
