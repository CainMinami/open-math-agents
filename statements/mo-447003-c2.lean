-- corrects: mo-447003
import Mathlib

/-!
MathOverflow 447003, conformal frame bundle construction.
η is the fixed unit-volume signature model on the standard fibre (for instance
diag(1,...,1,-1,...,-1)). C is a reduction of the tangent frame bundle to
its conformal group. D evaluates a positive density on arbitrary frames.
The reconstruction rule itself is dimension independent: take the common
frames of the two reductions as the orthonormal frames.
-/

namespace OMA.S_mo_447003_c2

open scoped Manifold ContDiff
open Module LinearMap

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]

abbrev T (d : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℝ) M] (x : M) :=
  TangentSpace 𝓘(ℝ, Fin d → ℝ) x

abbrev Frame (d : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℝ) M] (x : M) :=
  Basis (Fin d) ℝ (T d x)

def SmoothFieldAt (V : ∀ x : M, T d x) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, Fin d → ℝ) (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, Fin d → ℝ)) ∞
    (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, Fin d → ℝ) M)) x

def SmoothFrameAt (b : ∀ x : M, Frame d x) (x : M) : Prop :=
  (∀ i, SmoothFieldAt (fun y => b y i) x) ∧
  ∀ V : ∀ y : M, T d y, SmoothFieldAt V x → ∀ i,
    ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞ (fun y => (b y).repr (V y) i) x

/-- Each fibre is a full conformal orbit. Local smooth sections may be
extended arbitrarily within the fibres away from the point under test. -/
def Conformal (η : Matrix (Fin d) (Fin d) ℝ) (C : ∀ x : M, Set (Frame d x)) : Prop :=
  (∀ x, ∃ b : ∀ y : M, Frame d y, (∀ y, b y ∈ C y) ∧ SmoothFrameAt b x) ∧
  ∀ x, ∀ b ∈ C x, ∀ c : Frame d x, c ∈ C x ↔
    ∃ r : ℝ, 0 < r ∧ η.toBilin c = r • η.toBilin b

def Density (D : ∀ x : M, Frame d x → ℝ) : Prop :=
  (∀ x b, 0 < D x b) ∧
  (∀ x b c, D x c = |(b.toMatrix c).det| * D x b) ∧
  ∀ x (b : ∀ y : M, Frame d y), SmoothFrameAt b x →
    ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞ (fun y => D y (b y)) x

def SmoothMetric (g : ∀ x : M, LinearMap.BilinForm ℝ (T d x)) : Prop :=
  (∀ x, (g x).IsSymm ∧ (g x).Nondegenerate) ∧
  ∀ x (V W : ∀ y : M, T d y), SmoothFieldAt V x → SmoothFieldAt W x →
    ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞ (fun y => g y (V y) (W y)) x

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Fin d → ℝ) M]
      [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M],
    ∀ η : Matrix (Fin d) (Fin d) ℝ, η.IsSymm → |η.det| = 1 →
    ∀ (C : ∀ x : M, Set (Frame d x)) (D : ∀ x : M, Frame d x → ℝ),
    Conformal η C → Density D →
    (∀ x, ∃ b ∈ C x, D x b = 1) ∧
    ∃! g : ∀ x : M, LinearMap.BilinForm ℝ (T d x), SmoothMetric g ∧
      ∀ x (b : Frame d x),
        ((g x).toMatrix b = η ↔ b ∈ C x ∧ D x b = 1) ∧
        |((g x).toMatrix b).det| = D x b ^ 2 := by
  sorry

end OMA.S_mo_447003_c2
