-- corrects: mo-280601
import Mathlib

/-!
# A finite configuration criterion for regular simplices
https://mathoverflow.net/questions/280601

As in the spherical examples, distances are ambient distances on the
vertices and on each whole edge. Different edges must not create extra
identifications. We do not prescribe graph path distances across edges.

Use all oriented edges, including constant edges. Barycentric coordinates
identify their common endpoints and reversed copies. On each edge the
sup distance of the coordinate vectors is the difference of parameters.
-/
namespace OMA.S_mo_280601_c2
open scoped ENNReal Bundle ContDiff
open Bundle
noncomputable section

abbrev Label (k : ℕ) := (Fin k × Fin k) × Set.Icc (0 : ℝ) 1

def bary {k : ℕ} (a : Label k) (i : Fin k) : ℝ :=
  (if i = a.1.1 then 1 - a.2.val else 0) + (if i = a.1.2 then a.2.val else 0)

variable {k : ℕ} {X : Type} [EMetricSpace X]

def Realizes (d : ℝ → ℝ) (f : Label k → X) : Prop :=
  Continuous f ∧ (∀ a b, f a = f b ↔ bary a = bary b) ∧
  ∀ a b, a.1 = b.1 → edist (f a) (f b) = ENNReal.ofReal (d (dist (bary a) (bary b)))

/-- Every finite sample can be placed independently. At each positive
resolution r there is a common positive separation for sample points
at least r apart in barycentric coordinates. Only finitely many
resolutions are tested at once. A can pin a specified vertex. -/
def FiniteTest (k : ℕ) (d : ℝ → ℝ) (K : Set X) (A : Label k → Set X) : Prop :=
  ∃ δ : ℝ → ℝ≥0∞, (∀ r > 0, 0 < δ r) ∧
    ∀ (S : Finset (Label k)) (R : Finset ℝ), ∃ g : S → K,
      (∀ a : S, (g a).val ∈ A a.val) ∧
      ∀ a b : S,
        (bary a.val = bary b.val → g a = g b) ∧
        (a.val.1 = b.val.1 → edist (g a) (g b) =
          ENNReal.ofReal (d (dist (bary a.val) (bary b.val)))) ∧
        ∀ r ∈ R, 0 < r → r ≤ dist (bary a.val) (bary b.val) → δ r ≤ edist (g a) (g b)

def pin (a : Label k) (p : X) (b : Label k) : Set X :=
  {x | b = a → x = p}

/- CP^n in its rank-one Hermitian projector model P = z z*, ‖z‖ = 1.
The ambient Euclidean norm is Frobenius. With Fubini–Study diameter π/2,
‖P-Q‖ = √2 sin(distance), so the following chord prescription on every
subsegment specifies exactly its Fubini–Study length. -/
abbrev Ambient (n : ℕ) := EuclideanSpace ℂ (Fin (n+1) × Fin (n+1))

def projector {n : ℕ} (z : EuclideanSpace ℂ (Fin (n+1))) : Ambient n :=
  WithLp.toLp 2 (fun ij => z ij.1 * star (z ij.2))

def CP (n : ℕ) : Set (Ambient n) :=
  projector '' Metric.sphere (0 : EuclideanSpace ℂ (Fin (n+1))) 1

def chord (ℓ t : ℝ) := Real.sqrt 2 * Real.sin (ℓ * t)

/-- Graph of Fubini–Study distance in projector coordinates. -/
def FSAt {n : ℕ} (P Q : Ambient n) (s : ℝ) : Prop :=
  s ∈ Set.Icc 0 (Real.pi / 2) ∧
  edist P Q = ENNReal.ofReal (Real.sqrt 2 * Real.sin s)

def CPEmbeds (n k : ℕ) (ℓ : ℝ) : Prop :=
  ∃ f : Label k → Ambient n, Set.range f ⊆ CP n ∧ Continuous f ∧
    (∀ a b, f a = f b ↔ bary a = bary b) ∧
    ∀ a b, a.1 = b.1 → FSAt (f a) (f b) (ℓ * dist (bary a) (bary b))

/-- The vertex-only question in unit homogeneous coordinates. -/
def CPVertices (n k : ℕ) (ℓ : ℝ) : Prop :=
  ∃ z : Fin k → EuclideanSpace ℂ (Fin (n+1)), (∀ i, ‖z i‖ = 1) ∧
    ∀ i j, i ≠ j → Real.arccos ‖inner ℂ (z i) (z j)‖ = ℓ

/-- General criterion, its fixed-origin version for transitive spaces
(including connected Riemannian symmetric spaces), and a compact
projector test for complex projective space. -/
theorem main : ∀ (k : ℕ), 2 ≤ k → ∀ ℓ : ℝ, 0 < ℓ →
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
       (M : Type) [EMetricSpace M] [ChartedSpace E M]
       [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
       [RiemannianBundle (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
       [IsContMDiffRiemannianBundle (modelWithCornersSelf ℝ E) ∞ E
         (fun x : M => TangentSpace (modelWithCornersSelf ℝ E) x)]
       [IsRiemannianManifold (modelWithCornersSelf ℝ E) M],
       ((∃ f : Label k → M, Realizes (ℓ * ·) f) ↔
         ∃ K : Set M, IsCompact K ∧ FiniteTest k (ℓ * ·) K (fun _ => Set.univ)) ∧
       ((∀ x y : M, ∃ e : IsometryEquiv M M, e x = y) →
         ∀ (i : Fin k) (p : M), (∃ f : Label k → M, Realizes (ℓ * ·) f) ↔
           ∃ K : Set M, IsCompact K ∧
             FiniteTest k (ℓ * ·) K (pin ((i,i), ⟨0, by simp⟩) p))) ∧
    (∀ n : ℕ, (CPEmbeds n k ℓ ↔
        ℓ ≤ Real.pi / 2 ∧ FiniteTest k (chord ℓ) (CP n) (fun _ => Set.univ)) ∧
      (CPVertices n k (Real.pi / 2) ↔ k ≤ n + 1)) := by sorry

end
end OMA.S_mo_280601_c2

