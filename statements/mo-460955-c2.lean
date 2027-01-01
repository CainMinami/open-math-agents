-- corrects: mo-460955
import Mathlib

/-!
Grothendieck's nuclear expansions on real locally convex spaces, including
Banach spaces. Boundedness is tested by all continuous seminorms. The
approximation property is uniform approximation on compact sets by finite
sums of rank-one maps. The trace formula is absolute for each expansion,
and descends to the operator under the approximation property.
See G. L. Litvinov, arXiv:1108.1721, Theorem 1.
-/
namespace OMA.S_mo_460955_c2
open Filter Topology

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

structure Expansion (T : E →L[ℝ] E) where
  a : ℕ → ℝ
  f : ℕ → E →L[ℝ] ℝ
  y : ℕ → E
  summable : Summable (fun n => ‖a n‖)
  equicont : ∃ U ∈ 𝓝 (0 : E), ∀ n x, x ∈ U → ‖f n x‖ ≤ 1
  bounded : ∀ p : Seminorm ℝ E, Continuous p → ∃ r > 0, ∀ n, p (y n) < r
  represents : ∀ x, HasSum (fun n => a n • (f n x • y n)) (T x)

def Nuclear (T : E →L[ℝ] E) : Prop := Nonempty (Expansion T)

def ApproximationProperty (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  ∀ K : Set E, IsCompact K → ∀ U ∈ 𝓝 (0 : E),
    ∃ (m : ℕ) (g : Fin m → E →L[ℝ] ℝ) (z : Fin m → E),
      ∀ x ∈ K, x - ∑ j, g j x • z j ∈ U

theorem main :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
      (T : E →L[ℝ] E), Nuclear T →
      (∀ d : Expansion T, Summable (fun n => ‖d.a n * d.f n (d.y n)‖)) ∧
      (ApproximationProperty E → ∃! t : ℝ, ∀ d : Expansion T,
        HasSum (fun n => d.a n * d.f n (d.y n)) t) := by
  sorry
end OMA.S_mo_460955_c2
