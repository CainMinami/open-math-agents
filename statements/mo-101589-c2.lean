-- corrects: mo-101589
import Mathlib

/-!
# Convexified threshold of a function
Anton Sukhinov, https://mathoverflow.net/questions/101589 (CC BY-SA 3.0).
Adapted from mo-101589 by @TeranUpchurch.

Both searches scan vertex subsets, comparing actual costs on their closed convex hulls.
The discrete scan terminates after the full power set, including the empty polygon.
For the integral problem use any finite nets of mesh 1/(n+1) of the indicated box.
At each stage compare nonempty subsets (a singleton already represents zero area).
Return the indicator of any subsequential Hausdorff limit. The entire sequence of
losses converges to its loss, even in case of ties. This is a limiting construction
using exact polygon integrals and real comparisons, with no computability assumption
on the input. Finset.toList permits arbitrary scan order.
-/

namespace OMA.S_mo_101589_c2

open MeasureTheory Metric Filter Topology
noncomputable section

abbrev Plane := ℝ × ℝ

def bin (S : Set Plane) : Plane → ℝ := S.indicator (fun _ => 1)

def radius (R : ℝ) : ℝ := max R 0 + 1

/-- `c` takes only the values `0` and `1`, and its support is convex. -/
def IsConvexBinary (c : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, c p = 0 ∨ c p = 1) ∧ Convex ℝ (Function.support c)

/-- The source's objective `∬_{x² + y² < R} |f(x,y) - c(x,y)| dx dy`. -/
noncomputable def objective (R : ℝ) (f c : ℝ × ℝ → ℝ) : ℝ :=
  ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R}, |f q - c q|

open scoped Classical in
/-- The discrete objective `∑_{p_i ∈ P} (1 - v(p_i)) + ∑_{p_i ∉ P} v(p_i)`. -/
noncomputable def discreteCost {N : ℕ} (p : Fin N → ℝ × ℝ) (v : Fin N → ℝ)
    (P : Set (ℝ × ℝ)) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i => p i ∈ P), (1 - v i)) +
    ∑ i ∈ Finset.univ.filter (fun i => p i ∉ P), v i

def scan {α : Type} (cost : α → ℝ) (start : α) : List α → α
  | [] => start
  | a :: as =>
    let b := scan cost start as
    if cost a ≤ cost b then a else b

def polygon (S : Finset Plane) := convexHull ℝ (S : Set Plane)

def discreteSearch {N : ℕ} (p : Fin N → Plane) (v : Fin N → ℝ) : Finset Plane :=
  let cost := fun I : Finset (Fin N) => discreteCost p v (polygon (I.image p))
  (scan cost ∅ (Finset.univ.powerset.toList)).image p

def Grids (R : ℝ) (G : ℕ → Finset Plane) : Prop :=
  ∀ n, (G n : Set Plane) ⊆ closedBall (0 : Plane) (radius R) ∧
    ∀ x ∈ closedBall (0 : Plane) (radius R), ∃ y ∈ G n, dist x y < 1 / ((n : ℝ) + 1)

open scoped Classical in
def stage (R : ℝ) (f : Plane → ℝ) (g : Finset Plane) : Set Plane :=
  polygon (scan (fun S => objective R f (bin (polygon S))) g
    (g.powerset.filter Finset.Nonempty).toList)

def LimitShape (A : ℕ → Set Plane) (K : Set Plane) : Prop :=
  IsClosed K ∧ ∀ ε > 0, ∀ᶠ n in atTop,
    (∀ x ∈ K, ∃ y ∈ A n, dist x y < ε) ∧
    (∀ y ∈ A n, ∃ x ∈ K, dist y x < ε)

theorem main :
    (∀ R : ℝ, ∃ G, Grids R G) ∧
    (∀ (R : ℝ) (f : Plane → ℝ), Integrable f → (∀ q, 0 ≤ f q ∧ f q ≤ 1) →
      (∀ q : Plane, R ≤ q.1 ^ 2 + q.2 ^ 2 → f q = 0) →
      ∀ G, Grids R G →
      let A := fun n => stage R f (G n)
      (∃ (φ : ℕ → ℕ) (K : Set Plane), StrictMono φ ∧ LimitShape (A ∘ φ) K) ∧
      ∀ (φ : ℕ → ℕ) (K : Set Plane), StrictMono φ → LimitShape (A ∘ φ) K →
        IsConvexBinary (bin K) ∧
        Tendsto (fun n => objective R f (bin (A n))) atTop (𝓝 (objective R f (bin K))) ∧
        ∀ t, IsConvexBinary t → objective R f (bin K) ≤ objective R f t) ∧
    (∀ (N : ℕ) (p : Fin N → Plane) (v : Fin N → ℝ), Function.Injective p →
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      ∀ T : Finset Plane, discreteCost p v (polygon (discreteSearch p v)) ≤
        discreteCost p v (polygon T)) := by sorry

end
end OMA.S_mo_101589_c2
