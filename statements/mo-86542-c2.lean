-- corrects: mo-86542
import Mathlib

/-!
Relationship between sequential compactness of a convex set and its extremal points,
https://mathoverflow.net/questions/86542
Credit: @pankajarm
Partial answer: in any Hausdorff locally convex real topological vector space (no first countability assumed), a
compact convex set X with only finitely many extreme points equals the convex hull of its extreme points and is
sequentially compact. So the question's hypothesis (automatic for finitely many extreme points) does give sequential
compactness in the finite case; the case of infinitely many extreme points, and general topological vector spaces that
are not locally convex, are not covered.
-/

namespace OMA.S_mo_86542_c2

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (X : Set E),
    IsCompact X → Convex ℝ X → (X.extremePoints ℝ).Finite →
      X = convexHull ℝ (X.extremePoints ℝ) ∧ IsSeqCompact X := by sorry

end OMA.S_mo_86542_c2
