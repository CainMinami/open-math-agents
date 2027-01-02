import OMAStatements.S_mo_422310
import Mathlib

/-!
Source: https://mathoverflow.net/questions/422310
Credit: @Captain-Hank-Murphy
-/

open OMA.S_mo_422310

namespace OMA.P_mo_422310

theorem gc_iff {n : ℕ} (S : Set (E n)) : GeodesicallyConvex S ↔ Convex ℝ S := by
  rw [convex_iff_segment_subset]
  exact ⟨fun h x hx y hy => h x hx y hy, fun h x hx y hy => h hx hy⟩

theorem hull_eq {n : ℕ} (S : Set (E n)) : geodesicHull S = convexHull ℝ S := by
  apply Set.Subset.antisymm
  · exact Set.sInter_subset_of_mem ⟨(gc_iff _).2 (convex_convexHull ℝ S), subset_convexHull ℝ S⟩
  · apply convexHull_min
    · exact Set.subset_sInter fun T hT => hT.2
    · exact convex_sInter fun T hT => (gc_iff T).1 hT.1

end OMA.P_mo_422310

open OMA.P_mo_422310 in
theorem OMA.solution : type_of% @OMA.S_mo_422310.main := by
  intro n
  refine ⟨gc_iff, ?_, ?_, hull_eq, ?_, ?_⟩
  · intro ι F hF
    exact (gc_iff _).2 (convex_iInter fun i => (gc_iff _).1 (hF i))
  · intro S
    refine ⟨?_, ?_, ?_⟩
    · rw [hull_eq]; exact (gc_iff _).2 (convex_convexHull ℝ S)
    · rw [hull_eq]; exact subset_convexHull ℝ S
    · intro T hT hST
      rw [hull_eq]; exact convexHull_min hST ((gc_iff T).1 hT)
  · intro x r
    exact (gc_iff _).2 (convex_ball x r)
  · intro S hS
    rw [hull_eq]; exact hS.isCompact_convexHull ℝ
