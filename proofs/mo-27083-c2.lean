import OMAStatements.S_mo_27083_c2

open OMA.S_mo_27083_c2

/- 从十二个五边形和二十个六边形的边界出发。每次选一条公共边，
使两个回路沿该边反向行进，然后交换它们在边的一端的后续路线。
下面直接给出合并后的循环顶点序列。 -/
private def route : List ℕ :=
  [1, 2, 24, 27, 31, 86, 90, 95, 139, 140, 141, 119, 118, 113, 69,
   64, 60, 5, 1, 12, 17, 22, 121, 126, 131, 142, 138, 83, 82, 73,
   74, 30, 25, 14, 18, 73, 74, 79, 83, 82, 126, 131, 129, 125, 121,
   126, 82, 73, 18, 22, 121, 125, 70, 61, 17, 22, 18, 14, 12, 17,
   61, 60, 5, 4, 48, 51, 56, 100, 105, 107, 103, 99, 44, 43, 38,
   36, 40, 44, 43, 87, 92, 103, 99, 100, 105, 116, 112, 57, 56, 100,
   99, 44, 40, 51, 56, 57, 53, 48, 51, 40, 36, 3, 4, 48, 53,
   64, 60, 61, 70, 69, 64, 53, 57, 112, 113, 69, 70, 125, 129, 118,
   113, 112, 116, 119, 118, 129, 131, 142, 141, 119, 116, 105, 107, 140, 141,
   142, 138, 139, 140, 107, 103, 92, 95, 139, 138, 83, 79, 90, 95, 92,
   87, 86, 90, 79, 74, 30, 31, 86, 87, 43, 38, 27, 31, 30, 25,
   24, 27, 38, 36, 3, 2, 24, 25, 14, 12, 1, 2, 3, 4, 5]

private theorem sameVisits (a b : List ℕ)
    (h : a.insertionSort (· ≤ ·) = b.insertionSort (· ≤ ·)) : a.Perm b := by
  have ha := List.perm_insertionSort (· ≤ ·) a
  rw [h] at ha
  exact ha.symm.trans (List.perm_insertionSort (· ≤ ·) b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_27083_c2.main := by
  refine ⟨route, ?_, ?_, ?_⟩
  · apply sameVisits
    decide +kernel
  · apply sameVisits
    decide +kernel
  · decide +kernel
