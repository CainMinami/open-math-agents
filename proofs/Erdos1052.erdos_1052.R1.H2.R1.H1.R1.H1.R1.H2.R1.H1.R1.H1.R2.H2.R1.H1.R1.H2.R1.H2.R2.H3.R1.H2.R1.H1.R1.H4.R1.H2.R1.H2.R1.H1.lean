import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Certify 1 of the ordered roots in the 191 window.
The disjoint subtree certificate checks 64 nodes. -/
open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1

namespace Split191Part64

private abbrev Covers (s : ℕ × ℕ × List ℕ × ℕ × ℕ) : Prop := WindowCover.Covers s

private theorem empty : WindowCover.Closed [] := WindowCover.empty
private theorem add : type_of% @WindowCover.add := @WindowCover.add
private theorem node : type_of% @WindowCover.node := @WindowCover.node

private abbrev CutState := ℕ × ℕ × List ℕ × ℕ × ℕ
private def advance (s : CutState) (r : ℕ) : CutState :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
   r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (base : CutState) (xs : List ℕ) : CutState := xs.foldl advance base

private def start0 : CutState := (3114265530605764608, 1944653182753655077, [3967, 751, 191, 127, 73, 23, 11], 3967, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk start0 [6143]) := by
  have b6 : Covers (walk start0 [6143, 24571, 126943, 131071, 524287, 1048573, 4194271, 6152191]) := node empty (by decide +kernel)
  have b7 : Covers (walk start0 [6143, 24571, 126943, 131071, 524287, 1048573]) := node (add b6 empty) (by decide +kernel)
  have b5 : Covers (walk start0 [6143, 24571, 126943, 131071, 524287, 786271, 6152191]) := node empty (by decide +kernel)
  have b8 : Covers (walk start0 [6143, 24571, 126943, 131071, 524287, 786271]) := node (add b5 empty) (by decide +kernel)
  have b10 : Covers (walk start0 [6143, 24571, 126943]) := node (add b7 (add b8 empty)) (by decide +kernel)
  have b11 : Covers (walk start0 [6143, 24571, 94207]) := node empty (by decide +kernel)
  have b9 : Covers (walk start0 [6143, 24571, 131071, 149503]) := node empty (by decide +kernel)
  exact node (add b10 (add b11 (add b9 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk start0 [8191, 18541, 33791]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (walk start0 [8191, 18541, 35327, 131071]) := by
  have b47 : Covers (walk start0 [8191, 18541, 35327, 131071, 141307, 524287, 1048447]) := node empty (by decide +kernel)
  exact node (add b47 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk start0 [8191, 18541]) := by
  have b50 : Covers (walk start0 [8191, 18541, 36671, 126943]) := node empty (by decide +kernel)
  have b49 : Covers (walk start0 [8191, 18541, 36671, 131071, 146683, 524287, 1048447, 1048573]) := node empty (by decide +kernel)
  have b54 : Covers (walk start0 [8191, 18541, 36671]) := node (add b50 (add b49 empty)) (by decide +kernel)
  have b51 : Covers (walk start0 [8191, 18541, 67231, 94207, 126943, 131071, 524287, 537847, 1075693]) := node empty (by decide +kernel)
  have b52 : Covers (walk start0 [8191, 18541, 67231, 94207, 126943, 131071, 524287, 537847]) := node (add b51 empty) (by decide +kernel)
  have b53 : Covers (walk start0 [8191, 18541, 67231, 94207, 126943]) := node (add b52 empty) (by decide +kernel)
  have b55 : Covers (walk start0 [8191, 18541, 67231]) := node (add b53 empty) (by decide +kernel)
  exact node (add b54 (add b55 (add b56 (add b48 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : Covers (walk start0 [8191, 16381, 48767]) := by
  have b17 : Covers (walk start0 [8191, 16381, 48767, 126943, 131071, 524287, 1048573, 4194271, 6152191, 33554167]) := node empty (by decide +kernel)
  have b18 : Covers (walk start0 [8191, 16381, 48767, 126943, 131071, 524287, 1048573, 4194271]) := node (add b17 empty) (by decide +kernel)
  have b19 : Covers (walk start0 [8191, 16381, 48767, 126943, 131071, 524287, 1048573]) := node (add b18 empty) (by decide +kernel)
  have b20 : Covers (walk start0 [8191, 16381, 48767, 126943]) := node (add b19 empty) (by decide +kernel)
  exact node (add b20 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk start0 [8191, 16381, 67231, 94207, 126943, 524287, 537847, 1048573, 1075693, 6152191, 8605543]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk start0 [8191, 16381, 67231, 94207]) := by
  have b26 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573, 1075693, 2031103]) := node empty (by decide +kernel)
  have b23 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573, 1075693, 4194271, 6152191, 8605543]) := node empty (by decide +kernel)
  have b24 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573, 1075693, 4194271, 6152191, 16121887]) := node empty (by decide +kernel)
  have b25 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573, 1075693, 4194271, 6152191]) := node (add b23 (add b24 empty)) (by decide +kernel)
  have b27 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 1048573]) := node (add b26 (add b25 empty)) (by decide +kernel)
  have b28 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071, 524287, 537847, 786431]) := node empty (by decide +kernel)
  have b29 : Covers (walk start0 [8191, 16381, 67231, 94207, 131071]) := node (add b27 (add b28 empty)) (by decide +kernel)
  exact node (add b29 (add b22 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : Covers (walk start0 [8191, 16381, 67231]) := by
  have b21 : Covers (walk start0 [8191, 16381, 67231, 74167, 131071, 524287]) := node empty (by decide +kernel)
  have b34 : Covers (walk start0 [8191, 16381, 67231, 74167]) := node (add b21 empty) (by decide +kernel)
  have b31 : Covers (walk start0 [8191, 16381, 67231, 126943, 131071, 149503, 524287, 4194271]) := node empty (by decide +kernel)
  have b30 : Covers (walk start0 [8191, 16381, 67231, 126943, 131071, 149503, 524287, 6152191, 8605567]) := node empty (by decide +kernel)
  have b32 : Covers (walk start0 [8191, 16381, 67231, 126943, 131071, 149503, 524287, 6152191]) := node (add b30 empty) (by decide +kernel)
  have b33 : Covers (walk start0 [8191, 16381, 67231, 126943, 131071, 149503]) := node (add b31 (add b32 empty)) (by decide +kernel)
  have b36 : Covers (walk start0 [8191, 16381, 67231, 126943]) := node (add b33 empty) (by decide +kernel)
  exact node (add b34 (add b35 (add b36 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (walk start0 [8191, 16381, 74167]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : Covers (walk start0 [8191, 16381, 35051]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (walk start0 [8191, 16381, 33791]) := by
  have b13 : Covers (walk start0 [8191, 16381, 33791, 131071, 524287]) := node empty (by decide +kernel)
  exact node (add b13 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : Covers (walk start0 [8191, 16381, 36671, 131071]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk start0 [8191, 16381]) := by
  have b37 : Covers (walk start0 [8191, 16381, 94207, 126943, 131071, 149503, 388111]) := node empty (by decide +kernel)
  have b38 : Covers (walk start0 [8191, 16381, 94207]) := node (add b37 empty) (by decide +kernel)
  have b39 : Covers (walk start0 [8191, 16381, 26863]) := node empty (by decide +kernel)
  have b41 : Covers (walk start0 [8191, 16381, 28031]) := node empty (by decide +kernel)
  have b14 : Covers (walk start0 [8191, 16381, 35327, 131071, 524287, 1048573, 4194271]) := node empty (by decide +kernel)
  have b15 : Covers (walk start0 [8191, 16381, 35327, 131071]) := node (add b14 empty) (by decide +kernel)
  have b43 : Covers (walk start0 [8191, 16381, 35327]) := node (add b15 empty) (by decide +kernel)
  exact node (add b38 (add b39 (add b40 (add b41 (add b42 (add b43 (add b44 (add b45 (add b46 (add b16 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk start0 [8191]) := by
  have b57 : Covers (walk start0 [8191, 12143]) := node empty (by decide +kernel)
  exact node (add b57 (add b58 (add b59 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers start0 := by
  have b1 : Covers (walk start0 [6007, 36671]) := node empty (by decide +kernel)
  have b2 : Covers (walk start0 [6007, 28031]) := node empty (by decide +kernel)
  have b3 : Covers (walk start0 [6007, 35327]) := node empty (by decide +kernel)
  have b0 : Covers (walk start0 [6007, 26863, 126943, 131071, 524287]) := node empty (by decide +kernel)
  have b4 : Covers (walk start0 [6007, 26863]) := node (add b0 empty) (by decide +kernel)
  have b60 : Covers (walk start0 [6007]) := node (add b1 (add b2 (add b3 (add b4 empty)))) (by decide +kernel)
  have b12 : Covers (walk start0 [7933, 18541]) := node empty (by decide +kernel)
  exact node (add b60 (add b61 (add b62 (add b12 empty)))) (by decide +kernel)

theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro p hp high residue far T allowed balance st mem inv
  have covered : WindowCover.Closed [(3114265530605764608, 1944653182753655077, [3967, 751, 191, 127, 73, 23, 11], 3967, 5)] :=
    (WindowCover.add b63 WindowCover.empty)
  exact covered st mem p hp high residue far T allowed balance inv

end Split191Part64

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := Split191Part64.closed
