import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Certify 7 of the ordered roots in the 191 window.
The disjoint subtree certificate checks 61 nodes. -/
open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1

namespace Split191Part61

private abbrev Covers (s : ℕ × ℕ × List ℕ × ℕ × ℕ) : Prop := WindowCover.Covers s

private theorem empty : WindowCover.Closed [] := WindowCover.empty
private theorem add : type_of% @WindowCover.add := @WindowCover.add
private theorem node : type_of% @WindowCover.node := @WindowCover.node

private abbrev CutState := ℕ × ℕ × List ℕ × ℕ × ℕ
private def advance (s : CutState) (r : ℕ) : CutState :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
   r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (base : CutState) (xs : List ℕ) : CutState := xs.foldl advance base

private def start1 : CutState := (1035327636504576, 646865033365771, [991, 191, 127, 73, 47, 23, 11], 991, 5)
private def start2 : CutState := (1536292621910016, 960180084844651, [1471, 191, 127, 73, 47, 31, 11], 1471, 5)
private def start3 : CutState := (3597730139187707904, 2246621007451474973, [4583, 751, 127, 73, 31, 23, 11], 4583, 6)
private def start4 : CutState := (3297919294255398912, 2059361739538216531, [4201, 751, 127, 73, 31, 23], 4201, 5)
private def start5 : CutState := (795281914331136, 496734904532141, [761, 191, 73, 47, 31, 23, 11], 761, 6)
private def start6 : CutState := (2238378350122893312, 1397581604242669681, [2851, 751, 191, 127, 73, 11], 2851, 5)
private def start7 : CutState := (6179870662295814144, 3859403707542103963, [7873, 751, 191, 73, 23, 11], 7873, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b87 : Covers (walk start1 [2207]) := by
  have b81 : Covers (walk start1 [2207, 7927, 8191, 16381]) := node empty (by decide +kernel)
  have b84 : Covers (walk start1 [2207, 7927]) := node (add b81 empty) (by decide +kernel)
  have b82 : Covers (walk start1 [2207, 8191, 9343, 16381, 35311, 70621, 131071, 524287, 1048573]) := node empty (by decide +kernel)
  have b83 : Covers (walk start1 [2207, 8191, 9343, 16381, 35311, 70621, 131071, 524287]) := node (add b82 empty) (by decide +kernel)
  exact node (add b84 (add b83 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : Covers (walk start1 [1471]) := by
  have b64 : Covers (walk start1 [1471, 9343, 131071, 524287, 4194271, 12050431]) := node empty (by decide +kernel)
  have b65 : Covers (walk start1 [1471, 9343, 131071, 524287]) := node (add b64 empty) (by decide +kernel)
  have b66 : Covers (walk start1 [1471, 9343, 131071]) := node (add b65 empty) (by decide +kernel)
  exact node (add b66 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b79 : Covers (walk start1 [2161, 7927]) := by
  have b75 : Covers (walk start1 [2161, 7927, 8191, 16381, 67231]) := node empty (by decide +kernel)
  have b73 : Covers (walk start1 [2161, 7927, 8191, 16381, 69151, 131071, 524287, 2212831]) := node empty (by decide +kernel)
  have b74 : Covers (walk start1 [2161, 7927, 8191, 16381, 69151, 131071]) := node (add b73 empty) (by decide +kernel)
  have b77 : Covers (walk start1 [2161, 7927, 8191, 16381]) := node (add b75 (add b74 empty)) (by decide +kernel)
  have b76 : Covers (walk start1 [2161, 7927, 8191, 18541, 69151, 131071, 262111]) := node empty (by decide +kernel)
  exact node (add b77 (add b76 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b80 : Covers (walk start1 [2161, 6143]) := by
  have b72 : Covers (walk start1 [2161, 6143, 8191, 67231]) := node empty (by decide +kernel)
  exact node (add b72 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (walk start1 [2161, 8191, 9343]) := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : Covers start1 := by
  have b68 : Covers (walk start1 [1523, 8191, 131071, 149503]) := node empty (by decide +kernel)
  have b67 : Covers (walk start1 [1523, 8191, 131071, 262111, 524221]) := node empty (by decide +kernel)
  have b69 : Covers (walk start1 [1523, 8191, 131071, 262111]) := node (add b67 empty) (by decide +kernel)
  have b70 : Covers (walk start1 [1523, 8191, 131071]) := node (add b68 (add b69 empty)) (by decide +kernel)
  have b85 : Covers (walk start1 [1523]) := node (add b70 empty) (by decide +kernel)
  have b71 : Covers (walk start1 [2111, 8191]) := node empty (by decide +kernel)
  have b86 : Covers (walk start1 [2111]) := node (add b71 empty) (by decide +kernel)
  exact node (add b85 (add b86 (add b87 (add b88 (add b79 (add b80 (add b78 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : Covers (walk start2 [1523]) := by
  have b96 : Covers (walk start2 [1523, 3967]) := node empty (by decide +kernel)
  have b92 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 253951, 524287, 1048573, 3079627]) := node empty (by decide +kernel)
  have b91 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 253951, 524287, 1048573, 4194271, 8126431]) := node empty (by decide +kernel)
  have b93 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 253951, 524287, 1048573]) := node (add b92 (add b91 empty)) (by decide +kernel)
  have b94 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 253951]) := node (add b93 empty) (by decide +kernel)
  have b90 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071, 194911, 524287, 12050431]) := node empty (by decide +kernel)
  have b95 : Covers (walk start2 [1523, 6091, 8191, 9343, 16381, 131071]) := node (add b94 (add b90 empty)) (by decide +kernel)
  exact node (add b96 (add b95 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b98 : Covers start2 := by
  exact node (add b97 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b100 : Covers (walk start3 [8191, 9343, 63487, 131071, 524287]) := by
  have b99 : Covers (walk start3 [8191, 9343, 63487, 131071, 524287, 1048447, 2096893]) := node empty (by decide +kernel)
  exact node (add b99 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : Covers start3 := by
  have b106 : Covers (walk start3 [8191, 16381]) := node empty (by decide +kernel)
  have b102 : Covers (walk start3 [8191, 9343, 94207, 131071, 253951, 507901]) := node empty (by decide +kernel)
  have b103 : Covers (walk start3 [8191, 9343, 94207, 131071, 253951]) := node (add b102 empty) (by decide +kernel)
  have b104 : Covers (walk start3 [8191, 9343, 94207]) := node (add b103 empty) (by decide +kernel)
  have b101 : Covers (walk start3 [8191, 9343, 73327, 131071, 262111]) := node empty (by decide +kernel)
  have b105 : Covers (walk start3 [8191, 9343, 73327]) := node (add b101 empty) (by decide +kernel)
  exact node (add b106 (add b104 (add b105 (add b100 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b115 : Covers start4 := by
  have b113 : Covers (walk start4 [6007]) := node empty (by decide +kernel)
  have b114 : Covers (walk start4 [6143]) := node empty (by decide +kernel)
  have b110 : Covers (walk start4 [8191, 16381, 26863]) := node empty (by decide +kernel)
  have b111 : Covers (walk start4 [8191, 16381]) := node (add b110 empty) (by decide +kernel)
  have b109 : Covers (walk start4 [8191, 9343, 260461]) := node empty (by decide +kernel)
  have b108 : Covers (walk start4 [8191, 9343, 253951, 524287]) := node empty (by decide +kernel)
  have b112 : Covers (walk start4 [8191, 9343]) := node (add b109 (add b108 empty)) (by decide +kernel)
  exact node (add b113 (add b114 (add b111 (add b112 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : Covers start5 := by
  have b118 : Covers (walk start5 [3967, 8191, 9343, 126943]) := node empty (by decide +kernel)
  have b117 : Covers (walk start5 [3967, 8191, 9343, 131071, 524287, 1048573]) := node empty (by decide +kernel)
  have b116 : Covers (walk start5 [3967, 8191, 9343, 131071, 524287, 1048447, 4194271]) := node empty (by decide +kernel)
  have b119 : Covers (walk start5 [3967, 8191, 9343]) := node (add b118 (add b117 (add b116 empty))) (by decide +kernel)
  have b120 : Covers (walk start5 [3967]) := node (add b119 empty) (by decide +kernel)
  have b121 : Covers (walk start5 [4201]) := node empty (by decide +kernel)
  exact node (add b120 (add b121 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers start6 := by
  exact node empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : Covers start7 := by
  exact node empty (by decide +kernel)

theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro p hp high residue far T allowed balance st mem inv
  have covered : WindowCover.Closed [(1035327636504576, 646865033365771, [991, 191, 127, 73, 47, 23, 11], 991, 5),
      (1536292621910016, 960180084844651, [1471, 191, 127, 73, 47, 31, 11], 1471, 5),
      (3597730139187707904, 2246621007451474973, [4583, 751, 127, 73, 31, 23, 11], 4583, 6),
      (3297919294255398912, 2059361739538216531, [4201, 751, 127, 73, 31, 23], 4201, 5),
      (795281914331136, 496734904532141, [761, 191, 73, 47, 31, 23, 11], 761, 6),
      (2238378350122893312, 1397581604242669681, [2851, 751, 191, 127, 73, 11], 2851, 5),
      (6179870662295814144, 3859403707542103963, [7873, 751, 191, 73, 23, 11], 7873, 5)] :=
    (WindowCover.add b89 (WindowCover.add b98 (WindowCover.add b107 (WindowCover.add b115 (WindowCover.add b122 (WindowCover.add b123 (WindowCover.add b124 WindowCover.empty)))))))
  exact covered st mem p hp high residue far T allowed balance inv

end Split191Part61

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := Split191Part61.closed
