import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-! The states in H3 of the exact window through 383.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383TH3

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window383.Covers s

-- The saved paths never have 9 ∣ r+1. Each generated state is checked independently.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1503724287050825859072, 939633590098008552809, [1213, 487, 383, 127, 47, 43, 23], 1213, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem check : type_of% @No37Window383.of_check := @No37Window383.of_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 3135487]) := by
  have b10 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 3135487, 4194271, 33548287]) := check empty (by decide +kernel)
  have b11 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 3135487, 4194271, 33554167]) := check empty (by decide +kernel)
  have b12 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 3135487, 4194271]) := check (add b10 (add b11 empty)) (by decide +kernel)
  exact check (add b12 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573]) := by
  have b3 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 1994623, 8454143]) := check empty (by decide +kernel)
  have b4 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 1994623, 11184127]) := check empty (by decide +kernel)
  have b5 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 1994623, 9043871]) := check empty (by decide +kernel)
  have b6 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 1994623, 18420991]) := check empty (by decide +kernel)
  have b7 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 1994623, 23928577]) := check empty (by decide +kernel)
  have b8 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 1994623]) := check (add b3 (add b4 (add b5 (add b6 (add b7 empty))))) (by decide +kernel)
  have b9 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1048573, 2929603]) := check empty (by decide +kernel)
  exact check (add b8 (add b9 (add b13 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287]) := by
  have b0 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 699007]) := check empty (by decide +kernel)
  have b1 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1994623, 2069503]) := check empty (by decide +kernel)
  have b2 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 1994623]) := check (add b1 empty) (by decide +kernel)
  have b15 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 770047, 4194271, 33554167, 195591937]) := check empty (by decide +kernel)
  have b16 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 770047, 4194271, 33554167]) := check (add b15 empty) (by decide +kernel)
  have b17 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 770047, 4194271]) := check (add b16 empty) (by decide +kernel)
  have b18 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 524287, 770047]) := check (add b17 empty) (by decide +kernel)
  exact check (add b0 (add b2 (add b14 (add b18 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : Covers (walk [1531, 8191, 15583, 66047]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : Covers (walk [1531, 8191, 15583, 93497]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : Covers (walk [1531, 8191, 15583, 15823, 126583, 131071]) := by
  have b29 : Covers (walk [1531, 8191, 15583, 15823, 126583, 131071, 524287, 770047, 1994623, 4194271]) := check empty (by decide +kernel)
  have b30 : Covers (walk [1531, 8191, 15583, 15823, 126583, 131071, 524287, 770047]) := check (add b29 empty) (by decide +kernel)
  have b31 : Covers (walk [1531, 8191, 15583, 15823, 126583, 131071, 524287, 1012663, 1994623, 3135487, 4194271, 16777183]) := check empty (by decide +kernel)
  have b32 : Covers (walk [1531, 8191, 15583, 15823, 126583, 131071, 524287, 1012663]) := check (add b31 empty) (by decide +kernel)
  have b33 : Covers (walk [1531, 8191, 15583, 15823, 126583, 131071, 524287, 1048447, 1048573]) := check empty (by decide +kernel)
  have b34 : Covers (walk [1531, 8191, 15583, 15823, 126583, 131071, 524287]) := check (add b30 (add b32 (add b33 empty))) (by decide +kernel)
  have b35 : Covers (walk [1531, 8191, 15583, 15823, 126583, 131071, 770047]) := check empty (by decide +kernel)
  exact check (add b34 (add b35 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : Covers (walk [1531, 8191, 15583, 15823]) := by
  have b37 : Covers (walk [1531, 8191, 15583, 15823, 126583]) := check (add b36 empty) (by decide +kernel)
  have b38 : Covers (walk [1531, 8191, 15583, 15823, 131071, 195967, 288767]) := check empty (by decide +kernel)
  have b39 : Covers (walk [1531, 8191, 15583, 15823, 131071, 195967, 262111]) := check empty (by decide +kernel)
  have b40 : Covers (walk [1531, 8191, 15583, 15823, 131071, 195967]) := check (add b38 (add b39 empty)) (by decide +kernel)
  have b41 : Covers (walk [1531, 8191, 15583, 15823, 131071, 262111, 308101]) := check empty (by decide +kernel)
  have b42 : Covers (walk [1531, 8191, 15583, 15823, 131071]) := check (add b40 (add b41 empty)) (by decide +kernel)
  exact check (add b37 (add b42 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (walk [1531, 8191, 15583, 16381, 189887]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : Covers (walk [1531, 8191, 15583, 35327]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (walk [1531, 8191, 15583, 48767]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (walk [1531, 8191, 15583, 16381, 167393]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (walk [1531, 8191, 15583, 16381, 195071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : Covers (walk [1531, 8191, 15583, 16381, 207551]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : Covers (walk [1531, 8191, 15583, 16381, 262127]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : Covers (walk [1531, 8191, 15583, 16381, 288767]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (walk [1531, 8191, 15583, 16381, 308101]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : Covers (walk [1531, 8191, 15583, 16381, 131071]) := by
  have b53 : Covers (walk [1531, 8191, 15583, 16381, 131071, 195967]) := check empty (by decide +kernel)
  have b54 : Covers (walk [1531, 8191, 15583, 16381, 131071, 144383]) := check empty (by decide +kernel)
  exact check (add b53 (add b54 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (walk [1531, 8191, 15583, 16381, 116447]) := by
  have b56 : Covers (walk [1531, 8191, 15583, 16381, 116447, 131071, 524287, 699007]) := check empty (by decide +kernel)
  exact check (add b56 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk [1531, 8191, 15583, 18047]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk [1531, 8191, 15583, 16381, 97007]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (walk [1531, 8191, 15583, 33023]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk [1531, 8191, 15583, 16381, 66047]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk [1531, 8191, 15583, 16381, 131063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers (walk [1531, 8191, 15583, 16381, 195967]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (walk [1531, 8191, 15583, 16381, 140207]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : Covers (walk [1531, 8191, 15583, 35051]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : Covers (walk [1531, 8191, 15583, 16381, 93497]) := by
  have b66 : Covers (walk [1531, 8191, 15583, 16381, 93497, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  have b67 : Covers (walk [1531, 8191, 15583, 16381, 93497, 131071, 524287]) := check (add b66 empty) (by decide +kernel)
  exact check (add b67 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : Covers (walk [1531, 8191, 15583, 18371]) := by
  have b69 : Covers (walk [1531, 8191, 15583, 18371, 73483, 131071, 524287]) := check empty (by decide +kernel)
  have b70 : Covers (walk [1531, 8191, 15583, 18371, 73483]) := check (add b69 empty) (by decide +kernel)
  exact check (add b70 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : Covers (walk [1531, 8191, 15583, 16381, 48991]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b73 : Covers (walk [1531, 8191, 15583, 24251]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : Covers (walk [1531, 8191, 15583, 34591]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (walk [1531, 8191, 15583, 16381, 48767]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : Covers (walk [1531, 8191, 15583, 25943]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b77 : Covers (walk [1531, 8191, 15583, 48991]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (walk [1531, 8191, 15583, 16381, 144383]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b79 : Covers (walk [1531, 8191, 15583, 16381, 141311]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b80 : Covers (walk [1531, 8191, 15583]) := by
  have b20 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 417271]) := check empty (by decide +kernel)
  have b21 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 308101, 4194271, 2147483647]) := check empty (by decide +kernel)
  have b22 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 308101, 4194271]) := check (add b21 empty) (by decide +kernel)
  have b23 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071, 308101]) := check (add b22 empty) (by decide +kernel)
  have b24 : Covers (walk [1531, 8191, 15583, 16381, 94207, 131071]) := check (add b19 (add b20 (add b23 empty))) (by decide +kernel)
  have b25 : Covers (walk [1531, 8191, 15583, 16381, 94207]) := check (add b24 empty) (by decide +kernel)
  have b26 : Covers (walk [1531, 8191, 15583, 16381, 334787]) := check empty (by decide +kernel)
  exact check (add b25 (add b26 (add b27 (add b28 (add b43 (add b44 (add b45 (add b46 (add b47 (add b48 (add b49 (add b50 (add b51 (add b52 (add b55 (add b57 (add b58 (add b59 (add b60 (add b61 (add b62 (add b63 (add b64 (add b65 (add b68 (add b71 (add b72 (add b73 (add b74 (add b75 (add b76 (add b77 (add b78 (add b79 empty)))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : Covers (walk [1531, 5503, 15583, 94207]) := by
  have b83 : Covers (walk [1531, 5503, 15583, 94207, 131071, 524287, 770047, 1048573, 1994623, 4194271, 255311743, 2147483647]) := check empty (by decide +kernel)
  have b84 : Covers (walk [1531, 5503, 15583, 94207, 131071, 524287, 770047, 1048573, 1994623, 4194271, 255311743, 2147477503]) := check empty (by decide +kernel)
  have b85 : Covers (walk [1531, 5503, 15583, 94207, 131071, 524287, 770047, 1048573, 1994623, 4194271, 255311743]) := check (add b83 (add b84 empty)) (by decide +kernel)
  have b86 : Covers (walk [1531, 5503, 15583, 94207, 131071, 524287, 770047]) := check (add b85 empty) (by decide +kernel)
  have b87 : Covers (walk [1531, 5503, 15583, 94207, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  have b88 : Covers (walk [1531, 5503, 15583, 94207, 131071, 524287]) := check (add b86 (add b87 empty)) (by decide +kernel)
  exact check (add b88 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b95 : Covers (walk [1531, 5843]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b96 : Covers (walk [1531, 8191, 46751]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : Covers (walk [1531, 11867]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b98 : Covers (walk [1531, 18047]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b99 : Covers (walk [1531, 18371]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b100 : Covers (walk [4127]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b101 : Covers (walk [5843]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b102 : Covers (walk [6143]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : Covers (walk [1471]) := by
  have b103 : Covers (walk [1471, 8191, 15583, 24251]) := check empty (by decide +kernel)
  have b104 : Covers (walk [1471, 8191, 15583, 33023, 98047, 131071, 262111]) := check empty (by decide +kernel)
  have b105 : Covers (walk [1471, 8191]) := check (add b103 (add b104 empty)) (by decide +kernel)
  have b106 : Covers (walk [1471, 6143, 15583, 131071, 308101]) := check empty (by decide +kernel)
  exact check (add b105 (add b106 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b110 : Covers (walk [2297]) := by
  have b108 : Covers (walk [2297, 5503, 8191, 9187, 16381]) := check empty (by decide +kernel)
  have b109 : Covers (walk [2297, 5503]) := check (add b108 empty) (by decide +kernel)
  exact check (add b109 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b113 : Covers (walk [1531, 6143]) := by
  have b111 : Covers (walk [1531, 6143, 15583, 48991, 94207, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  have b112 : Covers (walk [1531, 6143, 15583, 48991]) := check (add b111 empty) (by decide +kernel)
  exact check (add b112 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b115 : Covers (walk [1531, 8191, 8831]) := by
  have b114 : Covers (walk [1531, 8191, 8831, 48991, 131071, 524287]) := check empty (by decide +kernel)
  exact check (add b114 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b116 : Covers (walk [1531, 8191, 16381]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b117 : Covers (walk [1531, 4127]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b118 : Covers (walk [1531, 8191, 11867]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b119 : Covers (walk [5503]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b120 : Covers (walk [1531, 8191, 34591]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers (walk [1531, 8831]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : Covers (walk [1531, 8191, 18047]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers (walk [1531, 8191, 24251]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b127 : Covers (walk [1531, 8191, 8647]) := by
  have b124 : Covers (walk [1531, 8191, 8647, 48991, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  have b125 : Covers (walk [1531, 8191, 8647, 48991, 131071, 524287, 1048447]) := check empty (by decide +kernel)
  have b126 : Covers (walk [1531, 8191, 8647, 48991]) := check (add b124 (add b125 empty)) (by decide +kernel)
  exact check (add b126 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b131 : Covers (walk [1531, 8191, 15823]) := by
  have b128 : Covers (walk [1531, 8191, 15823, 16381, 126583, 131071, 308101]) := check empty (by decide +kernel)
  have b129 : Covers (walk [1531, 8191, 15823, 16381, 126583]) := check (add b128 empty) (by decide +kernel)
  have b130 : Covers (walk [1531, 8191, 15823, 16381]) := check (add b129 empty) (by decide +kernel)
  exact check (add b130 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b134 : Covers (walk [2161]) := by
  have b132 : Covers (walk [2161, 5503, 8191, 15583, 16381, 69151, 131071]) := check empty (by decide +kernel)
  have b133 : Covers (walk [2161, 5503]) := check (add b132 empty) (by decide +kernel)
  exact check (add b133 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b137 : Covers (walk [2207]) := by
  have b135 : Covers (walk [2207, 5503, 8191, 15583, 16381, 35311, 131071, 524287, 1129951]) := check empty (by decide +kernel)
  have b136 : Covers (walk [2207, 5503, 8191, 15583, 16381, 35311, 131071, 524287]) := check (add b135 empty) (by decide +kernel)
  exact check (add b136 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b138 : Covers (walk [2063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b139 : Covers (walk [1531, 15583]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b140 : Covers (walk [1531, 15823]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b141 : Covers (walk [1531, 8191, 18371]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b142 : Covers (walk [1531, 8191, 25943]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b143 : Covers (walk [1531, 8191, 33023]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b144 : Covers (walk [1531, 8191, 35051]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b145 : Covers (walk [1531, 8191, 35327]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b146 : Covers (walk []) := by
  have b81 : Covers (walk [1531, 5503, 15583, 131071]) := check empty (by decide +kernel)
  have b82 : Covers (walk [1531, 5503, 15583, 48991]) := check empty (by decide +kernel)
  have b90 : Covers (walk [1531, 5503, 15583]) := check (add b81 (add b82 (add b89 empty))) (by decide +kernel)
  have b91 : Covers (walk [1531, 5503]) := check (add b90 empty) (by decide +kernel)
  have b92 : Covers (walk [1523, 8191, 15583]) := check empty (by decide +kernel)
  have b93 : Covers (walk [1523]) := check (add b92 empty) (by decide +kernel)
  have b94 : Covers (walk [1531, 8647]) := check empty (by decide +kernel)
  exact check (add b80 (add b91 (add b93 (add b94 (add b95 (add b96 (add b97 (add b98 (add b99 (add b100 (add b101 (add b102 (add b107 (add b110 (add b113 (add b115 (add b116 (add b117 (add b118 (add b119 (add b120 (add b121 (add b122 (add b123 (add b127 (add b131 (add b134 (add b137 (add b138 (add b139 (add b140 (add b141 (add b142 (add b143 (add b144 (add b145 empty)))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b146 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383TH3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := Window383TH3.solved
