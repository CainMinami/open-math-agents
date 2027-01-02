import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/- H2 for the prefix ending with 367 → 487 → 733.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Window367AH2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 2.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 9 = 0 then 2 else if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1433040955279147008, 896355539050834183, [733, 487, 127, 47, 43, 19], 733, 4)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem check : type_of% @No37Window367.of_check := @No37Window367.of_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 196870111]) := by
  have b5 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 196870111, 255311743, 1073733343, 2147483647]) := check empty (by decide +kernel)
  have b6 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 196870111, 255311743, 1073733343]) := check (add b5 empty) (by decide +kernel)
  have b7 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 196870111, 255311743]) := check (add b6 empty) (by decide +kernel)
  have b8 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 196870111, 384303103, 1073733343]) := check empty (by decide +kernel)
  have b9 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 196870111, 384303103]) := check (add b8 empty) (by decide +kernel)
  exact check (add b7 (add b9 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623]) := by
  have b0 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 49217527]) := check empty (by decide +kernel)
  have b1 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 255311743]) := check empty (by decide +kernel)
  have b2 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 190650367]) := check empty (by decide +kernel)
  have b3 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 233783257, 384303103]) := check empty (by decide +kernel)
  have b4 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167, 233783257]) := check (add b3 empty) (by decide +kernel)
  have b11 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191, 33554167]) := check (add b1 (add b2 (add b4 (add b10 empty)))) (by decide +kernel)
  have b12 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1994623, 2096893, 4194271, 6152191]) := check (add b0 (add b11 empty)) (by decide +kernel)
  exact check (add b12 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 49217527, 98435053]) := by
  have b24 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 49217527, 98435053, 365514847]) := check empty (by decide +kernel)
  have b25 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 49217527, 98435053, 382967807]) := check empty (by decide +kernel)
  have b26 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 49217527, 98435053, 384303103, 1073733343, 1610283007]) := check empty (by decide +kernel)
  have b27 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 49217527, 98435053, 384303103, 1073733343]) := check (add b26 empty) (by decide +kernel)
  have b28 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 49217527, 98435053, 384303103]) := check (add b27 empty) (by decide +kernel)
  exact check (add b24 (add b25 (add b28 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191]) := by
  have b19 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 37741007]) := check empty (by decide +kernel)
  have b20 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 33810431]) := check empty (by decide +kernel)
  have b21 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 39845887, 196870111, 384303103]) := check empty (by decide +kernel)
  have b22 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 39845887, 196870111]) := check (add b21 empty) (by decide +kernel)
  have b23 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167, 39845887]) := check (add b22 empty) (by decide +kernel)
  have b30 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 33554167]) := check (add b19 (add b20 (add b23 (add b29 empty)))) (by decide +kernel)
  have b31 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573, 4194271, 6152191, 29878297]) := check empty (by decide +kernel)
  exact check (add b30 (add b31 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 1994623, 6152191, 49217527]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 1994623, 6152191, 44728351]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 1994623, 6152191, 39845887, 67108351, 2147483647]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761]) := by
  have b34 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 2096893, 6152191, 16777183]) := check empty (by decide +kernel)
  have b35 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 2096893]) := check (add b34 empty) (by decide +kernel)
  have b36 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 2795521, 5591041, 6152191, 196870111]) := check empty (by decide +kernel)
  have b37 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 2795521, 5591041]) := check (add b36 empty) (by decide +kernel)
  have b38 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 2795521, 4194271, 16777183, 33554167]) := check empty (by decide +kernel)
  have b39 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 2795521, 4194271]) := check (add b38 empty) (by decide +kernel)
  have b40 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1397761, 2795521]) := check (add b37 (add b39 empty)) (by decide +kernel)
  exact check (add b35 (add b40 (add b41 (add b42 (add b43 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 2739647]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447]) := by
  have b14 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1776461]) := check empty (by decide +kernel)
  have b15 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1144523]) := check empty (by decide +kernel)
  have b16 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 2096893]) := check empty (by decide +kernel)
  have b17 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1254683]) := check empty (by decide +kernel)
  have b18 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1853183]) := check empty (by decide +kernel)
  have b33 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 1048573]) := check (add b32 empty) (by decide +kernel)
  have b45 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048447, 3145721]) := check empty (by decide +kernel)
  exact check (add b13 (add b14 (add b15 (add b16 (add b17 (add b18 (add b33 (add b44 (add b45 (add b46 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048573]) := by
  have b50 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048573, 1397761, 2795521, 5591041]) := check empty (by decide +kernel)
  have b51 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048573, 1397761, 2795521]) := check (add b50 empty) (by decide +kernel)
  have b52 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048573, 1397761, 1994623, 6152191, 44728351]) := check empty (by decide +kernel)
  have b53 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048573, 1397761, 1994623, 6152191, 49217527]) := check empty (by decide +kernel)
  have b54 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1048573, 1397761, 1994623, 6152191]) := check (add b52 (add b53 empty)) (by decide +kernel)
  exact check (add b51 (add b54 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271]) := by
  have b48 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1254683]) := check empty (by decide +kernel)
  have b49 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1776461]) := check empty (by decide +kernel)
  have b56 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1397761]) := check empty (by decide +kernel)
  have b57 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 786431]) := check empty (by decide +kernel)
  have b58 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1994623]) := check empty (by decide +kernel)
  have b59 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1853183]) := check empty (by decide +kernel)
  have b60 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786271, 1144523]) := check empty (by decide +kernel)
  exact check (add b47 (add b48 (add b49 (add b55 (add b56 (add b57 (add b58 (add b59 (add b60 empty))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761, 2096893, 2795521]) := by
  have b68 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761, 2096893, 2795521, 6152191, 67108351, 196870111]) := check empty (by decide +kernel)
  have b69 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761, 2096893, 2795521, 6152191, 67108351]) := check (add b68 empty) (by decide +kernel)
  exact check (add b69 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b73 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1397761, 1994623, 2096893, 2795521, 4194271]) := by
  have b72 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1397761, 1994623, 2096893, 2795521, 4194271, 5591041, 6152191, 16777183]) := check empty (by decide +kernel)
  exact check (add b72 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447]) := by
  have b62 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761, 1994623, 2096893, 44728351, 67108351, 255311743]) := check empty (by decide +kernel)
  have b63 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761, 1994623, 2096893]) := check (add b62 empty) (by decide +kernel)
  have b64 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761, 1994623, 2795521, 6152191, 2147477503]) := check empty (by decide +kernel)
  have b65 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761, 1994623, 2795521, 6152191, 2147483647, 4084987903]) := check empty (by decide +kernel)
  have b66 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761, 1994623, 2795521, 6152191]) := check (add b64 (add b65 empty)) (by decide +kernel)
  have b67 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761, 1994623]) := check (add b63 (add b66 empty)) (by decide +kernel)
  have b71 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048447, 1048573, 1397761]) := check (add b67 (add b70 empty)) (by decide +kernel)
  exact check (add b71 (add b73 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b83 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 562943]) := by
  have b81 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 562943, 1048447]) := check empty (by decide +kernel)
  have b82 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 562943, 1397761]) := check empty (by decide +kernel)
  exact check (add b81 (add b82 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b85 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786431]) := by
  have b84 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 786431, 1048447]) := check empty (by decide +kernel)
  exact check (add b84 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b87 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1048573]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1397761]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1144523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b90 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287]) := by
  have b75 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 1254683]) := check empty (by decide +kernel)
  have b76 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 744727, 786271, 1048447, 16777183, 67108351, 536866807]) := check empty (by decide +kernel)
  have b77 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 744727, 786271, 1048447]) := check (add b76 empty) (by decide +kernel)
  have b78 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 744727, 786271, 1994623, 4194271, 6152191]) := check empty (by decide +kernel)
  have b79 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 744727, 786271]) := check (add b77 (add b78 empty)) (by decide +kernel)
  have b80 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 744727]) := check (add b79 empty) (by decide +kernel)
  have b86 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 524287, 780287]) := check empty (by decide +kernel)
  exact check (add b61 (add b74 (add b75 (add b80 (add b83 (add b85 (add b86 (add b87 (add b88 (add b89 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b98 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 1048447]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b99 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 780287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b100 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 786431]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b103 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 456607]) := by
  have b101 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 456607, 524287, 1048573]) := check empty (by decide +kernel)
  have b102 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 456607, 524287]) := check (add b101 empty) (by decide +kernel)
  exact check (add b102 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b104 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 562943]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b105 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 786271]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b106 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 744727]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 196583]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b108 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 288383]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b109 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 334247]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b110 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 195071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b111 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071]) := by
  have b91 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 262111, 1397761]) := check empty (by decide +kernel)
  have b92 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 262111, 786271, 4194271, 6152191, 33554167, 49217527, 98435053]) := check empty (by decide +kernel)
  have b93 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 262111, 786271, 4194271, 6152191, 33554167, 49217527]) := check (add b92 empty) (by decide +kernel)
  have b94 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 262111, 786271, 4194271, 6152191, 33554167]) := check (add b93 empty) (by decide +kernel)
  have b95 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 262111, 786271]) := check (add b94 empty) (by decide +kernel)
  have b96 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 262111]) := check (add b91 (add b95 empty)) (by decide +kernel)
  have b97 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 131071, 190753]) := check empty (by decide +kernel)
  exact check (add b90 (add b96 (add b97 (add b98 (add b99 (add b100 (add b103 (add b104 (add b105 (add b106 (add b107 (add b108 (add b109 (add b110 empty)))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b119 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 195071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b120 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 196583]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 456607]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 83561]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571]) := by
  have b112 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 262111]) := check empty (by decide +kernel)
  have b113 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 288383]) := check empty (by decide +kernel)
  have b114 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 334247]) := check empty (by decide +kernel)
  have b115 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 115823]) := check empty (by decide +kernel)
  have b116 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 190753]) := check empty (by decide +kernel)
  have b117 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 93497]) := check empty (by decide +kernel)
  have b118 : Covers (walk [751, 5503, 6143, 8191, 15583, 24571, 132071]) := check empty (by decide +kernel)
  exact check (add b111 (add b112 (add b113 (add b114 (add b115 (add b116 (add b117 (add b118 (add b119 (add b120 (add b121 (add b122 (add b123 empty))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b139 : Covers (walk [751, 5503, 6143, 8191, 16381]) := by
  have b132 : Covers (walk [751, 5503, 6143, 8191, 16381, 24571, 131071, 195071]) := check empty (by decide +kernel)
  have b133 : Covers (walk [751, 5503, 6143, 8191, 16381, 24571, 131071, 288383]) := check empty (by decide +kernel)
  have b134 : Covers (walk [751, 5503, 6143, 8191, 16381, 24571, 131071, 456607]) := check empty (by decide +kernel)
  have b135 : Covers (walk [751, 5503, 6143, 8191, 16381, 24571, 131071, 393143]) := check empty (by decide +kernel)
  have b136 : Covers (walk [751, 5503, 6143, 8191, 16381, 24571, 131071, 524287, 622477, 713941, 786271, 1048573]) := check empty (by decide +kernel)
  have b137 : Covers (walk [751, 5503, 6143, 8191, 16381, 24571, 131071, 524287, 622477]) := check (add b136 empty) (by decide +kernel)
  have b138 : Covers (walk [751, 5503, 6143, 8191, 16381, 24571]) := check (add b132 (add b133 (add b134 (add b135 (add b137 empty))))) (by decide +kernel)
  exact check (add b138 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b140 : Covers (walk [751, 5503, 6143, 8191, 24571]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b141 : Covers (walk [751, 5503, 6143, 8191, 28537]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b142 : Covers (walk [751, 5503, 6143, 8191, 46751]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b143 : Covers (walk [751, 5503, 6143, 8191, 36857]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b144 : Covers (walk [751, 5503, 6143, 8191, 9011]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b145 : Covers (walk [751, 5503, 6143, 8191, 14591]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b146 : Covers (walk [751, 5503, 6143, 8191]) := by
  have b125 : Covers (walk [751, 5503, 6143, 8191, 15583, 28537]) := check empty (by decide +kernel)
  have b126 : Covers (walk [751, 5503, 6143, 8191, 15583, 36857]) := check empty (by decide +kernel)
  have b127 : Covers (walk [751, 5503, 6143, 8191, 15583, 58367]) := check empty (by decide +kernel)
  have b128 : Covers (walk [751, 5503, 6143, 8191, 15583, 48767]) := check empty (by decide +kernel)
  have b129 : Covers (walk [751, 5503, 6143, 8191, 15583, 93497]) := check empty (by decide +kernel)
  have b130 : Covers (walk [751, 5503, 6143, 8191, 15583, 83561]) := check empty (by decide +kernel)
  have b131 : Covers (walk [751, 5503, 6143, 8191, 15583]) := check (add b124 (add b125 (add b126 (add b127 (add b128 (add b129 (add b130 empty))))))) (by decide +kernel)
  exact check (add b131 (add b139 (add b140 (add b141 (add b142 (add b143 (add b144 (add b145 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b154 : Covers (walk [751, 5503, 9011]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b155 : Covers (walk [751, 5503]) := by
  have b147 : Covers (walk [751, 5503, 6143, 15583]) := check empty (by decide +kernel)
  have b148 : Covers (walk [751, 5503, 6143, 9011]) := check empty (by decide +kernel)
  have b149 : Covers (walk [751, 5503, 6143, 14591]) := check empty (by decide +kernel)
  have b150 : Covers (walk [751, 5503, 6143]) := check (add b146 (add b147 (add b148 (add b149 empty)))) (by decide +kernel)
  have b151 : Covers (walk [751, 5503, 6007]) := check empty (by decide +kernel)
  have b152 : Covers (walk [751, 5503, 5843]) := check empty (by decide +kernel)
  have b153 : Covers (walk [751, 5503, 8191]) := check empty (by decide +kernel)
  exact check (add b150 (add b151 (add b152 (add b153 (add b154 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b164 : Covers (walk [751, 6007, 6143, 8191, 15583, 16381, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b165 : Covers (walk [751, 6007, 6143, 8191, 15583, 16381]) := by
  have b157 : Covers (walk [751, 6007, 6143, 8191, 15583, 16381, 131071, 4194271, 11184127]) := check empty (by decide +kernel)
  have b158 : Covers (walk [751, 6007, 6143, 8191, 15583, 16381, 131071, 4194271, 7469887]) := check empty (by decide +kernel)
  have b159 : Covers (walk [751, 6007, 6143, 8191, 15583, 16381, 131071, 4194271, 8454143]) := check empty (by decide +kernel)
  have b160 : Covers (walk [751, 6007, 6143, 8191, 15583, 16381, 131071, 4194271, 6692863]) := check empty (by decide +kernel)
  have b161 : Covers (walk [751, 6007, 6143, 8191, 15583, 16381, 131071, 4194271]) := check (add b157 (add b158 (add b159 (add b160 empty)))) (by decide +kernel)
  have b162 : Covers (walk [751, 6007, 6143, 8191, 15583, 16381, 131071]) := check (add b161 empty) (by decide +kernel)
  have b163 : Covers (walk [751, 6007, 6143, 8191, 15583, 16381, 252151]) := check empty (by decide +kernel)
  exact check (add b162 (add b163 (add b164 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b172 : Covers (walk [751, 6007, 6143, 8191, 15583]) := by
  have b166 : Covers (walk [751, 6007, 6143, 8191, 15583, 24571, 93497, 131071, 252151]) := check empty (by decide +kernel)
  have b167 : Covers (walk [751, 6007, 6143, 8191, 15583, 24571, 93497, 131071, 262111, 373987]) := check empty (by decide +kernel)
  have b168 : Covers (walk [751, 6007, 6143, 8191, 15583, 24571, 93497]) := check (add b166 (add b167 empty)) (by decide +kernel)
  have b169 : Covers (walk [751, 6007, 6143, 8191, 15583, 24571, 58367]) := check empty (by decide +kernel)
  have b170 : Covers (walk [751, 6007, 6143, 8191, 15583, 24571, 66047]) := check empty (by decide +kernel)
  have b171 : Covers (walk [751, 6007, 6143, 8191, 15583, 24571, 115823]) := check empty (by decide +kernel)
  exact check (add b165 (add b168 (add b169 (add b170 (add b171 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b181 : Covers (walk [751, 4397, 6007, 8191, 15583, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b182 : Covers (walk [751, 4397]) := by
  have b174 : Covers (walk [751, 4397, 6143, 8191, 16381, 131071, 524287, 1048573, 1572607, 6152191]) := check empty (by decide +kernel)
  have b175 : Covers (walk [751, 4397, 6143, 8191, 16381]) := check (add b174 empty) (by decide +kernel)
  have b176 : Covers (walk [751, 4397, 6143, 8191, 15583, 131071]) := check empty (by decide +kernel)
  have b177 : Covers (walk [751, 4397, 6143]) := check (add b175 (add b176 empty)) (by decide +kernel)
  have b178 : Covers (walk [751, 4397, 5503, 8191, 46751]) := check empty (by decide +kernel)
  have b179 : Covers (walk [751, 4397, 5503]) := check (add b178 empty) (by decide +kernel)
  have b180 : Covers (walk [751, 4397, 5843]) := check empty (by decide +kernel)
  exact check (add b177 (add b179 (add b180 (add b181 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b189 : Covers (walk [751, 5843]) := by
  have b187 : Covers (walk [751, 5843, 6143]) := check empty (by decide +kernel)
  have b188 : Covers (walk [751, 5843, 6007, 8191, 16381]) := check empty (by decide +kernel)
  exact check (add b187 (add b188 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b191 : Covers (walk [751, 2063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b192 : Covers (walk [751, 6143]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b193 : Covers (walk [751, 5471]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b194 : Covers (walk [751, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b195 : Covers (walk [751]) := by
  have b156 : Covers (walk [751, 6007, 6143, 8191, 16381]) := check empty (by decide +kernel)
  have b173 : Covers (walk [751, 6007]) := check (add b156 (add b172 empty)) (by decide +kernel)
  have b183 : Covers (walk [751, 4127, 6143, 8191, 24571, 131071, 264127]) := check empty (by decide +kernel)
  have b184 : Covers (walk [751, 4127, 6143, 8191, 24571, 131071, 262111, 524221, 524287, 786271]) := check empty (by decide +kernel)
  have b185 : Covers (walk [751, 4127, 6143]) := check (add b183 (add b184 empty)) (by decide +kernel)
  have b186 : Covers (walk [751, 4127]) := check (add b185 empty) (by decide +kernel)
  have b190 : Covers (walk [751, 1823]) := check empty (by decide +kernel)
  exact check (add b155 (add b173 (add b182 (add b186 (add b189 (add b190 (add b191 (add b192 (add b193 (add b194 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b203 : Covers (walk [773]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b204 : Covers (walk [1367]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b205 : Covers (walk []) := by
  have b196 : Covers (walk [911]) := check empty (by decide +kernel)
  have b197 : Covers (walk [761]) := check empty (by decide +kernel)
  have b198 : Covers (walk [1031]) := check empty (by decide +kernel)
  have b199 : Covers (walk [1523]) := check empty (by decide +kernel)
  have b200 : Covers (walk [1151]) := check empty (by decide +kernel)
  have b201 : Covers (walk [1823]) := check empty (by decide +kernel)
  have b202 : Covers (walk [2063]) := check empty (by decide +kernel)
  exact check (add b195 (add b196 (add b197 (add b198 (add b199 (add b200 (add b201 (add b202 (add b203 (add b204 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b205 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window367AH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := Window367AH2.solved
