import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/- H3 under the exact window through 383, with 1 initial state.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383CH3

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window383.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1823296664364757549056, 1139489704067741616803, [1471, 607, 487, 383, 127, 47, 43], 1471, 5)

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
private theorem b20 : Covers (walk [1531, 6143, 8191, 15583, 19423]) := by
  have b0 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 770047, 1048573]) := check empty (by decide +kernel)
  have b1 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 770047, 1048447, 1994623, 2096893]) := check empty (by decide +kernel)
  have b2 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 770047, 1048447, 1994623]) := check (add b1 empty) (by decide +kernel)
  have b3 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 770047, 1048447, 1572607, 1994623, 16777183]) := check empty (by decide +kernel)
  have b4 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 770047, 1048447, 1572607]) := check (add b3 empty) (by decide +kernel)
  have b5 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 770047]) := check (add b0 (add b2 (add b4 empty))) (by decide +kernel)
  have b6 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 1048447, 1048573, 1994623, 2096893, 3135487, 4194271]) := check empty (by decide +kernel)
  have b7 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 1048447, 1048573, 1994623, 2096893, 3135487]) := check (add b6 empty) (by decide +kernel)
  have b8 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 1048447, 1048573, 1994623]) := check (add b7 empty) (by decide +kernel)
  have b9 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 1048447, 1048573, 1572607, 1994623, 3135487, 12050431, 100335583]) := check empty (by decide +kernel)
  have b10 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 1048447, 1048573, 1572607, 1994623, 4194271, 12050431]) := check empty (by decide +kernel)
  have b11 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 1048447, 1048573, 1572607, 1994623]) := check (add b9 (add b10 empty)) (by decide +kernel)
  have b12 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 1048447, 1048573, 1572607]) := check (add b11 empty) (by decide +kernel)
  have b13 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 1048447]) := check (add b8 (add b12 empty)) (by decide +kernel)
  have b14 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287, 699007, 1048447]) := check empty (by decide +kernel)
  have b15 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 524287]) := check (add b5 (add b13 (add b14 empty))) (by decide +kernel)
  have b16 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071, 262111, 1572607]) := check empty (by decide +kernel)
  have b17 : Covers (walk [1531, 6143, 8191, 15583, 19423, 131071]) := check (add b15 (add b16 empty)) (by decide +kernel)
  have b18 : Covers (walk [1531, 6143, 8191, 15583, 19423, 195967]) := check empty (by decide +kernel)
  have b19 : Covers (walk [1531, 6143, 8191, 15583, 19423, 155383, 262111]) := check empty (by decide +kernel)
  exact check (add b17 (add b18 (add b19 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : Covers (walk [1531, 6143, 8191, 16381]) := by
  have b25 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287, 16777183]) := check empty (by decide +kernel)
  have b26 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287, 12050431, 25161727]) := check empty (by decide +kernel)
  have b27 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287, 12050431, 24100861]) := check empty (by decide +kernel)
  have b28 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287, 12050431, 16777183, 100646911, 3210739711]) := check empty (by decide +kernel)
  have b29 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287, 12050431, 16777183, 100646911, 2147483647]) := check empty (by decide +kernel)
  have b30 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287, 12050431, 16777183, 100646911, 3060809473]) := check empty (by decide +kernel)
  have b31 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287, 12050431, 16777183, 100646911]) := check (add b28 (add b29 (add b30 empty))) (by decide +kernel)
  have b32 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287, 12050431]) := check (add b26 (add b27 (add b31 empty))) (by decide +kernel)
  have b33 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287, 11184127]) := check empty (by decide +kernel)
  have b34 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 524287]) := check (add b25 (add b32 (add b33 empty))) (by decide +kernel)
  have b35 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383, 770047, 1572607]) := check empty (by decide +kernel)
  have b36 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 155383]) := check (add b34 (add b35 empty)) (by decide +kernel)
  have b37 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 195967, 524287, 1048573, 4194271, 6681511]) := check empty (by decide +kernel)
  have b38 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 195967, 524287, 1048573, 4194271]) := check (add b37 empty) (by decide +kernel)
  have b39 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 195967, 524287, 1048573]) := check (add b38 empty) (by decide +kernel)
  have b40 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 195967, 524287, 770047, 12050431]) := check empty (by decide +kernel)
  have b41 : Covers (walk [1531, 6143, 8191, 16381, 19423, 131071, 195967, 524287, 770047]) := check (add b40 empty) (by decide +kernel)
  have b42 : Covers (walk [1531, 6143, 8191, 16381, 19423]) := check (add b36 (add b39 (add b41 empty))) (by decide +kernel)
  exact check (add b42 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : Covers (walk [1523]) := by
  have b44 : Covers (walk [1523, 6091, 8191, 15583, 19423, 131071]) := check empty (by decide +kernel)
  have b45 : Covers (walk [1523, 6091, 8191, 15583, 19423, 194911]) := check empty (by decide +kernel)
  have b46 : Covers (walk [1523, 6091, 8191, 15583]) := check (add b44 (add b45 empty)) (by decide +kernel)
  have b47 : Covers (walk [1523, 6091, 8191, 16381, 19423, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  have b48 : Covers (walk [1523, 6091, 8191, 16381, 19423, 131071, 524287, 770047]) := check empty (by decide +kernel)
  exact check (add b46 (add b47 (add b48 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : Covers (walk [1531, 5503]) := by
  have b61 : Covers (walk [1531, 5503, 6143, 15583]) := check empty (by decide +kernel)
  have b62 : Covers (walk [1531, 5503, 6143, 19423, 131071, 155383]) := check empty (by decide +kernel)
  have b63 : Covers (walk [1531, 5503, 6143]) := check (add b61 (add b62 empty)) (by decide +kernel)
  have b64 : Covers (walk [1531, 5503, 8191, 16381]) := check empty (by decide +kernel)
  have b65 : Covers (walk [1531, 5503, 8191, 19423, 46751, 48991, 131071, 187003]) := check empty (by decide +kernel)
  have b66 : Covers (walk [1531, 5503, 8191, 19423, 46751]) := check (add b65 empty) (by decide +kernel)
  have b67 : Covers (walk [1531, 5503, 8191, 19423]) := check (add b66 empty) (by decide +kernel)
  have b68 : Covers (walk [1531, 5503, 8191, 15583, 48991, 93497, 131071, 262111]) := check empty (by decide +kernel)
  have b69 : Covers (walk [1531, 5503, 8191, 15583, 48991, 93497, 131071, 373987, 524287, 1048447]) := check empty (by decide +kernel)
  have b70 : Covers (walk [1531, 5503, 8191, 15583, 48991, 93497]) := check (add b68 (add b69 empty)) (by decide +kernel)
  have b71 : Covers (walk [1531, 5503, 8191, 15583, 48991, 131071]) := check empty (by decide +kernel)
  have b72 : Covers (walk [1531, 5503, 8191, 15583, 48991]) := check (add b70 (add b71 empty)) (by decide +kernel)
  have b73 : Covers (walk [1531, 5503, 8191]) := check (add b64 (add b67 (add b72 empty))) (by decide +kernel)
  exact check (add b63 (add b73 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : Covers (walk []) := by
  have b21 : Covers (walk [1531, 6143, 8191, 15583, 24571, 131071]) := check empty (by decide +kernel)
  have b22 : Covers (walk [1531, 6143, 8191, 15583, 24571, 48991, 524287, 1048573]) := check empty (by decide +kernel)
  have b23 : Covers (walk [1531, 6143, 8191, 15583, 24571, 48991, 524287]) := check (add b22 empty) (by decide +kernel)
  have b24 : Covers (walk [1531, 6143, 8191, 15583, 24571]) := check (add b21 (add b23 empty)) (by decide +kernel)
  have b50 : Covers (walk [1531, 5843, 8191, 16381, 19423]) := check empty (by decide +kernel)
  have b51 : Covers (walk [1531, 5843, 8191, 16381, 23371, 131071, 195967, 524287, 747871]) := check empty (by decide +kernel)
  have b52 : Covers (walk [1531, 5843, 8191, 16381]) := check (add b50 (add b51 empty)) (by decide +kernel)
  have b53 : Covers (walk [1531, 5843]) := check (add b52 empty) (by decide +kernel)
  have b54 : Covers (walk [1531, 8191]) := check empty (by decide +kernel)
  have b55 : Covers (walk [2297]) := check empty (by decide +kernel)
  have b56 : Covers (walk [1531, 4127]) := check empty (by decide +kernel)
  have b57 : Covers (walk [1531, 6143, 8191, 15583, 48991]) := check empty (by decide +kernel)
  have b58 : Covers (walk [5503]) := check empty (by decide +kernel)
  have b59 : Covers (walk [2063]) := check empty (by decide +kernel)
  have b60 : Covers (walk [4127]) := check empty (by decide +kernel)
  have b75 : Covers (walk [1531, 6143, 8191, 19423, 24571, 48991, 131071, 155383]) := check empty (by decide +kernel)
  have b76 : Covers (walk [1531, 6143, 8191, 19423, 24571, 48991, 131071, 262111, 524287, 770047, 786271, 12050431]) := check empty (by decide +kernel)
  have b77 : Covers (walk [1531, 6143, 8191, 19423, 24571, 48991, 131071, 262111, 524287, 770047]) := check (add b76 empty) (by decide +kernel)
  have b78 : Covers (walk [1531, 6143, 8191, 19423, 24571, 48991, 131071, 262111, 524287]) := check (add b77 empty) (by decide +kernel)
  have b79 : Covers (walk [1531, 6143, 8191, 19423]) := check (add b75 (add b78 empty)) (by decide +kernel)
  have b80 : Covers (walk [1531, 6143, 8191, 15583, 16381, 524287, 1048573, 1994623]) := check empty (by decide +kernel)
  have b81 : Covers (walk [1531, 6143, 8191, 15583, 16381, 524287, 1048573]) := check (add b80 empty) (by decide +kernel)
  have b82 : Covers (walk [1531, 6143, 8191, 15583, 16381, 524287, 1572607, 1994623, 3135487]) := check empty (by decide +kernel)
  have b83 : Covers (walk [1531, 6143, 8191, 15583, 16381, 524287, 1572607]) := check (add b82 empty) (by decide +kernel)
  have b84 : Covers (walk [1531, 6143, 8191, 15583, 16381, 524287, 770047]) := check empty (by decide +kernel)
  have b85 : Covers (walk [1531, 6143, 8191, 15583, 16381]) := check (add b81 (add b83 (add b84 empty))) (by decide +kernel)
  have b86 : Covers (walk [1531, 3061]) := check empty (by decide +kernel)
  have b87 : Covers (walk [1531, 7283]) := check empty (by decide +kernel)
  exact check (add b20 (add b24 (add b43 (add b49 (add b53 (add b54 (add b55 (add b56 (add b57 (add b58 (add b59 (add b60 (add b74 (add b79 (add b85 (add b86 (add b87 empty))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b88 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383CH3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := Window383CH3.solved
