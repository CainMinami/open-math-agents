import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/- H3 under the exact window through 383, with 9 initial states.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383BH3

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window383.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (4174708211712, 2620475359877, [383, 127, 61, 47, 43, 23, 19], 383, 5)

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
private theorem b21 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007]) := by
  have b0 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 15823, 19423]) := check empty (by decide +kernel)
  have b1 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 15823]) := check (add b0 empty) (by decide +kernel)
  have b2 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 15607, 18013, 131071]) := check empty (by decide +kernel)
  have b3 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 15607, 18013]) := check (add b2 empty) (by decide +kernel)
  have b4 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 15607, 19423, 131071, 262111, 499423]) := check empty (by decide +kernel)
  have b5 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 15607, 19423, 131071]) := check (add b4 empty) (by decide +kernel)
  have b6 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 15607]) := check (add b3 (add b5 empty)) (by decide +kernel)
  have b7 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 16381, 19423, 94207, 131071, 524287, 783487]) := check empty (by decide +kernel)
  have b8 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 16381, 19423, 94207]) := check (add b7 empty) (by decide +kernel)
  have b9 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 16381, 18013, 131071]) := check empty (by decide +kernel)
  have b10 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 16381]) := check (add b8 (add b9 empty)) (by decide +kernel)
  have b11 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 12241, 24481, 131071, 262111]) := check empty (by decide +kernel)
  have b12 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 12241, 24481, 131071, 524287, 1048447, 1048573, 4194271, 200548351]) := check empty (by decide +kernel)
  have b13 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 12241, 24481, 131071, 524287, 1048447, 1048573]) := check (add b12 empty) (by decide +kernel)
  have b14 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 12241, 24481, 131071, 524287, 1048447]) := check (add b13 empty) (by decide +kernel)
  have b15 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 12241, 24481, 131071]) := check (add b11 (add b14 empty)) (by decide +kernel)
  have b16 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 18013, 19423, 131071, 144103, 249727]) := check empty (by decide +kernel)
  have b17 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 18013, 19423, 131071, 144103, 155383, 262111]) := check empty (by decide +kernel)
  have b18 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 18013, 19423, 131071]) := check (add b16 (add b17 empty)) (by decide +kernel)
  have b19 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 18013, 19423, 94207, 131071, 144103, 524287]) := check empty (by decide +kernel)
  have b20 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 9007, 18013, 19423, 94207, 131071]) := check (add b19 empty) (by decide +kernel)
  exact check (add b1 (add b6 (add b10 (add b15 (add b18 (add b20 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk [563, 607, 1531, 1951, 3061, 5503]) := by
  have b22 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 8191]) := check empty (by decide +kernel)
  have b23 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 12241]) := check empty (by decide +kernel)
  have b24 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 9007, 18013]) := check empty (by decide +kernel)
  have b25 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 9007]) := check (add b24 empty) (by decide +kernel)
  have b26 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 8191, 19423, 131071, 524287, 783487, 1048573]) := check empty (by decide +kernel)
  have b27 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 8191, 19423, 131071, 524287, 783487]) := check (add b26 empty) (by decide +kernel)
  have b28 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 8191, 19423, 131071, 524287, 1048447, 1048573, 2096893]) := check empty (by decide +kernel)
  have b29 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 8191, 19423, 131071, 524287, 1048447, 1048573]) := check (add b28 empty) (by decide +kernel)
  have b30 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 8191, 19423, 131071, 524287, 1048447, 1397761, 2795521]) := check empty (by decide +kernel)
  have b31 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 8191, 19423, 131071, 524287, 1048447]) := check (add b29 (add b30 empty)) (by decide +kernel)
  have b32 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 8191, 19423, 131071, 524287]) := check (add b27 (add b31 empty)) (by decide +kernel)
  have b33 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 8191, 19423, 131071]) := check (add b32 empty) (by decide +kernel)
  have b34 : Covers (walk [563, 607, 1531, 1951, 3061, 5503, 6121, 8191, 19423]) := check (add b33 empty) (by decide +kernel)
  exact check (add b22 (add b23 (add b25 (add b34 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers (walk [563, 607, 1531]) := by
  have b36 : Covers (walk [563, 607, 1531, 1951, 2251, 3061]) := check empty (by decide +kernel)
  have b37 : Covers (walk [563, 607, 1531, 1951, 2251, 5503, 8191, 16381]) := check empty (by decide +kernel)
  have b38 : Covers (walk [563, 607, 1531, 1951, 2251, 5503, 8191, 15607, 48991]) := check empty (by decide +kernel)
  have b39 : Covers (walk [563, 607, 1531, 1951, 2251, 5503, 8191, 19423, 48991]) := check empty (by decide +kernel)
  have b40 : Covers (walk [563, 607, 1531, 1951, 2251]) := check (add b36 (add b37 (add b38 (add b39 empty)))) (by decide +kernel)
  have b41 : Covers (walk [563, 607, 1531, 2251, 3061, 5503, 6121, 8191, 12241, 24481]) := check empty (by decide +kernel)
  have b42 : Covers (walk [563, 607, 1531, 2251, 3061, 5503, 6121, 8191, 12241, 55843]) := check empty (by decide +kernel)
  have b43 : Covers (walk [563, 607, 1531, 2251, 3061, 5503, 6121, 8191, 12241, 31231]) := check empty (by decide +kernel)
  have b44 : Covers (walk [563, 607, 1531, 2251, 3061, 5503, 6121, 8191, 12241, 72031, 94207, 131071]) := check empty (by decide +kernel)
  have b45 : Covers (walk [563, 607, 1531, 2251, 3061, 5503, 6121, 8191, 12241]) := check (add b41 (add b42 (add b43 (add b44 empty)))) (by decide +kernel)
  have b46 : Covers (walk [563, 607, 1531, 2251, 3061, 5503, 6121, 8191, 16381, 19423, 131071]) := check empty (by decide +kernel)
  have b47 : Covers (walk [563, 607, 1531, 2251, 3061, 5503, 6121, 8191, 16381]) := check (add b46 empty) (by decide +kernel)
  have b48 : Covers (walk [563, 607, 1531, 2251, 3061, 5503]) := check (add b45 (add b47 empty)) (by decide +kernel)
  have b49 : Covers (walk [563, 607, 1531, 2251, 3061, 6121, 8191, 12241, 16381]) := check empty (by decide +kernel)
  have b50 : Covers (walk [563, 607, 1531, 2251]) := check (add b48 (add b49 empty)) (by decide +kernel)
  have b51 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 12241, 16381, 19423, 24481, 131071, 524287, 3995647]) := check empty (by decide +kernel)
  have b52 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 12241, 16381, 19423, 24481, 131071, 524287, 2991103]) := check empty (by decide +kernel)
  have b53 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 12241, 16381, 19423, 24481, 131071, 524287, 4194271, 7147663]) := check empty (by decide +kernel)
  have b54 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 12241, 16381, 19423, 24481, 131071, 524287, 4194271]) := check (add b53 empty) (by decide +kernel)
  have b55 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 12241, 16381, 19423, 24481, 131071]) := check (add b51 (add b52 (add b54 empty))) (by decide +kernel)
  have b56 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 12241]) := check (add b55 empty) (by decide +kernel)
  have b57 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 9007]) := check empty (by decide +kernel)
  have b58 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 15607]) := check empty (by decide +kernel)
  have b59 : Covers (walk [563, 607, 1531, 1951, 3061, 8191]) := check empty (by decide +kernel)
  have b60 : Covers (walk [563, 607, 1531, 3061]) := check empty (by decide +kernel)
  have b61 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 12241]) := check empty (by decide +kernel)
  have b62 : Covers (walk [563, 607, 1531, 1951, 3061, 6121, 8191, 15823]) := check empty (by decide +kernel)
  exact check (add b21 (add b35 (add b40 (add b50 (add b56 (add b57 (add b58 (add b59 (add b60 (add b61 (add b62 empty))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : Covers (walk [563, 607, 1213]) := by
  have b64 : Covers (walk [563, 607, 1213, 1531, 3061]) := check empty (by decide +kernel)
  have b65 : Covers (walk [563, 607, 1213, 1531, 5503, 8191, 9007, 18013]) := check empty (by decide +kernel)
  have b66 : Covers (walk [563, 607, 1213, 1531, 5503]) := check (add b65 empty) (by decide +kernel)
  have b67 : Covers (walk [563, 607, 1213, 1531]) := check (add b64 (add b66 empty)) (by decide +kernel)
  have b68 : Covers (walk [563, 607, 1213, 1471, 5503, 8191, 9007, 16381]) := check empty (by decide +kernel)
  have b69 : Covers (walk [563, 607, 1213, 1471, 5503]) := check (add b68 empty) (by decide +kernel)
  exact check (add b67 (add b69 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : Covers (walk [487, 1031]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : Covers (walk [487, 607, 2161]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b73 : Covers (walk [563, 1531]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : Covers (walk [1471]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (walk [487, 607, 2063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : Covers (walk [487, 607, 2207]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b77 : Covers (walk [487, 607, 2297]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b63 (add b70 (add b71 (add b72 (add b73 (add b74 (add b75 (add b76 (add b77 empty)))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383BH3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := Window383BH3.solved
