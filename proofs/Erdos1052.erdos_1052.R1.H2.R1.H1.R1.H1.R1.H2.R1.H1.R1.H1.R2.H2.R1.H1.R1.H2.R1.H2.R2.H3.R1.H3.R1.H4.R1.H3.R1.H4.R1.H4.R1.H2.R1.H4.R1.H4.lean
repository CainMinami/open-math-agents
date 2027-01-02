import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/- H4 under the exact window through 383, with 13 initial states.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383AH4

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
private theorem b29 : Covers (walk [607, 751, 1031]) := by
  have b0 : Covers (walk [607, 751, 1031, 1531, 3061, 6121, 8191, 12241, 15493]) := check empty (by decide +kernel)
  have b1 : Covers (walk [607, 751, 1031, 1531, 3061, 6121, 8191, 12241, 19423, 22447]) := check empty (by decide +kernel)
  have b2 : Covers (walk [607, 751, 1031, 1531, 3061, 6121, 8191, 12241, 19423, 24481, 31231, 65983]) := check empty (by decide +kernel)
  have b3 : Covers (walk [607, 751, 1031, 1531, 3061, 6121, 8191, 12241, 16381, 19423, 65983, 97927]) := check empty (by decide +kernel)
  have b4 : Covers (walk [607, 751, 1031, 1531, 3061, 6121, 8191, 12241, 16381, 19423, 65983, 131071]) := check empty (by decide +kernel)
  have b5 : Covers (walk [607, 751, 1031, 1531, 3061, 6121, 8191, 12241, 16381, 19423, 65983, 94207, 131071, 391711]) := check empty (by decide +kernel)
  have b6 : Covers (walk [607, 751, 1031, 1531, 3061, 6121, 8191, 12241, 16381, 19423, 65983]) := check (add b3 (add b4 (add b5 empty))) (by decide +kernel)
  have b7 : Covers (walk [607, 751, 1031, 1531, 3061, 6121, 8191, 12241, 16381, 19423]) := check (add b6 empty) (by decide +kernel)
  have b8 : Covers (walk [607, 751, 1031, 1531, 3061, 6121]) := check (add b0 (add b1 (add b2 (add b7 empty)))) (by decide +kernel)
  have b9 : Covers (walk [607, 751, 1031, 1531, 3061, 6007, 6121, 8191, 19423, 131071, 499711]) := check empty (by decide +kernel)
  have b10 : Covers (walk [607, 751, 1031, 1531, 3061, 6007, 6121, 8191, 19423, 131071, 262111]) := check empty (by decide +kernel)
  have b11 : Covers (walk [607, 751, 1031, 1531, 3061, 6007, 6121, 8191, 19423]) := check (add b9 (add b10 empty)) (by decide +kernel)
  have b12 : Covers (walk [607, 751, 1031, 1531, 3061]) := check (add b8 (add b11 empty)) (by decide +kernel)
  have b13 : Covers (walk [607, 751, 1031, 1531, 1951, 6007, 8191, 48991, 94207]) := check empty (by decide +kernel)
  have b14 : Covers (walk [607, 751, 1031, 1531, 1951, 6007]) := check (add b13 empty) (by decide +kernel)
  have b15 : Covers (walk [607, 751, 1031, 1531, 1951, 8191, 15607, 16381, 19423, 48991, 131071]) := check empty (by decide +kernel)
  have b16 : Covers (walk [607, 751, 1031, 1531]) := check (add b12 (add b14 (add b15 empty))) (by decide +kernel)
  have b17 : Covers (walk [607, 751, 1031, 1471, 1531, 8191, 31231, 131071, 524287, 2094991]) := check empty (by decide +kernel)
  have b18 : Covers (walk [607, 751, 1031, 1471, 1531, 8191, 31231]) := check (add b17 empty) (by decide +kernel)
  have b19 : Covers (walk [607, 751, 1031, 1471, 1531, 8191, 48991, 65983]) := check empty (by decide +kernel)
  have b20 : Covers (walk [607, 751, 1031, 1471, 1951, 6007, 8191, 131071, 262111, 524221, 524287, 1048573]) := check empty (by decide +kernel)
  have b21 : Covers (walk [607, 751, 1031, 1471, 1951, 6007, 8191, 131071]) := check (add b20 empty) (by decide +kernel)
  have b22 : Covers (walk [607, 751, 1031, 1471]) := check (add b18 (add b19 (add b21 empty))) (by decide +kernel)
  have b23 : Covers (walk [607, 751, 1031, 1213, 1531]) := check empty (by decide +kernel)
  have b24 : Covers (walk [607, 751, 1031, 1213, 1951, 8191, 65983, 94207, 131071, 524287, 1048447, 1048573, 1568767]) := check empty (by decide +kernel)
  have b25 : Covers (walk [607, 751, 1031, 1213, 1951, 8191, 65983, 94207, 131071, 524287]) := check (add b24 empty) (by decide +kernel)
  have b26 : Covers (walk [607, 751, 1031, 1213, 1951, 8191, 65983, 94207]) := check (add b25 empty) (by decide +kernel)
  have b27 : Covers (walk [607, 751, 1031, 1213, 1951, 8191, 65983]) := check (add b26 empty) (by decide +kernel)
  have b28 : Covers (walk [607, 751, 1031, 1213]) := check (add b23 (add b27 empty)) (by decide +kernel)
  exact check (add b16 (add b22 (add b28 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : Covers (walk [487, 563]) := by
  have b30 : Covers (walk [487, 563, 1531, 2251, 3061, 8191]) := check empty (by decide +kernel)
  have b31 : Covers (walk [487, 563, 1531, 2251]) := check (add b30 empty) (by decide +kernel)
  have b32 : Covers (walk [487, 563, 1531, 1747]) := check empty (by decide +kernel)
  have b33 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 9007]) := check empty (by decide +kernel)
  have b34 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 103591]) := check empty (by decide +kernel)
  have b35 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 111871, 131071, 391711]) := check empty (by decide +kernel)
  have b36 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 111871]) := check (add b35 empty) (by decide +kernel)
  have b37 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 94207, 131071, 262111]) := check empty (by decide +kernel)
  have b38 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 94207, 131071, 391711, 524287, 1048447, 1994623]) := check empty (by decide +kernel)
  have b39 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 94207, 131071, 391711, 524287, 1048447]) := check (add b38 empty) (by decide +kernel)
  have b40 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 94207, 131071, 391711, 524287]) := check (add b39 empty) (by decide +kernel)
  have b41 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 97927, 131071, 262111, 524287, 1397761]) := check empty (by decide +kernel)
  have b42 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 97927, 131071, 262111]) := check (add b41 empty) (by decide +kernel)
  have b43 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191, 12241, 15583]) := check (add b34 (add b36 (add b37 (add b40 (add b42 empty))))) (by decide +kernel)
  have b44 : Covers (walk [487, 563, 1531, 3061, 5503, 6121, 8191]) := check (add b33 (add b43 empty)) (by decide +kernel)
  have b45 : Covers (walk [487, 563, 1531, 3061, 5503]) := check (add b44 empty) (by decide +kernel)
  have b46 : Covers (walk [487, 563, 1531, 3061, 6121, 8191, 9007, 12241, 15583, 18013]) := check empty (by decide +kernel)
  have b47 : Covers (walk [487, 563, 1531, 3061, 6121, 8191]) := check (add b46 empty) (by decide +kernel)
  have b48 : Covers (walk [487, 563, 1531, 3061, 6121, 6991, 8191, 9007]) := check empty (by decide +kernel)
  exact check (add b31 (add b32 (add b45 (add b47 (add b48 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (walk [487, 607, 1523]) := by
  have b50 : Covers (walk [487, 607, 1523, 1531, 6091, 8191, 15823]) := check empty (by decide +kernel)
  have b51 : Covers (walk [487, 607, 1523, 1531, 6091, 8191, 15583, 19423, 94207]) := check empty (by decide +kernel)
  have b52 : Covers (walk [487, 607, 1523, 1531, 6091, 8191, 15583, 19423, 48991, 131071, 262111]) := check empty (by decide +kernel)
  have b53 : Covers (walk [487, 607, 1523, 1531, 6091, 8191, 15583, 19423]) := check (add b51 (add b52 empty)) (by decide +kernel)
  have b54 : Covers (walk [487, 607, 1523, 1531, 6091, 8191, 15583, 15823]) := check empty (by decide +kernel)
  have b55 : Covers (walk [487, 607, 1523, 1531, 6091, 8191, 15583]) := check (add b53 (add b54 empty)) (by decide +kernel)
  have b56 : Covers (walk [487, 607, 1523, 1531, 6091]) := check (add b50 (add b55 empty)) (by decide +kernel)
  have b57 : Covers (walk [487, 607, 1523, 1531, 5503, 8191, 15583, 19423, 131071, 155383]) := check empty (by decide +kernel)
  have b58 : Covers (walk [487, 607, 1523, 1531, 5503, 8191, 15583, 19423]) := check (add b57 empty) (by decide +kernel)
  have b59 : Covers (walk [487, 607, 1523, 1531, 5503, 8191]) := check (add b58 empty) (by decide +kernel)
  exact check (add b56 (add b59 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (walk [607, 761]) := by
  have b61 : Covers (walk [607, 761, 1471, 1531, 1951, 3061, 6121, 12241, 19423, 131071]) := check empty (by decide +kernel)
  have b62 : Covers (walk [607, 761, 1471]) := check (add b61 empty) (by decide +kernel)
  have b63 : Covers (walk [607, 761, 1213, 1531, 1951]) := check empty (by decide +kernel)
  have b64 : Covers (walk [607, 761, 1213, 1531]) := check (add b63 empty) (by decide +kernel)
  have b65 : Covers (walk [607, 761, 1213]) := check (add b64 empty) (by decide +kernel)
  have b66 : Covers (walk [607, 761, 1531, 1951, 2161, 3061, 5503]) := check empty (by decide +kernel)
  exact check (add b62 (add b65 (add b66 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (walk [607, 751, 1471, 1531, 2063]) := by
  have b68 : Covers (walk [607, 751, 1471, 1531, 2063, 3061, 6121, 12241, 19423]) := check empty (by decide +kernel)
  exact check (add b68 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : Covers (walk [487, 607, 1103]) := by
  have b70 : Covers (walk [487, 607, 1103, 1531]) := check empty (by decide +kernel)
  exact check (add b70 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : Covers (walk [607, 751, 2063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b73 : Covers (walk [607, 751, 2207]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : Covers (walk [761]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (walk [911]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : Covers (walk [1031]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b77 : Covers (walk [1103]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (walk [1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b29 (add b49 (add b60 (add b67 (add b69 (add b71 (add b72 (add b73 (add b74 (add b75 (add b76 (add b77 (add b78 empty)))))))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383AH4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H4 := Window383AH4.solved
