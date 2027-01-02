import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! The states in H3 of the exact window through 367.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Window367TH3

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- The saved paths never have 9 ∣ r+1. Each generated state is checked independently.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (2256429788430336, 1413695141861999, [563, 367, 127, 61, 43, 19], 563, 5)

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
private theorem b11 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103, 155383]) := by
  have b6 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103, 155383, 499711]) := check empty (by decide +kernel)
  have b7 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103, 155383, 524287, 1048447]) := check empty (by decide +kernel)
  have b8 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103, 155383, 524287, 1397761]) := check empty (by decide +kernel)
  have b9 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103, 155383, 524287, 1048573, 7995391]) := check empty (by decide +kernel)
  have b10 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103, 155383, 524287]) := check (add b7 (add b8 (add b9 empty))) (by decide +kernel)
  exact check (add b6 (add b10 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 155383, 262111]) := by
  have b13 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 155383, 262111, 499711, 524221]) := check empty (by decide +kernel)
  have b14 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 155383, 262111, 499711]) := check (add b13 empty) (by decide +kernel)
  have b15 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 155383, 262111, 524221, 524287, 1048573]) := check empty (by decide +kernel)
  exact check (add b14 (add b15 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : Covers (walk [607, 733, 5503, 8191, 9007, 18013]) := by
  have b1 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 116537, 131071, 262111]) := check empty (by decide +kernel)
  have b2 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 116537]) := check (add b1 empty) (by decide +kernel)
  have b3 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103, 262111, 499711]) := check empty (by decide +kernel)
  have b4 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103, 262111, 524221, 524287]) := check empty (by decide +kernel)
  have b5 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103, 262111]) := check (add b3 (add b4 empty)) (by decide +kernel)
  have b12 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071, 144103]) := check (add b5 (add b11 empty)) (by decide +kernel)
  have b17 : Covers (walk [607, 733, 5503, 8191, 9007, 18013, 19423, 131071]) := check (add b12 (add b16 empty)) (by decide +kernel)
  exact check (add b2 (add b17 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk [607, 733, 5503, 8191, 9007, 16381, 18013, 131071]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : Covers (walk [607, 733, 5503]) := by
  have b0 : Covers (walk [607, 733, 5503, 8191, 9007, 15493]) := check empty (by decide +kernel)
  have b19 : Covers (walk [607, 733, 5503, 8191, 9007, 16381, 19423, 116537, 131071, 524287]) := check empty (by decide +kernel)
  have b20 : Covers (walk [607, 733, 5503, 8191, 9007, 16381, 19423, 131071, 155383, 524287, 786431]) := check empty (by decide +kernel)
  have b21 : Covers (walk [607, 733, 5503, 8191, 9007, 16381, 19423, 131071, 155383, 524287, 1048573]) := check empty (by decide +kernel)
  have b22 : Covers (walk [607, 733, 5503, 8191, 9007, 16381, 19423, 131071, 155383, 524287]) := check (add b20 (add b21 empty)) (by decide +kernel)
  have b23 : Covers (walk [607, 733, 5503, 8191, 9007, 16381, 19423, 131071, 155383]) := check (add b22 empty) (by decide +kernel)
  have b24 : Covers (walk [607, 733, 5503, 8191, 9007, 16381, 19423]) := check (add b19 (add b23 empty)) (by decide +kernel)
  exact check (add b0 (add b18 (add b24 (add b25 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk [607, 733, 4127]) := by
  have b34 : Covers (walk [607, 733, 4127, 8191, 9007, 18013]) := check empty (by decide +kernel)
  exact check (add b34 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : Covers (walk [607, 733, 2251]) := by
  have b36 : Covers (walk [607, 733, 2251, 19423]) := check empty (by decide +kernel)
  exact check (add b36 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : Covers (walk [607, 733, 2927]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : Covers (walk [607, 733, 2063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : Covers (walk [607, 733, 1951]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : Covers (walk [607, 733, 7283]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : Covers (walk [607, 733, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : Covers (walk [607, 733]) := by
  have b27 : Covers (walk [607, 733, 4397, 5503]) := check empty (by decide +kernel)
  have b28 : Covers (walk [607, 733, 4397, 8191, 9007, 18013]) := check empty (by decide +kernel)
  have b29 : Covers (walk [607, 733, 4397, 8191, 9007, 16381, 70351, 131071, 524287]) := check empty (by decide +kernel)
  have b30 : Covers (walk [607, 733, 4397]) := check (add b27 (add b28 (add b29 empty))) (by decide +kernel)
  have b31 : Covers (walk [607, 733, 6143, 8191, 9007, 18013, 19423]) := check empty (by decide +kernel)
  have b32 : Covers (walk [607, 733, 6143, 8191, 9007, 18013]) := check (add b31 empty) (by decide +kernel)
  have b33 : Covers (walk [607, 733, 6143]) := check (add b32 empty) (by decide +kernel)
  exact check (add b26 (add b30 (add b33 (add b35 (add b37 (add b38 (add b39 (add b40 (add b41 (add b42 empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743, 16381]) := by
  have b55 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743, 16381, 131071, 249727, 33548287]) := check empty (by decide +kernel)
  have b56 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743, 16381, 131071, 249727]) := check (add b55 empty) (by decide +kernel)
  have b57 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743, 16381, 131071, 524287, 1048573]) := check empty (by decide +kernel)
  exact check (add b56 (add b57 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (walk [607, 1213, 1951, 5503, 8191]) := by
  have b49 : Covers (walk [607, 1213, 1951, 5503, 8191, 8807]) := check empty (by decide +kernel)
  have b50 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743, 18013, 131071, 249727]) := check empty (by decide +kernel)
  have b51 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743, 18013, 131071, 144103, 524287]) := check empty (by decide +kernel)
  have b52 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743, 18013, 131071, 144103]) := check (add b51 empty) (by decide +kernel)
  have b53 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743, 18013, 131071]) := check (add b50 (add b52 empty)) (by decide +kernel)
  have b54 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743, 18013]) := check (add b53 empty) (by decide +kernel)
  have b59 : Covers (walk [607, 1213, 1951, 5503, 8191, 9007, 11743]) := check (add b54 (add b58 empty)) (by decide +kernel)
  exact check (add b49 (add b59 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : Covers (walk [607, 1213, 1951, 2251]) := by
  have b63 : Covers (walk [607, 1213, 1951, 2251, 8191, 262111]) := check empty (by decide +kernel)
  have b64 : Covers (walk [607, 1213, 1951, 2251, 8191]) := check (add b63 empty) (by decide +kernel)
  exact check (add b64 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : Covers (walk [607, 1213, 2063, 2251, 8191, 72031]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (walk [607, 1213]) := by
  have b44 : Covers (walk [607, 1213, 1523]) := check empty (by decide +kernel)
  have b45 : Covers (walk [607, 1213, 2251]) := check empty (by decide +kernel)
  have b46 : Covers (walk [607, 1213, 1951, 6143, 8191, 9007, 15607, 18013]) := check empty (by decide +kernel)
  have b47 : Covers (walk [607, 1213, 1951, 6143, 8191, 9007, 16381, 18013, 24571, 131071, 144103]) := check empty (by decide +kernel)
  have b48 : Covers (walk [607, 1213, 1951, 6143]) := check (add b46 (add b47 empty)) (by decide +kernel)
  have b61 : Covers (walk [607, 1213, 1951, 5503, 6143, 8191]) := check empty (by decide +kernel)
  have b62 : Covers (walk [607, 1213, 1951, 5503]) := check (add b60 (add b61 empty)) (by decide +kernel)
  exact check (add b44 (add b45 (add b48 (add b62 (add b65 (add b66 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : Covers (walk [607]) := by
  have b68 : Covers (walk [607, 1523, 1951, 5503]) := check empty (by decide +kernel)
  have b69 : Covers (walk [607, 1523]) := check (add b68 empty) (by decide +kernel)
  have b70 : Covers (walk [607, 761]) := check empty (by decide +kernel)
  have b71 : Covers (walk [607, 1031]) := check empty (by decide +kernel)
  have b72 : Covers (walk [607, 1951]) := check empty (by decide +kernel)
  have b73 : Covers (walk [607, 2251]) := check empty (by decide +kernel)
  have b74 : Covers (walk [607, 2063]) := check empty (by decide +kernel)
  exact check (add b43 (add b67 (add b69 (add b70 (add b71 (add b72 (add b73 (add b74 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b83 : Covers (walk [1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b84 : Covers (walk [911]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b85 : Covers (walk [761]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b86 : Covers (walk []) := by
  have b76 : Covers (walk [733, 911, 1951, 3643, 8191, 9007, 16381]) := check empty (by decide +kernel)
  have b77 : Covers (walk [733, 911, 1951, 3643, 8191, 9007, 18013, 131071]) := check empty (by decide +kernel)
  have b78 : Covers (walk [733, 911, 1951, 3643]) := check (add b76 (add b77 empty)) (by decide +kernel)
  have b79 : Covers (walk [733, 911]) := check (add b78 empty) (by decide +kernel)
  have b80 : Covers (walk [733, 761, 1951, 8191, 9007, 15607, 18013, 131071]) := check empty (by decide +kernel)
  have b81 : Covers (walk [733]) := check (add b79 (add b80 empty)) (by decide +kernel)
  have b82 : Covers (walk [1031]) := check empty (by decide +kernel)
  exact check (add b75 (add b81 (add b82 (add b83 (add b84 (add b85 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b86 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window367TH3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := Window367TH3.solved
