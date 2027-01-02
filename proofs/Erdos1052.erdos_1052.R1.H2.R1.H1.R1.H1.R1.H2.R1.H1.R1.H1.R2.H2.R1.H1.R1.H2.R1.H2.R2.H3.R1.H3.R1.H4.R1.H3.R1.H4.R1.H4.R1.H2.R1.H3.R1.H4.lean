import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/- H4 under the exact window through 383, with 12 initial states.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383CH4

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
private theorem b19 : Covers (walk [751]) := by
  have b0 : Covers (walk [751, 761, 1471, 1531, 1951, 3061, 5503, 6121, 8191, 12241, 15607, 131071, 262111]) := check empty (by decide +kernel)
  have b1 : Covers (walk [751, 761, 1471, 1531, 1951, 3061, 5503, 6121, 8191, 12241, 15607, 131071, 391711, 524287, 783421, 1048447, 2096893]) := check empty (by decide +kernel)
  have b2 : Covers (walk [751, 761, 1471, 1531, 1951, 3061, 5503, 6121, 8191, 12241, 15607, 131071, 391711, 524287, 783421]) := check (add b1 empty) (by decide +kernel)
  have b3 : Covers (walk [751, 761, 1471, 1531, 1951, 3061, 5503, 6121, 8191, 12241, 15607]) := check (add b0 (add b2 empty)) (by decide +kernel)
  have b4 : Covers (walk [751, 761, 1471, 1531, 1951, 3061, 5503, 6121, 8191, 12241, 16381, 131071]) := check empty (by decide +kernel)
  have b5 : Covers (walk [751, 761, 1471, 1531, 1951, 3061, 5503]) := check (add b3 (add b4 empty)) (by decide +kernel)
  have b6 : Covers (walk [751, 761]) := check (add b5 empty) (by decide +kernel)
  have b7 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 262111, 391711, 524221]) := check empty (by decide +kernel)
  have b8 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 262111, 391711, 466303, 524221]) := check empty (by decide +kernel)
  have b9 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 262111, 391711, 466303, 524287, 783421, 1048573]) := check empty (by decide +kernel)
  have b10 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 262111, 391711, 466303, 524287, 783421, 1397761, 2795521]) := check empty (by decide +kernel)
  have b11 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 262111]) := check (add b7 (add b8 (add b9 (add b10 empty)))) (by decide +kernel)
  have b12 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 249727, 262111, 524221]) := check empty (by decide +kernel)
  have b13 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 249727, 262111, 466303, 524287]) := check empty (by decide +kernel)
  have b14 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 249727, 262111]) := check (add b12 (add b13 empty)) (by decide +kernel)
  have b15 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 249727, 391711, 466303, 524287, 783421]) := check empty (by decide +kernel)
  have b16 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071, 249727, 391711, 466303, 524287]) := check (add b15 empty) (by decide +kernel)
  have b17 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 131071]) := check (add b11 (add b14 (add b16 empty))) (by decide +kernel)
  have b18 : Covers (walk [751, 911, 1471, 1531, 1951, 3061, 3643, 5503, 6121, 8191, 12241, 97927, 131071]) := check empty (by decide +kernel)
  exact check (add b6 (add b17 (add b18 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : Covers (walk [607, 751, 1471, 1523]) := by
  have b20 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071, 1048447]) := check empty (by decide +kernel)
  have b21 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071, 524287, 6152191, 24097921]) := check empty (by decide +kernel)
  have b22 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071, 524287, 6152191, 12050431, 196870111, 1470152581]) := check empty (by decide +kernel)
  have b23 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071, 524287, 6152191, 12050431, 196870111, 1078411903]) := check empty (by decide +kernel)
  have b24 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071, 524287, 6152191, 12050431, 196870111]) := check (add b22 (add b23 empty)) (by decide +kernel)
  have b25 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071, 524287, 6152191]) := check (add b21 (add b24 empty)) (by decide +kernel)
  have b26 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071, 524287, 7995391, 12050431]) := check empty (by decide +kernel)
  have b27 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071, 524287, 7995391]) := check (add b26 empty) (by decide +kernel)
  have b28 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071, 524287]) := check (add b25 (add b27 empty)) (by decide +kernel)
  have b29 : Covers (walk [607, 751, 1471, 1523, 1531, 5503, 6091, 8191, 131071]) := check (add b20 (add b28 empty)) (by decide +kernel)
  have b30 : Covers (walk [607, 751, 1471, 1523, 1531, 5503]) := check (add b29 empty) (by decide +kernel)
  have b31 : Covers (walk [607, 751, 1471, 1523, 1531, 3061, 8191, 52201, 131071, 524287, 6152191, 12050431]) := check empty (by decide +kernel)
  have b32 : Covers (walk [607, 751, 1471, 1523, 1531, 3061, 8191, 52201, 131071, 524287, 6152191]) := check (add b31 empty) (by decide +kernel)
  have b33 : Covers (walk [607, 751, 1471, 1523, 1531, 3061, 8191, 52201, 131071, 524287]) := check (add b32 empty) (by decide +kernel)
  have b34 : Covers (walk [607, 751, 1471, 1523, 1531, 6007, 6091, 8191, 131071, 194911, 195967]) := check empty (by decide +kernel)
  have b35 : Covers (walk [607, 751, 1471, 1523, 1531, 6007, 6091]) := check (add b34 empty) (by decide +kernel)
  have b36 : Covers (walk [607, 751, 1471, 1523, 1531]) := check (add b30 (add b33 (add b35 empty))) (by decide +kernel)
  have b37 : Covers (walk [607, 751, 1471, 1523, 1951, 5503, 6091, 8191, 15607, 16381]) := check empty (by decide +kernel)
  exact check (add b36 (add b37 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (walk [607, 751, 761]) := by
  have b39 : Covers (walk [607, 751, 761, 1531, 5503, 6007, 8191, 48991, 131071, 524287, 7995391]) := check empty (by decide +kernel)
  have b40 : Covers (walk [607, 751, 761, 1531, 5503, 6007, 8191, 48991, 131071, 524287, 4194271, 25083391, 33554167, 1073733343]) := check empty (by decide +kernel)
  have b41 : Covers (walk [607, 751, 761, 1531, 5503, 6007, 8191, 48991, 131071, 524287, 4194271, 25083391]) := check (add b40 empty) (by decide +kernel)
  have b42 : Covers (walk [607, 751, 761, 1531, 5503]) := check (add b39 (add b41 empty)) (by decide +kernel)
  have b43 : Covers (walk [607, 751, 761, 1531, 3061, 6121]) := check empty (by decide +kernel)
  have b44 : Covers (walk [607, 751, 761, 1531]) := check (add b42 (add b43 empty)) (by decide +kernel)
  have b45 : Covers (walk [607, 751, 761, 1471, 5503, 6007, 8191, 524287, 1048447]) := check empty (by decide +kernel)
  have b46 : Covers (walk [607, 751, 761, 1213, 5503, 8191, 98047]) := check empty (by decide +kernel)
  have b47 : Covers (walk [607, 751, 761, 1213, 5503]) := check (add b46 empty) (by decide +kernel)
  exact check (add b44 (add b45 (add b47 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (walk [487, 761]) := by
  have b49 : Covers (walk [487, 761, 1531]) := check empty (by decide +kernel)
  have b50 : Covers (walk [487, 761, 1471, 1531, 3061, 6121, 8191, 12241, 24481, 131071, 524287, 1048447]) := check empty (by decide +kernel)
  have b51 : Covers (walk [487, 761, 1471, 1531, 3061, 6121, 8191, 12241]) := check (add b50 empty) (by decide +kernel)
  exact check (add b49 (add b51 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : Covers (walk [607, 1103]) := by
  have b53 : Covers (walk [607, 1103, 1213, 1531, 1951, 3061, 5503, 6121, 8191, 12241, 97927]) := check empty (by decide +kernel)
  have b54 : Covers (walk [607, 1103, 1213, 1531, 1951, 3061, 5503, 6121, 8191, 12241, 103681, 131071, 249727]) := check empty (by decide +kernel)
  exact check (add b53 (add b54 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk [487, 607, 1031]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (walk [487, 1103]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : Covers (walk [487, 1747]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk [487, 1823]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (walk [607, 751, 1471, 1531, 4127]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk [607, 751, 1471, 2063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk [607, 751, 1471, 2297]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b19 (add b38 (add b48 (add b52 (add b55 (add b56 (add b57 (add b58 (add b59 (add b60 (add b61 (add b62 empty))))))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383CH4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := Window383CH4.solved
