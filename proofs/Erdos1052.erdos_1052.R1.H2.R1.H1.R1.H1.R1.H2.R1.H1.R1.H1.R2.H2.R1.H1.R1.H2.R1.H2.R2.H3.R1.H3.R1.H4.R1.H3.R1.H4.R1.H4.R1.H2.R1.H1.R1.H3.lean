import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! H3 under the exact window through 383, with 10 initial states.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383DH3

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
private theorem b17 : Covers (walk [607, 1213]) := by
  have b0 : Covers (walk [607, 1213, 1523, 1531, 1951, 2161]) := check empty (by decide +kernel)
  have b1 : Covers (walk [607, 1213, 1523, 1531, 1951, 3061, 5503, 6091, 6121, 8191, 12241, 15607]) := check empty (by decide +kernel)
  have b2 : Covers (walk [607, 1213, 1523, 1531, 1951, 3061, 5503, 6091, 6121, 8191, 12241, 16381, 24481, 131071, 524287, 4194271, 12534271]) := check empty (by decide +kernel)
  have b3 : Covers (walk [607, 1213, 1523, 1531, 1951, 3061, 5503, 6091, 6121, 8191, 12241, 16381, 24481, 131071, 524287]) := check (add b2 empty) (by decide +kernel)
  have b4 : Covers (walk [607, 1213, 1523, 1531, 1951, 3061, 5503]) := check (add b1 (add b3 empty)) (by decide +kernel)
  have b5 : Covers (walk [607, 1213, 1523]) := check (add b0 (add b4 empty)) (by decide +kernel)
  have b6 : Covers (walk [607, 1213, 1471, 1523, 1531, 1951]) := check empty (by decide +kernel)
  have b7 : Covers (walk [607, 1213, 1471, 1523, 1531, 3061, 5503]) := check empty (by decide +kernel)
  have b8 : Covers (walk [607, 1213, 1471, 1523]) := check (add b6 (add b7 empty)) (by decide +kernel)
  have b9 : Covers (walk [607, 1213, 1471, 1531, 1951, 3061, 5503, 6121, 6143, 8191, 12241, 15607, 97927, 131071, 262111, 499423, 524287, 4194271]) := check empty (by decide +kernel)
  have b10 : Covers (walk [607, 1213, 1471, 1531, 1951, 3061, 5503, 6121, 6143, 8191, 12241, 15607, 97927, 131071, 262111, 499423]) := check (add b9 empty) (by decide +kernel)
  have b11 : Covers (walk [607, 1213, 1471, 1531, 1951, 3061, 5503, 6121, 6143, 8191, 12241, 15607, 97927, 131071, 262111]) := check (add b10 empty) (by decide +kernel)
  have b12 : Covers (walk [607, 1213, 1471, 1531, 1951, 3061, 5503, 6121, 6143, 8191, 12241, 15607, 97927, 131071, 308101]) := check empty (by decide +kernel)
  have b13 : Covers (walk [607, 1213, 1471, 1531, 1951, 3061, 5503, 6121, 6143, 8191, 12241, 15607]) := check (add b11 (add b12 empty)) (by decide +kernel)
  have b14 : Covers (walk [607, 1213, 1471, 1531, 1951, 3061, 5503, 6121, 6143, 8191, 12241, 24481, 24571, 262111]) := check empty (by decide +kernel)
  have b15 : Covers (walk [607, 1213, 1471, 1531, 1951, 3061, 5503, 6121, 6143, 8191, 12241, 24481]) := check (add b14 empty) (by decide +kernel)
  have b16 : Covers (walk [607, 1213, 1471, 1531, 1951, 3061]) := check (add b13 (add b15 empty)) (by decide +kernel)
  exact check (add b5 (add b8 (add b16 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : Covers (walk [607, 1471]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk [607, 751, 1471, 1951]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : Covers (walk [487, 1531]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : Covers (walk [607, 1531]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk [487, 1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (walk [607, 1523]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : Covers (walk [563, 1471]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk [607, 751, 1471, 1531, 5503]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : Covers (walk [607, 751, 1951]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b17 (add b18 (add b19 (add b20 (add b21 (add b22 (add b23 (add b24 (add b25 (add b26 empty))))))))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383DH3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := Window383DH3.solved
