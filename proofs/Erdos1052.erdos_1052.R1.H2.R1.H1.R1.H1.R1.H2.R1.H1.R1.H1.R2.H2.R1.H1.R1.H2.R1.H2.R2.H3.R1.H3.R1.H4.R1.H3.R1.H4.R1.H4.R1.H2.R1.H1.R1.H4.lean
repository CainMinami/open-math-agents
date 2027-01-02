import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! H4 under the exact window through 383, with 3 initial states.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383DH4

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
private theorem b8 : Covers (walk [607, 1031]) := by
  have b0 : Covers (walk [607, 1031, 1213, 1531, 1951, 3061, 6121, 8191, 12241, 15607, 24481]) := check empty (by decide +kernel)
  have b1 : Covers (walk [607, 1031, 1213, 1531, 1951, 3061, 6121, 8191, 8647, 12241, 65983, 131071, 391711]) := check empty (by decide +kernel)
  have b2 : Covers (walk [607, 1031, 1213, 1531, 1951, 3061, 6121, 8191, 8647, 12241, 65983, 131071]) := check (add b1 empty) (by decide +kernel)
  have b3 : Covers (walk [607, 1031, 1213, 1531]) := check (add b0 (add b2 empty)) (by decide +kernel)
  have b4 : Covers (walk [607, 1031, 1213, 1471, 1531, 1951, 8191, 65983]) := check empty (by decide +kernel)
  have b5 : Covers (walk [607, 1031, 1213, 1471, 1531, 1951, 8191, 48991, 131071, 249727]) := check empty (by decide +kernel)
  have b6 : Covers (walk [607, 1031, 1213, 1471, 1531, 1951]) := check (add b4 (add b5 empty)) (by decide +kernel)
  have b7 : Covers (walk [607, 1031, 1213, 1471, 1531, 3061, 6121, 8191, 31231, 65983, 131071]) := check empty (by decide +kernel)
  exact check (add b3 (add b6 (add b7 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : Covers (walk [607, 751, 1471, 1531, 2927]) := by
  have b9 : Covers (walk [607, 751, 1471, 1531, 2927, 3061, 6121, 8191, 12241, 19423, 46831, 97927]) := check empty (by decide +kernel)
  have b10 : Covers (walk [607, 751, 1471, 1531, 2927, 3061, 6121, 8191, 12241, 19423]) := check (add b9 empty) (by decide +kernel)
  have b11 : Covers (walk [607, 751, 1471, 1531, 2927, 3061, 6007, 6121, 8191]) := check empty (by decide +kernel)
  exact check (add b10 (add b11 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : Covers (walk [487, 607, 761]) := by
  have b13 : Covers (walk [487, 607, 761, 8191]) := check empty (by decide +kernel)
  have b14 : Covers (walk [487, 607, 761, 5503, 8191, 15583, 19423, 131071]) := check empty (by decide +kernel)
  have b15 : Covers (walk [487, 607, 761, 5503, 8191, 15583]) := check (add b14 empty) (by decide +kernel)
  exact check (add b13 (add b15 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b8 (add b12 (add b16 empty)))
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383DH4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := Window383DH4.solved
