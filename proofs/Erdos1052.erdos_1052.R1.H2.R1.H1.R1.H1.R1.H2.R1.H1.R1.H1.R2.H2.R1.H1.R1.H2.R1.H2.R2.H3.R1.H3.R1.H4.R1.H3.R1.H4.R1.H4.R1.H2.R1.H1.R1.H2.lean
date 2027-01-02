import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! H2 under the exact window through 383, with 1 initial state.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383DH2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window383.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (2107252702257629626368, 1317315612710756735647, [1471, 607, 563, 383, 127, 61, 43], 1471, 6)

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
private theorem b22 : Covers (walk []) := by
  have b0 : Covers (walk [1531, 1951, 8191, 19423, 524287]) := check empty (by decide +kernel)
  have b1 : Covers (walk [1531, 1951, 8191]) := check (add b0 empty) (by decide +kernel)
  have b2 : Covers (walk [1531, 1951, 9007, 19423]) := check empty (by decide +kernel)
  have b3 : Covers (walk [1531, 1951]) := check (add b1 (add b2 empty)) (by decide +kernel)
  have b4 : Covers (walk [1531, 2251, 5503]) := check empty (by decide +kernel)
  have b5 : Covers (walk [1531, 2251, 8191, 19423]) := check empty (by decide +kernel)
  have b6 : Covers (walk [1531, 2251, 8191, 16381, 31231]) := check empty (by decide +kernel)
  have b7 : Covers (walk [1531, 2251, 8191, 16381, 19423, 131071, 524287, 774343]) := check empty (by decide +kernel)
  have b8 : Covers (walk [1531, 2251, 8191, 16381, 19423, 131071, 524287]) := check (add b7 empty) (by decide +kernel)
  have b9 : Covers (walk [1531, 3061, 5503]) := check empty (by decide +kernel)
  have b10 : Covers (walk [1531, 3061, 6121, 8191, 16381]) := check empty (by decide +kernel)
  have b11 : Covers (walk [1531, 3061, 6121, 8191]) := check (add b10 empty) (by decide +kernel)
  have b12 : Covers (walk [1531, 3061, 6121]) := check (add b11 empty) (by decide +kernel)
  have b13 : Covers (walk [1531, 3061, 8191, 9007, 18013, 19423, 131071, 144103, 262111]) := check empty (by decide +kernel)
  have b14 : Covers (walk [1531, 3061, 8191, 9007, 18013, 19423, 131071, 144103, 155383, 524287, 4194271]) := check empty (by decide +kernel)
  have b15 : Covers (walk [1531, 3061, 8191, 9007, 18013]) := check (add b13 (add b14 empty)) (by decide +kernel)
  have b16 : Covers (walk [1531, 3061, 8191, 9007, 16381]) := check empty (by decide +kernel)
  have b17 : Covers (walk [1531]) := check (add b3 (add b4 (add b5 (add b6 (add b8 (add b9 (add b12 (add b15 (add b16 empty))))))))) (by decide +kernel)
  have b18 : Covers (walk [1951, 2251, 5503, 8191, 19423, 72031, 131071, 155383]) := check empty (by decide +kernel)
  have b19 : Covers (walk [1951, 2251, 5503, 8191, 19423, 72031, 131071]) := check (add b18 empty) (by decide +kernel)
  have b20 : Covers (walk [1951, 2251, 5503, 8191, 19423]) := check (add b19 empty) (by decide +kernel)
  have b21 : Covers (walk [1951, 2251, 5503, 8191, 15607]) := check empty (by decide +kernel)
  exact check (add b17 (add b20 (add b21 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b22 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383DH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := Window383DH2.solved
