import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/- H4 under the exact window through 383, with 4 initial states.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383BH4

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
private theorem b18 : Covers (walk [607, 751, 1523, 1531, 3061, 5503]) := by
  have b0 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 16381, 22447]) := check empty (by decide +kernel)
  have b1 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 16381, 24481, 131071, 194911, 524287, 1048573, 7995391]) := check empty (by decide +kernel)
  have b2 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 16381, 24481, 131071, 194911, 524287, 1048573, 12534271]) := check empty (by decide +kernel)
  have b3 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 16381, 24481, 131071, 194911, 524287, 1048573, 6152191, 196870111]) := check empty (by decide +kernel)
  have b4 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 16381, 24481, 131071, 194911, 524287, 1048573]) := check (add b1 (add b2 (add b3 empty))) (by decide +kernel)
  have b5 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 16381, 24481, 131071, 194911, 524287]) := check (add b4 empty) (by decide +kernel)
  have b6 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 16381]) := check (add b0 (add b5 empty)) (by decide +kernel)
  have b7 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 19423, 31231]) := check empty (by decide +kernel)
  have b8 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 19423, 24481, 94207, 131071, 262111]) := check empty (by decide +kernel)
  have b9 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 19423, 24481, 94207]) := check (add b8 empty) (by decide +kernel)
  have b10 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 19423, 24481, 131071, 155383, 194911, 262111, 524221]) := check empty (by decide +kernel)
  have b11 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 19423, 24481, 131071, 155383, 194911, 262111, 524287, 6152191]) := check empty (by decide +kernel)
  have b12 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 19423, 24481, 131071, 155383, 194911, 262111]) := check (add b10 (add b11 empty)) (by decide +kernel)
  have b13 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091, 6121, 8191, 12241, 19423, 24481]) := check (add b9 (add b12 empty)) (by decide +kernel)
  have b14 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6091]) := check (add b6 (add b7 (add b13 empty))) (by decide +kernel)
  have b15 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6007, 6121, 8191, 12241, 19423]) := check empty (by decide +kernel)
  have b16 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6007, 6121]) := check (add b15 empty) (by decide +kernel)
  have b17 : Covers (walk [607, 751, 1523, 1531, 3061, 5503, 6007, 6091, 6121, 12241]) := check empty (by decide +kernel)
  exact check (add b14 (add b16 (add b17 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : Covers (walk [607, 751, 1523, 1531]) := by
  have b19 : Covers (walk [607, 751, 1523, 1531, 3061, 6091]) := check empty (by decide +kernel)
  have b20 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 15823, 19423, 131071]) := check empty (by decide +kernel)
  have b21 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 15823, 19423, 126583]) := check empty (by decide +kernel)
  have b22 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 15823]) := check (add b20 (add b21 empty)) (by decide +kernel)
  have b23 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 24481]) := check empty (by decide +kernel)
  have b24 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 20983]) := check empty (by decide +kernel)
  have b25 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 19423, 97927]) := check empty (by decide +kernel)
  have b26 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 19423, 131071, 155383, 391711]) := check empty (by decide +kernel)
  have b27 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 19423, 131071]) := check (add b26 empty) (by decide +kernel)
  have b28 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381, 19423, 94207, 131071]) := check empty (by decide +kernel)
  have b29 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 16381]) := check (add b23 (add b24 (add b25 (add b27 (add b28 empty))))) (by decide +kernel)
  have b30 : Covers (walk [607, 751, 1523, 1531, 3061, 6007, 6091, 6121, 8191, 12241, 19423, 20983]) := check empty (by decide +kernel)
  have b31 : Covers (walk [607, 751, 1523, 1531, 3061, 6007]) := check (add b22 (add b29 (add b30 empty))) (by decide +kernel)
  have b32 : Covers (walk [607, 751, 1523, 1531, 1951, 3061, 6121, 12241]) := check empty (by decide +kernel)
  have b33 : Covers (walk [607, 751, 1523, 1531, 1951, 3061, 6121, 8191, 52201, 131071, 262111]) := check empty (by decide +kernel)
  have b34 : Covers (walk [607, 751, 1523, 1531, 1951, 3061, 6121, 8191, 52201]) := check (add b33 empty) (by decide +kernel)
  have b35 : Covers (walk [607, 751, 1523, 1531, 1951, 3061, 6121]) := check (add b32 (add b34 empty)) (by decide +kernel)
  have b36 : Covers (walk [607, 751, 1523, 1531, 1951, 3061, 6091, 8191, 52201]) := check empty (by decide +kernel)
  have b37 : Covers (walk [607, 751, 1523, 1531, 1951, 3061, 6091]) := check (add b36 empty) (by decide +kernel)
  have b38 : Covers (walk [607, 751, 1523, 1531, 1951, 3061, 6007]) := check empty (by decide +kernel)
  have b39 : Covers (walk [607, 751, 1523, 1531, 1951, 3061]) := check (add b35 (add b37 (add b38 empty))) (by decide +kernel)
  have b40 : Covers (walk [607, 751, 1523, 1531, 1951, 6007]) := check empty (by decide +kernel)
  have b41 : Covers (walk [607, 751, 1523, 1531, 1951]) := check (add b39 (add b40 empty)) (by decide +kernel)
  exact check (add b18 (add b19 (add b31 (add b41 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk [487, 911]) := by
  have b43 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 12241]) := check empty (by decide +kernel)
  have b44 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 8191, 16381]) := check empty (by decide +kernel)
  have b45 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 8191, 15583, 131071, 466303]) := check empty (by decide +kernel)
  have b46 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 8191, 15583, 131071, 524287, 783487]) := check empty (by decide +kernel)
  have b47 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 8191, 15583, 131071, 524287, 770047, 1994623]) := check empty (by decide +kernel)
  have b48 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 8191, 15583, 131071, 524287, 770047]) := check (add b47 empty) (by decide +kernel)
  have b49 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 8191, 15583, 131071, 524287, 1048447, 1994623]) := check empty (by decide +kernel)
  have b50 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 8191, 15583, 131071, 524287, 1048447, 1048573]) := check empty (by decide +kernel)
  have b51 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 8191, 15583, 131071, 524287]) := check (add b46 (add b48 (add b49 (add b50 empty)))) (by decide +kernel)
  have b52 : Covers (walk [487, 911, 1471, 1531, 3061, 3643, 6121, 8191, 15583, 131071]) := check (add b45 (add b51 empty)) (by decide +kernel)
  have b53 : Covers (walk [487, 911, 1471, 1531, 3061, 5503, 6121, 8191, 12241, 15583, 97927, 131071, 524287]) := check empty (by decide +kernel)
  have b54 : Covers (walk [487, 911, 1471]) := check (add b43 (add b44 (add b52 (add b53 empty)))) (by decide +kernel)
  have b55 : Covers (walk [487, 911, 1531, 2161, 3061, 3643, 5503, 6121, 8191, 12241, 69151, 131071, 466303]) := check empty (by decide +kernel)
  exact check (add b54 (add b55 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (walk [607, 751, 1103]) := by
  have b57 : Covers (walk [607, 751, 1103, 1531, 3061, 6007, 6121, 8191, 12241]) := check empty (by decide +kernel)
  have b58 : Covers (walk [607, 751, 1103, 1531, 3061, 6007, 6121, 8191, 16381, 19423, 131071, 155383, 524287, 4194271, 7995391]) := check empty (by decide +kernel)
  have b59 : Covers (walk [607, 751, 1103, 1531, 3061, 6007]) := check (add b57 (add b58 empty)) (by decide +kernel)
  have b60 : Covers (walk [607, 751, 1103, 1531, 1951, 5503, 8191, 16381, 48991, 131071, 524287, 4194271]) := check empty (by decide +kernel)
  have b61 : Covers (walk [607, 751, 1103, 1531, 1951, 5503, 8191, 16381, 48991, 131071, 524287, 6152191, 16777183, 25083391]) := check empty (by decide +kernel)
  have b62 : Covers (walk [607, 751, 1103, 1531, 1951, 5503, 8191, 16381]) := check (add b60 (add b61 empty)) (by decide +kernel)
  have b63 : Covers (walk [607, 751, 1103, 1531, 1951, 5503]) := check (add b62 empty) (by decide +kernel)
  exact check (add b59 (add b63 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : Covers (walk [487, 1471]) := by
  have b65 : Covers (walk [487, 1471, 1523, 1531, 3061, 3571, 5503, 6091, 6121, 8191, 12241, 15583, 131071]) := check empty (by decide +kernel)
  exact check (add b65 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b42 (add b56 (add b64 (add b66 empty))))
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383BH4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := Window383BH4.solved
