import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Part 4 of the continuation through 1951. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace WindowC1951P4

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window383.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (8402217793338880163982606336, 5248725268799222091677990039, [1951, 1531, 1471, 751, 607, 127, 43], 1951, 5)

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
private theorem b24 : Covers (walk [2063]) := by
  have b0 : Covers (walk [2063, 8191, 195967]) := check empty (by decide +kernel)
  have b1 : Covers (walk [2063, 8191, 131071, 262111, 524287, 1048573, 2112511]) := check empty (by decide +kernel)
  have b2 : Covers (walk [2063, 8191, 131071, 262111, 524287, 1048573, 3135487, 4194271, 12050431, 24100861]) := check empty (by decide +kernel)
  have b3 : Covers (walk [2063, 8191, 131071, 262111, 524287, 1048573, 3135487]) := check (add b2 empty) (by decide +kernel)
  have b4 : Covers (walk [2063, 8191, 131071, 262111, 524287, 1048573]) := check (add b1 (add b3 empty)) (by decide +kernel)
  have b5 : Covers (walk [2063, 8191, 131071, 262111]) := check (add b4 empty) (by decide +kernel)
  have b6 : Covers (walk [2063, 8191, 131071, 195967, 524287, 6152191]) := check empty (by decide +kernel)
  have b7 : Covers (walk [2063, 8191, 131071, 195967, 524287, 4194271, 12050431]) := check empty (by decide +kernel)
  have b8 : Covers (walk [2063, 8191, 131071, 195967, 524287, 4194271]) := check (add b7 empty) (by decide +kernel)
  have b9 : Covers (walk [2063, 8191, 131071, 195967, 524287]) := check (add b6 (add b8 empty)) (by decide +kernel)
  have b10 : Covers (walk [2063, 8191, 131071, 195967, 1048447]) := check empty (by decide +kernel)
  have b11 : Covers (walk [2063, 8191, 131071, 195967]) := check (add b9 (add b10 empty)) (by decide +kernel)
  have b12 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048573, 3135487, 6152191, 49217527]) := check empty (by decide +kernel)
  have b13 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048573, 3135487]) := check (add b12 empty) (by decide +kernel)
  have b14 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048573, 4194271, 6152191]) := check empty (by decide +kernel)
  have b15 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048573]) := check (add b13 (add b14 empty)) (by decide +kernel)
  have b16 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048447, 2096893]) := check empty (by decide +kernel)
  have b17 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048447, 3135487, 6152191, 49217527]) := check empty (by decide +kernel)
  have b18 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048447, 3135487, 6152191]) := check (add b17 empty) (by decide +kernel)
  have b19 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048447, 3135487]) := check (add b18 empty) (by decide +kernel)
  have b20 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048447, 4194271, 6152191]) := check empty (by decide +kernel)
  have b21 : Covers (walk [2063, 8191, 131071, 249727, 524287, 1048447]) := check (add b16 (add b19 (add b20 empty))) (by decide +kernel)
  have b22 : Covers (walk [2063, 8191, 131071, 249727, 524287]) := check (add b15 (add b21 empty)) (by decide +kernel)
  have b23 : Covers (walk [2063, 8191]) := check (add b0 (add b5 (add b11 (add b22 empty)))) (by decide +kernel)
  exact check (add b23 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (walk [5503, 6143]) := by
  have b25 : Covers (walk [5503, 6143, 8191, 16381, 19423, 24571, 524287, 636452863]) := check empty (by decide +kernel)
  have b26 : Covers (walk [5503, 6143, 8191, 16381, 19423, 24571, 524287, 1156606111]) := check empty (by decide +kernel)
  have b27 : Covers (walk [5503, 6143, 8191, 16381, 19423, 24571, 524287]) := check (add b25 (add b26 empty)) (by decide +kernel)
  have b28 : Covers (walk [5503, 6143, 8191, 16381, 19423, 48991, 131071, 155383, 249727, 524287, 1048573, 1397761, 2795521]) := check empty (by decide +kernel)
  have b29 : Covers (walk [5503, 6143, 8191, 16381, 19423, 48991, 131071, 155383, 249727]) := check (add b28 empty) (by decide +kernel)
  have b30 : Covers (walk [5503, 6143, 8191, 16381]) := check (add b27 (add b29 empty)) (by decide +kernel)
  have b31 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 262111]) := check empty (by decide +kernel)
  have b32 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 155383, 524287]) := check empty (by decide +kernel)
  have b33 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 155383, 499423, 524287, 1397761]) := check empty (by decide +kernel)
  have b34 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 155383, 499423, 524287, 1048573, 6152191, 25083391]) := check empty (by decide +kernel)
  have b35 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 155383, 499423, 524287, 1048573, 6152191]) := check (add b34 empty) (by decide +kernel)
  have b36 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 155383, 499423, 524287, 1048573]) := check (add b35 empty) (by decide +kernel)
  have b37 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 155383, 499423, 524287, 1048447, 6152191]) := check empty (by decide +kernel)
  have b38 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 155383, 499423, 524287, 1048447, 12050431, 16777183, 25083391]) := check empty (by decide +kernel)
  have b39 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 155383, 499423, 524287, 1048447, 12050431]) := check (add b38 empty) (by decide +kernel)
  have b40 : Covers (walk [5503, 6143, 8191, 15607, 19423, 48991, 131071, 155383, 499423, 524287]) := check (add b33 (add b36 (add b37 (add b39 empty)))) (by decide +kernel)
  have b41 : Covers (walk [5503, 6143, 8191, 15607, 19423]) := check (add b31 (add b32 (add b40 empty))) (by decide +kernel)
  have b42 : Covers (walk [5503, 6143, 8191, 15607, 16381, 48991, 131071, 524287, 16777183, 100646911, 1574961151]) := check empty (by decide +kernel)
  have b43 : Covers (walk [5503, 6143, 8191, 15607, 16381, 48991, 131071, 524287, 16777183]) := check (add b42 empty) (by decide +kernel)
  have b44 : Covers (walk [5503, 6143, 8191, 15607, 16381, 48991, 131071, 524287, 25161727]) := check empty (by decide +kernel)
  have b45 : Covers (walk [5503, 6143, 8191, 15607, 16381, 48991, 131071, 524287, 25083391, 67108351]) := check empty (by decide +kernel)
  have b46 : Covers (walk [5503, 6143, 8191, 15607, 16381, 48991, 131071, 524287]) := check (add b43 (add b44 (add b45 empty))) (by decide +kernel)
  exact check (add b30 (add b41 (add b46 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : Covers (walk [3061, 6121, 8191, 249727]) := by
  have b48 : Covers (walk [3061, 6121, 8191, 249727, 524287, 528383]) := check empty (by decide +kernel)
  have b49 : Covers (walk [3061, 6121, 8191, 249727, 524287, 699007, 1048447]) := check empty (by decide +kernel)
  have b50 : Covers (walk [3061, 6121, 8191, 249727, 524287, 699007]) := check (add b49 empty) (by decide +kernel)
  have b51 : Covers (walk [3061, 6121, 8191, 249727, 524287, 783487, 1048447, 1048573]) := check empty (by decide +kernel)
  have b52 : Covers (walk [3061, 6121, 8191, 249727, 524287, 783487]) := check (add b51 empty) (by decide +kernel)
  have b53 : Covers (walk [3061, 6121, 8191, 249727, 524287]) := check (add b48 (add b50 (add b52 empty))) (by decide +kernel)
  exact check (add b53 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (walk [5503, 6007, 6143]) := by
  have b55 : Covers (walk [5503, 6007, 6143, 19423, 24571, 131071, 155383, 524287, 786271, 1048573]) := check empty (by decide +kernel)
  have b56 : Covers (walk [5503, 6007, 6143, 19423]) := check (add b55 empty) (by decide +kernel)
  exact check (add b56 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk [5503, 6007, 7283]) := by
  have b58 : Covers (walk [5503, 6007, 7283, 8191, 131071, 262111]) := check empty (by decide +kernel)
  exact check (add b58 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (walk [3061, 6121, 8191, 196583]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk [4127]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk [3061, 6121, 8191, 262127]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers (walk [3061, 6121, 8191, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (walk [3061, 6121, 19423]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  have solvedAll := (add b24 (add b47 (add b54 (add b57 (add b59 (add b60 (add b61 (add b62 (add b63 (add b64 empty))))))))))
  exact solvedAll st member p hp high residue far T allowed balance inv

end WindowC1951P4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := WindowC1951P4.solved
