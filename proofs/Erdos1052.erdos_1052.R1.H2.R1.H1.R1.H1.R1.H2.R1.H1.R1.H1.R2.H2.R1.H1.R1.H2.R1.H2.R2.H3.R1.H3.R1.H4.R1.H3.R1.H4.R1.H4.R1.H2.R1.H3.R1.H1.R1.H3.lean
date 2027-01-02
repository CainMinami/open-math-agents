import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Part 3 of the continuation through 1951. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace WindowC1951P3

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
private theorem b19 : Covers (walk [5503, 6007, 8191, 15607]) := by
  have b0 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 155383]) := check empty (by decide +kernel)
  have b1 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 155383]) := check empty (by decide +kernel)
  have b2 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 262111, 524287]) := check empty (by decide +kernel)
  have b3 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 262111, 524221, 524287, 12050431]) := check empty (by decide +kernel)
  have b4 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 262111, 524221]) := check (add b3 empty) (by decide +kernel)
  have b5 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 262111, 499423, 524221]) := check empty (by decide +kernel)
  have b6 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 262111, 499423, 524287, 12050431, 25083391]) := check empty (by decide +kernel)
  have b7 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 262111, 499423, 524287, 12050431, 63926143]) := check empty (by decide +kernel)
  have b8 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 262111, 499423, 524287, 12050431]) := check (add b6 (add b7 empty)) (by decide +kernel)
  have b9 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 262111, 499423, 524287, 16777183, 25083391]) := check empty (by decide +kernel)
  have b10 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 262111]) := check (add b2 (add b4 (add b5 (add b8 (add b9 empty))))) (by decide +kernel)
  have b11 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 499423, 524287, 1048447]) := check empty (by decide +kernel)
  have b12 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991, 131071, 499423]) := check (add b11 empty) (by decide +kernel)
  have b13 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48991]) := check (add b0 (add b1 (add b10 (add b12 empty)))) (by decide +kernel)
  have b14 : Covers (walk [5503, 6007, 8191, 15607, 19423, 48767]) := check empty (by decide +kernel)
  have b15 : Covers (walk [5503, 6007, 8191, 15607, 19423, 70607, 131071, 155383]) := check empty (by decide +kernel)
  have b16 : Covers (walk [5503, 6007, 8191, 15607, 19423]) := check (add b13 (add b14 (add b15 empty))) (by decide +kernel)
  have b17 : Covers (walk [5503, 6007, 8191, 15607, 16381, 48991]) := check empty (by decide +kernel)
  have b18 : Covers (walk [5503, 6007, 8191, 15607, 16381, 70607]) := check empty (by decide +kernel)
  exact check (add b16 (add b17 (add b18 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : Covers (walk [5503, 6007, 8191]) := by
  have b20 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 131071, 155383, 524287, 786431]) := check empty (by decide +kernel)
  have b21 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 131071, 155383, 524287, 1048573, 1397761, 2795521, 4194271]) := check empty (by decide +kernel)
  have b22 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 131071, 155383, 524287, 1048573]) := check (add b21 empty) (by decide +kernel)
  have b23 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 131071, 155383, 524287]) := check (add b20 (add b22 empty)) (by decide +kernel)
  have b24 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 131071, 155383, 249727, 4194271, 12050431, 24100861]) := check empty (by decide +kernel)
  have b25 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 131071, 155383]) := check (add b23 (add b24 empty)) (by decide +kernel)
  have b26 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 131071]) := check (add b25 empty) (by decide +kernel)
  have b27 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 116537, 131071, 524287, 4194271, 12050431]) := check empty (by decide +kernel)
  have b28 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 116537, 131071, 524287, 4194271, 25083391]) := check empty (by decide +kernel)
  have b29 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 116537, 131071, 524287, 4194271]) := check (add b27 (add b28 empty)) (by decide +kernel)
  have b30 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991, 116537, 131071, 524287, 3995647]) := check empty (by decide +kernel)
  have b31 : Covers (walk [5503, 6007, 8191, 16381, 19423, 48991]) := check (add b26 (add b29 (add b30 empty))) (by decide +kernel)
  have b32 : Covers (walk [5503, 6007, 8191, 16381]) := check (add b31 empty) (by decide +kernel)
  have b33 : Covers (walk [5503, 6007, 8191, 18371]) := check empty (by decide +kernel)
  have b34 : Covers (walk [5503, 6007, 8191, 19423]) := check empty (by decide +kernel)
  exact check (add b19 (add b32 (add b33 (add b34 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (walk [6007]) := by
  have b36 : Covers (walk [6007, 6143, 8191, 16381, 19423, 24571, 131071, 195967, 524287, 786271, 1048573, 3995647]) := check empty (by decide +kernel)
  have b37 : Covers (walk [6007, 6143, 8191, 16381, 19423, 24571, 131071, 195967, 524287, 786271, 1048573, 6681511]) := check empty (by decide +kernel)
  have b38 : Covers (walk [6007, 6143, 8191, 16381, 19423, 24571, 131071, 195967, 524287, 786271, 1048573, 4194271, 33554167]) := check empty (by decide +kernel)
  have b39 : Covers (walk [6007, 6143, 8191, 16381, 19423, 24571, 131071, 195967, 524287, 786271]) := check (add b36 (add b37 (add b38 empty))) (by decide +kernel)
  have b40 : Covers (walk [6007, 6143, 8191, 16381, 19423, 24571, 131071, 155383, 524287]) := check empty (by decide +kernel)
  have b41 : Covers (walk [6007, 6143, 8191, 16381]) := check (add b39 (add b40 empty)) (by decide +kernel)
  have b42 : Covers (walk [6007, 6143, 8191, 15607, 16381]) := check empty (by decide +kernel)
  have b43 : Covers (walk [6007, 6143, 8191, 15607, 19423, 24571, 131071, 499423, 524287, 1048447]) := check empty (by decide +kernel)
  have b44 : Covers (walk [6007, 6143, 8191, 15607, 19423, 24571, 131071, 499423, 524287, 786271, 1048447, 3135487, 63926143]) := check empty (by decide +kernel)
  have b45 : Covers (walk [6007, 6143, 8191, 15607, 19423, 24571, 131071, 499423, 524287, 786271, 1048447]) := check (add b44 empty) (by decide +kernel)
  have b46 : Covers (walk [6007, 6143, 8191, 15607, 19423, 24571, 131071, 499423, 524287, 786271, 1048573, 4194271]) := check empty (by decide +kernel)
  have b47 : Covers (walk [6007, 6143, 8191, 15607, 19423, 24571, 131071, 499423, 524287, 786271, 1048573, 3135487, 63926143]) := check empty (by decide +kernel)
  have b48 : Covers (walk [6007, 6143, 8191, 15607, 19423, 24571, 131071, 499423]) := check (add b43 (add b45 (add b46 (add b47 empty)))) (by decide +kernel)
  have b49 : Covers (walk [6007, 6143, 8191, 15607, 19423, 24571, 131071, 262111]) := check empty (by decide +kernel)
  have b50 : Covers (walk [6007, 6143, 8191, 15607, 19423, 24571, 131071]) := check (add b48 (add b49 empty)) (by decide +kernel)
  have b51 : Covers (walk [6007, 6143, 8191, 15607, 19423, 24571, 155383]) := check empty (by decide +kernel)
  exact check (add b41 (add b42 (add b50 (add b51 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk [3061, 6121, 15607]) := by
  have b53 : Covers (walk [3061, 6121, 15607, 19423, 131071, 195071]) := check empty (by decide +kernel)
  have b54 : Covers (walk [3061, 6121, 15607, 19423, 131071, 190753]) := check empty (by decide +kernel)
  have b55 : Covers (walk [3061, 6121, 15607, 19423, 131071, 288383]) := check empty (by decide +kernel)
  have b56 : Covers (walk [3061, 6121, 15607, 19423, 131071, 155383, 524287, 12050431]) := check empty (by decide +kernel)
  have b57 : Covers (walk [3061, 6121, 15607, 19423, 131071, 155383, 524287]) := check (add b56 empty) (by decide +kernel)
  have b58 : Covers (walk [3061, 6121, 15607, 19423, 131071]) := check (add b53 (add b54 (add b55 (add b57 empty)))) (by decide +kernel)
  exact check (add b58 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : Covers (walk [3061, 8191]) := by
  have b60 : Covers (walk [3061, 8191, 9011]) := check empty (by decide +kernel)
  exact check (add b60 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk [5503, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : Covers (walk [3061, 6121, 8191, 288383]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (walk [3061, 7283]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : Covers (walk [5503, 7283]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : Covers (walk [3061, 6121, 8191, 313211]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (walk [3061, 5503]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  have solvedAll := (add b35 (add b52 (add b59 (add b61 (add b62 (add b63 (add b64 (add b65 (add b66 (add b67 empty))))))))))
  exact solvedAll st member p hp high residue far T allowed balance inv

end WindowC1951P3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := WindowC1951P3.solved
