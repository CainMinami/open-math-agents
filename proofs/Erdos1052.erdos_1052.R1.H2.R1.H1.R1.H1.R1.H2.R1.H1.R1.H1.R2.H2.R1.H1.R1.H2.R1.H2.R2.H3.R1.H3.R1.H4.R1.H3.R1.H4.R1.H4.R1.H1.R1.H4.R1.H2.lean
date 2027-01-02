import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! The 85 archived checks below 367, 607, 751, described by their paths. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Window367FH2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 2.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 9 = 0 then 2 else if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1829212415154192384, 1144658661250062661, [751, 607, 367, 127, 61, 43], 751, 4)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private def via15607 (tail : List ℕ) := 1213 :: 1523 :: 1951 :: 6091 :: 8191 :: 15607 :: tail
private def via1951 (tail : List ℕ) := 1213 :: 1523 :: 1951 :: tail
private def via1523 (tail : List ℕ) := 1213 :: 1523 :: tail
private def via761 (tail : List ℕ) := 761 :: 1951 :: tail

private theorem check (path : List ℕ) {xs : List State} (covered : ∀ t ∈ xs, Covers t) :
    type_of% (@No37Window367.of_check (walk path) xs covered) :=
  @No37Window367.of_check (walk path) xs covered

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : Covers (walk (via1951 [6091])) := by
  have b0 := check (via15607 [262111]) empty (by decide +kernel)
  have b1 := check (via15607 [194911]) empty (by decide +kernel)
  have b2 := check (via15607 [131071, 499423, 3561367]) empty (by decide +kernel)
  have b3 := check (via15607 [131071, 499423, 4194271]) empty (by decide +kernel)
  have b4 := check (via15607 [131071, 499423]) (add b2 (add b3 empty)) (by decide +kernel)
  have b5 := check (via15607 [131071, 524287, 4194271, 12474367]) empty (by decide +kernel)
  have b6 := check (via15607 [131071, 524287, 4194271]) (add b5 empty) (by decide +kernel)
  have b7 := check (via15607 [131071, 524287, 6152191]) empty (by decide +kernel)
  have b8 := check (via15607 [131071, 524287]) (add b6 (add b7 empty)) (by decide +kernel)
  have b9 := check (via15607 []) (add b0 (add b1 (add b4 (add b8 empty)))) (by decide +kernel)
  have b10 := check (via1951 [6091, 8191, 16381, 131071, 194911, 6152191, 24948607, 798355423]) empty (by decide +kernel)
  have b11 := check (via1951 [6091, 8191, 16381, 131071, 194911, 6152191, 24948607]) (add b10 empty) (by decide +kernel)
  have b12 := check (via1951 [6091, 8191, 16381, 131071, 194911, 6152191]) (add b11 empty) (by decide +kernel)
  have b13 := check (via1951 [6091, 8191, 16381, 131071, 194911]) (add b12 empty) (by decide +kernel)
  have b14 := check (via1951 [6091, 8191, 16381, 131071, 504991]) empty (by decide +kernel)
  have b15 := check (via1951 [6091, 8191, 16381, 131071, 417271]) empty (by decide +kernel)
  have b16 := check (via1951 [6091, 8191, 16381, 131071, 524287, 528383]) empty (by decide +kernel)
  have b17 := check (via1951 [6091, 8191, 16381, 131071]) (add b13 (add b14 (add b15 (add b16 empty)))) (by decide +kernel)
  exact check (via1951 [6091]) (add b9 (add b17 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : Covers (walk (via1523 [])) := by
  have b19 := check (via1951 [6143, 8191, 15607, 131071, 499423]) empty (by decide +kernel)
  have b20 := check (via1951 [6143, 8191, 15607, 131071, 524287, 1048447]) empty (by decide +kernel)
  have b21 := check (via1951 [6143, 8191, 16381, 131071, 249727, 524287]) empty (by decide +kernel)
  have b22 := check (via1951 [6143]) (add b19 (add b20 (add b21 empty))) (by decide +kernel)
  have b23 := check (via1951 [6007, 8191, 15607]) empty (by decide +kernel)
  have b24 := check (via1951 [6007, 8191, 16381, 131071, 524287, 1048573, 6291437]) empty (by decide +kernel)
  have b25 := check (via1951 [6007, 8191, 16381, 131071, 524287, 1048573]) (add b24 empty) (by decide +kernel)
  have b26 := check (via1951 [6007]) (add b23 (add b25 empty)) (by decide +kernel)
  have b27 := check (via1951 [5503, 6091]) empty (by decide +kernel)
  have b28 := check (via1951 [5503]) (add b27 empty) (by decide +kernel)
  have b29 := check (via1951 [8191]) empty (by decide +kernel)
  have b30 := check (via1951 [4127]) empty (by decide +kernel)
  have b31 := check (via1951 [8807]) empty (by decide +kernel)
  have b32 := check (via1951 [9011]) empty (by decide +kernel)
  have b33 := check (via1951 [9137]) empty (by decide +kernel)
  have b34 := check (via1951 []) (add b18 (add b22 (add b26 (add b28 (add b29 (add b30 (add b31 (add b32 (add b33 empty))))))))) (by decide +kernel)
  have b35 := check (via1523 [2063, 6091, 8191, 11743, 131071, 262111]) empty (by decide +kernel)
  have b36 := check (via1523 [2063, 6091, 8191, 11743, 131071, 194911, 524287, 1048447, 2112511]) empty (by decide +kernel)
  have b37 := check (via1523 [2063, 6091, 8191, 11743, 131071, 194911, 524287, 1048447]) (add b36 empty) (by decide +kernel)
  have b38 := check (via1523 [2063, 6091, 8191, 11743]) (add b35 (add b37 empty)) (by decide +kernel)
  have b39 := check (via1523 [2063]) (add b38 empty) (by decide +kernel)
  have b40 := check (via1523 [5503]) empty (by decide +kernel)
  have b41 := check (via1523 [2927]) empty (by decide +kernel)
  have b42 := check (via1523 [6007]) empty (by decide +kernel)
  have b43 := check (via1523 [4127]) empty (by decide +kernel)
  have b44 := check (via1523 [6091]) empty (by decide +kernel)
  have b45 := check (via1523 [6143]) empty (by decide +kernel)
  exact check (via1523 []) (add b34 (add b39 (add b40 (add b41 (add b42 (add b43 (add b44 (add b45 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b77 : Covers (walk [761]) := by
  have b54 := check (via761 [5503, 8191, 11743, 16381]) empty (by decide +kernel)
  have b55 := check (via761 [5503, 8191, 11743, 15607, 19423, 131071]) empty (by decide +kernel)
  have b56 := check (via761 [5503, 8191, 11743, 15607, 19423]) (add b55 empty) (by decide +kernel)
  have b57 := check (via761 [5503, 8191]) (add b54 (add b56 empty)) (by decide +kernel)
  have b58 := check (via761 [5503, 6143, 8191, 19423, 155383, 524287, 1048447]) empty (by decide +kernel)
  have b59 := check (via761 [5503, 6143, 8191, 19423, 131071, 1048447, 1572607]) empty (by decide +kernel)
  have b60 := check (via761 [5503, 6143, 8191, 19423]) (add b58 (add b59 empty)) (by decide +kernel)
  have b61 := check (via761 [5503]) (add b57 (add b60 empty)) (by decide +kernel)
  have b62 := check (via761 [6007, 6143, 8191, 15607, 131071, 524287, 1048447, 1048573, 1572607, 49209343]) empty (by decide +kernel)
  have b63 := check (via761 [6007, 6143, 8191, 15607, 131071, 524287]) (add b62 empty) (by decide +kernel)
  have b64 := check (via761 [6007, 6143, 8191, 15607, 131071, 499423]) empty (by decide +kernel)
  have b65 := check (via761 [6007, 6143, 8191, 15607]) (add b63 (add b64 empty)) (by decide +kernel)
  have b66 := check (via761 [6007, 6143, 8191, 19423, 131071, 155383, 249727, 262111]) empty (by decide +kernel)
  have b67 := check (via761 [6007, 6143]) (add b65 (add b66 empty)) (by decide +kernel)
  have b68 := check (via761 [6007, 8191, 11743]) empty (by decide +kernel)
  have b69 := check (via761 []) (add b61 (add b67 (add b68 empty))) (by decide +kernel)
  have b70 := check [761, 1213, 8191, 11743, 262111] empty (by decide +kernel)
  have b71 := check [761, 1213, 8191, 11743, 131071, 1048447] empty (by decide +kernel)
  have b72 := check [761, 1213, 8191, 11743, 131071] (add b71 empty) (by decide +kernel)
  have b73 := check [761, 1213, 8191, 11743] (add b70 (add b72 empty)) (by decide +kernel)
  have b74 := check [761, 1213, 8191] (add b73 empty) (by decide +kernel)
  have b75 := check [761, 1213, 6143, 24571, 131071, 524287] empty (by decide +kernel)
  have b76 := check [761, 1213, 6143] (add b75 empty) (by decide +kernel)
  exact check [761] (add b69 (add b74 (add b76 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b84 : Covers (walk []) := by
  have b47 := check [1213, 1951, 2063, 6007, 6143, 8191, 15607, 131071, 262111, 499423] empty (by decide +kernel)
  have b48 := check [1213, 1951, 2063, 6007, 6143, 8191, 15607, 131071, 262111] (add b47 empty) (by decide +kernel)
  have b49 := check [1213, 1951, 2063, 6007, 6143, 8191, 15607] (add b48 empty) (by decide +kernel)
  have b50 := check [1213, 1951] (add b49 empty) (by decide +kernel)
  have b51 := check [1213, 2063] empty (by decide +kernel)
  have b52 := check [1213, 2927] empty (by decide +kernel)
  have b53 := check [1213] (add b46 (add b50 (add b51 (add b52 empty)))) (by decide +kernel)
  have b78 := check [1031, 1213, 6007] empty (by decide +kernel)
  have b79 := check [1031] (add b78 empty) (by decide +kernel)
  have b80 := check [1151] empty (by decide +kernel)
  have b81 := check [773] empty (by decide +kernel)
  have b82 := check [1097] empty (by decide +kernel)
  have b83 := check [1523] empty (by decide +kernel)
  exact check [] (add b53 (add b77 (add b79 (add b80 (add b81 (add b82 (add b83 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  exact b84 p hp high residue far T allowed balance inv

end Window367FH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := Window367FH2.solved
