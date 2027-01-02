import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Part 2 of the continuation through 1951. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace WindowC1951P2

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
private theorem b30 : Covers (walk [3061, 6143, 8191, 131071, 524287]) := by
  have b0 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 6152191, 11184127, 12050431]) := check empty (by decide +kernel)
  have b1 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 6152191, 11184127]) := check (add b0 empty) (by decide +kernel)
  have b2 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 6152191, 10738303]) := check empty (by decide +kernel)
  have b3 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 6152191, 9943873]) := check empty (by decide +kernel)
  have b4 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 6152191, 8096383]) := check empty (by decide +kernel)
  have b5 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 6152191, 12050431, 16777183]) := check empty (by decide +kernel)
  have b6 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 6152191, 12050431, 13363711]) := check empty (by decide +kernel)
  have b7 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 6152191]) := check (add b1 (add b2 (add b3 (add b4 (add b5 (add b6 empty)))))) (by decide +kernel)
  have b8 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 5978143, 6152191, 25161727]) := check empty (by decide +kernel)
  have b9 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 5978143, 6152191, 16777183, 33554167]) := check empty (by decide +kernel)
  have b10 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 5978143, 6152191, 16777183]) := check (add b9 empty) (by decide +kernel)
  have b11 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271, 5978143]) := check (add b8 (add b10 empty)) (by decide +kernel)
  have b12 : Covers (walk [3061, 6143, 8191, 131071, 524287, 4194271]) := check (add b7 (add b11 empty)) (by decide +kernel)
  have b13 : Covers (walk [3061, 6143, 8191, 131071, 524287, 1572607, 36021847, 2147483647]) := check empty (by decide +kernel)
  have b14 : Covers (walk [3061, 6143, 8191, 131071, 524287, 1572607, 36021847]) := check (add b13 empty) (by decide +kernel)
  have b15 : Covers (walk [3061, 6143, 8191, 131071, 524287, 1572607, 50145301, 135244201]) := check empty (by decide +kernel)
  have b16 : Covers (walk [3061, 6143, 8191, 131071, 524287, 1572607, 50145301]) := check (add b15 empty) (by decide +kernel)
  have b17 : Covers (walk [3061, 6143, 8191, 131071, 524287, 1572607]) := check (add b14 (add b16 empty)) (by decide +kernel)
  have b18 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3340927, 6152191]) := check empty (by decide +kernel)
  have b19 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3340927]) := check (add b18 empty) (by decide +kernel)
  have b20 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3995647, 6152191, 12050431]) := check empty (by decide +kernel)
  have b21 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3995647, 6152191]) := check (add b20 empty) (by decide +kernel)
  have b22 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3995647, 4194271, 12050431, 24100861]) := check empty (by decide +kernel)
  have b23 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3995647, 4194271, 12050431]) := check (add b22 empty) (by decide +kernel)
  have b24 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3995647, 4194271]) := check (add b23 empty) (by decide +kernel)
  have b25 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3995647]) := check (add b21 (add b24 empty)) (by decide +kernel)
  have b26 : Covers (walk [3061, 6143, 8191, 131071, 524287, 2930401]) := check empty (by decide +kernel)
  have b27 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3120643, 6152191]) := check empty (by decide +kernel)
  have b28 : Covers (walk [3061, 6143, 8191, 131071, 524287, 3120643]) := check (add b27 empty) (by decide +kernel)
  have b29 : Covers (walk [3061, 6143, 8191, 131071, 524287, 1785793, 16777183]) := check empty (by decide +kernel)
  exact check (add b12 (add b17 (add b19 (add b25 (add b26 (add b28 (add b29 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : Covers (walk [3061, 6143]) := by
  have b31 : Covers (walk [3061, 6143, 19423]) := check empty (by decide +kernel)
  have b32 : Covers (walk [3061, 6143, 8191, 131071, 1785793]) := check empty (by decide +kernel)
  have b33 : Covers (walk [3061, 6143, 8191, 131071, 1048447, 1572607, 2096893, 4194271]) := check empty (by decide +kernel)
  have b34 : Covers (walk [3061, 6143, 8191, 131071, 1048447, 1572607]) := check (add b33 empty) (by decide +kernel)
  have b35 : Covers (walk [3061, 6143, 8191, 131071, 1048447]) := check (add b34 empty) (by decide +kernel)
  have b36 : Covers (walk [3061, 6143, 8191, 131071, 699007, 1572607]) := check empty (by decide +kernel)
  have b37 : Covers (walk [3061, 6143, 8191, 131071, 699007]) := check (add b36 empty) (by decide +kernel)
  have b38 : Covers (walk [3061, 6143, 15607]) := check empty (by decide +kernel)
  have b39 : Covers (walk [3061, 6143, 8191, 249727]) := check empty (by decide +kernel)
  have b40 : Covers (walk [3061, 6143, 8191, 262111]) := check empty (by decide +kernel)
  have b41 : Covers (walk [3061, 6143, 8191, 190753]) := check empty (by decide +kernel)
  have b42 : Covers (walk [3061, 6143, 8191, 208807]) := check empty (by decide +kernel)
  have b43 : Covers (walk [3061, 6143, 8191, 131071, 1572607]) := check empty (by decide +kernel)
  exact check (add b30 (add b31 (add b32 (add b35 (add b37 (add b38 (add b39 (add b40 (add b41 (add b42 (add b43 empty))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : Covers (walk [3061, 6121, 8191, 262111]) := by
  have b45 : Covers (walk [3061, 6121, 8191, 262111, 524221, 524287, 783487]) := check empty (by decide +kernel)
  have b46 : Covers (walk [3061, 6121, 8191, 262111, 524221, 524287, 1048573, 1554733]) := check empty (by decide +kernel)
  have b47 : Covers (walk [3061, 6121, 8191, 262111, 524221, 524287, 1048573]) := check (add b46 empty) (by decide +kernel)
  have b48 : Covers (walk [3061, 6121, 8191, 262111, 524221, 524287, 699007]) := check empty (by decide +kernel)
  have b49 : Covers (walk [3061, 6121, 8191, 262111, 524221]) := check (add b45 (add b47 (add b48 empty))) (by decide +kernel)
  have b50 : Covers (walk [3061, 6121, 8191, 262111, 524287]) := check empty (by decide +kernel)
  exact check (add b49 (add b50 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk [3061, 6007]) := by
  have b52 : Covers (walk [3061, 6007, 8191, 262111]) := check empty (by decide +kernel)
  have b53 : Covers (walk [3061, 6007, 8191, 249727, 524287]) := check empty (by decide +kernel)
  have b54 : Covers (walk [3061, 6007, 8191]) := check (add b52 (add b53 empty)) (by decide +kernel)
  have b55 : Covers (walk [3061, 6007, 15607, 19423, 131071, 499423, 524287, 1048573]) := check empty (by decide +kernel)
  exact check (add b54 (add b55 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk [3061, 6121, 12241]) := by
  have b57 : Covers (walk [3061, 6121, 12241, 24481, 131071, 786431]) := check empty (by decide +kernel)
  have b58 : Covers (walk [3061, 6121, 12241, 24481, 131071, 699007]) := check empty (by decide +kernel)
  have b59 : Covers (walk [3061, 6121, 12241, 24481, 131071]) := check (add b57 (add b58 empty)) (by decide +kernel)
  have b60 : Covers (walk [3061, 6121, 12241, 24481]) := check (add b59 empty) (by decide +kernel)
  have b61 : Covers (walk [3061, 6121, 12241, 33023]) := check empty (by decide +kernel)
  exact check (add b60 (add b61 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (walk [3061, 6121, 8191, 190753]) := by
  have b63 : Covers (walk [3061, 6121, 8191, 190753, 524287, 1048447]) := check empty (by decide +kernel)
  exact check (add b63 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : Covers (walk [3061, 6121, 8191, 208807]) := by
  have b65 : Covers (walk [3061, 6121, 8191, 208807, 524287, 1048447]) := check empty (by decide +kernel)
  exact check (add b65 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : Covers (walk [3061, 6121, 8191, 195071]) := by
  have b67 : Covers (walk [3061, 6121, 8191, 195071, 524287]) := check empty (by decide +kernel)
  exact check (add b67 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (walk [3061, 6121, 8191, 193757]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : Covers (walk [3061, 6121, 8191, 131063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : Covers (walk [3061, 6121, 9011]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have solvedAll := (add b44 (add b51 (add b56 (add b62 (add b64 (add b66 (add b68 (add b69 (add b70 (add b71 empty))))))))))
  exact solvedAll st member p hp high residue far T allowed balance inv

end WindowC1951P2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := WindowC1951P2.solved
