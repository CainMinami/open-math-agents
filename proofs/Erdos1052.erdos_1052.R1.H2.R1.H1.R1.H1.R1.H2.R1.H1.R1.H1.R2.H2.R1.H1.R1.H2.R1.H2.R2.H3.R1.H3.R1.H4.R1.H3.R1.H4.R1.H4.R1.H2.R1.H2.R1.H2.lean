import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/- H2 for the prefix ending with 383 → 607 → 751 → 1531.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383BH2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window383.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (2924194873060406329344, 1828874477311125320759, [1531, 751, 607, 127, 61, 43, 23], 1531, 5)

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
private theorem b7 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 15607, 19423, 24571, 131071]) := by
  have b5 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 15607, 19423, 24571, 131071, 155383, 499423, 524287, 783487]) := check empty (by decide +kernel)
  have b6 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 15607, 19423, 24571, 131071, 155383, 499423]) := check (add b5 empty) (by decide +kernel)
  exact check (add b6 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 15607]) := by
  have b10 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 15607, 55843, 131071, 391711]) := check empty (by decide +kernel)
  have b11 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 15607, 55843]) := check (add b10 empty) (by decide +kernel)
  have b12 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 15607, 94207, 97927, 131071, 499423, 524287]) := check empty (by decide +kernel)
  have b13 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 15607, 94207, 97927]) := check (add b12 empty) (by decide +kernel)
  exact check (add b11 (add b13 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 24481]) := by
  have b15 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 24481, 24571, 131071, 262111, 524287, 1048573]) := check empty (by decide +kernel)
  have b16 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 24481, 24571, 131071, 262111, 524287, 786271]) := check empty (by decide +kernel)
  have b17 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 24481, 24571, 131071, 262111, 524287]) := check (add b15 (add b16 empty)) (by decide +kernel)
  have b18 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 24481, 24571, 131071, 249727, 524287, 1048573]) := check empty (by decide +kernel)
  have b19 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 24481, 24571, 131071, 249727, 524287, 1048447]) := check empty (by decide +kernel)
  have b20 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 24481, 24571, 131071, 249727, 524287]) := check (add b18 (add b19 empty)) (by decide +kernel)
  have b21 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 24481, 24571, 131071]) := check (add b17 (add b20 empty)) (by decide +kernel)
  exact check (add b21 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 19423, 24571]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 19423, 24481, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191]) := by
  have b0 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 16381]) := check empty (by decide +kernel)
  have b1 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 15607, 16381, 24571, 131071, 524287, 786271]) := check empty (by decide +kernel)
  have b2 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 15607, 16381, 24571, 131071, 524287]) := check (add b1 empty) (by decide +kernel)
  have b3 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 15607, 16381, 24571, 131071, 499423, 524287]) := check empty (by decide +kernel)
  have b4 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 15607, 16381]) := check (add b2 (add b3 empty)) (by decide +kernel)
  have b8 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 16381, 94207, 97927, 131071, 249727, 524287, 1397761]) := check empty (by decide +kernel)
  have b9 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143, 8191, 12241, 16381]) := check (add b8 empty) (by decide +kernel)
  exact check (add b0 (add b4 (add b7 (add b9 (add b14 (add b22 (add b23 (add b24 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048447, 1397761]) := by
  have b47 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048447, 1397761, 2096893]) := check empty (by decide +kernel)
  have b48 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048447, 1397761, 2795521, 4194271, 5591041]) := check empty (by decide +kernel)
  have b49 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048447, 1397761, 2795521, 4194271]) := check (add b48 empty) (by decide +kernel)
  have b50 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048447, 1397761, 2795521, 5591041]) := check empty (by decide +kernel)
  have b51 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048447, 1397761, 2795521]) := check (add b49 (add b50 empty)) (by decide +kernel)
  exact check (add b47 (add b51 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048447]) := by
  have b45 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048447, 1048573, 4194271]) := check empty (by decide +kernel)
  have b46 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048447, 1048573]) := check (add b45 empty) (by decide +kernel)
  exact check (add b46 (add b52 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 783487, 1048573]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287]) := by
  have b40 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048573, 1397761, 2795521, 4194271, 5591041]) := check empty (by decide +kernel)
  have b41 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048573, 1397761, 2795521, 4194271]) := check (add b40 empty) (by decide +kernel)
  have b42 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048573, 1397761, 2795521, 3995647]) := check empty (by decide +kernel)
  have b43 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048573, 1397761, 2795521]) := check (add b41 (add b42 empty)) (by decide +kernel)
  have b44 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 1048573]) := check (add b43 empty) (by decide +kernel)
  have b54 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 783487, 1048447, 6152191, 16777183, 67108351]) := check empty (by decide +kernel)
  have b55 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 524287, 783487, 1048447]) := check (add b54 empty) (by decide +kernel)
  exact check (add b44 (add b53 (add b55 (add b56 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311]) := by
  have b38 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 131071]) := check empty (by decide +kernel)
  have b39 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071, 249727]) := check empty (by decide +kernel)
  have b58 : Covers (walk [1951, 2207, 3061, 5503, 6121, 8191, 35311, 70621, 131071]) := check (add b39 (add b57 empty)) (by decide +kernel)
  exact check (add b38 (add b58 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (walk [1951, 2207, 3061, 5503]) := by
  have b32 : Covers (walk [1951, 2207, 3061, 5503, 6007]) := check empty (by decide +kernel)
  have b33 : Covers (walk [1951, 2207, 3061, 5503, 6121, 12241, 19423, 35311, 131071, 282487]) := check empty (by decide +kernel)
  have b34 : Covers (walk [1951, 2207, 3061, 5503, 6121, 12241, 19423, 35311, 131071, 391711]) := check empty (by decide +kernel)
  have b35 : Covers (walk [1951, 2207, 3061, 5503, 6121, 12241, 19423, 35311]) := check (add b33 (add b34 empty)) (by decide +kernel)
  have b36 : Covers (walk [1951, 2207, 3061, 5503, 6121, 12241]) := check (add b35 empty) (by decide +kernel)
  have b37 : Covers (walk [1951, 2207, 3061, 5503, 6121, 15607]) := check empty (by decide +kernel)
  exact check (add b32 (add b36 (add b37 (add b59 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (walk [1951, 3061, 5503, 6007, 6121, 8191]) := by
  have b61 : Covers (walk [1951, 3061, 5503, 6007, 6121, 8191, 8831, 12241, 15607, 24481, 35323, 131071, 499423, 524287, 1048447]) := check empty (by decide +kernel)
  have b62 : Covers (walk [1951, 3061, 5503, 6007, 6121, 8191, 8831, 12241, 15607, 24481]) := check (add b61 empty) (by decide +kernel)
  have b63 : Covers (walk [1951, 3061, 5503, 6007, 6121, 8191, 8831, 12241, 15607]) := check (add b62 empty) (by decide +kernel)
  exact check (add b63 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : Covers (walk [3061]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : Covers (walk [1951, 3061, 6121]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : Covers (walk [1951, 5503]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 24481]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : Covers (walk [1951, 2207, 5503]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : Covers (walk [1951, 3061, 5503, 6007, 6121, 8831]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : Covers (walk [1951, 3061, 5503, 6007, 6143]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b73 : Covers (walk [1951, 3061, 5503, 6007, 7283]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b83 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271, 6152191]) := by
  have b79 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271, 6152191, 9039487]) := check empty (by decide +kernel)
  have b80 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271, 6152191, 12534271]) := check empty (by decide +kernel)
  have b81 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271, 6152191, 11184127]) := check empty (by decide +kernel)
  have b82 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 4194271, 6152191, 10738303]) := check empty (by decide +kernel)
  exact check (add b79 (add b80 (add b81 (add b82 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 19423, 35311, 131071]) := by
  have b86 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 19423, 35311, 131071, 282487, 524287, 3995647]) := check empty (by decide +kernel)
  have b87 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 19423, 35311, 131071, 282487]) := check (add b86 empty) (by decide +kernel)
  have b88 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 19423, 35311, 131071, 249727]) := check empty (by decide +kernel)
  have b89 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 19423, 35311, 131071, 391711, 524287, 1129951]) := check empty (by decide +kernel)
  have b90 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 19423, 35311, 131071, 391711, 524287, 783421, 6152191]) := check empty (by decide +kernel)
  have b91 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 19423, 35311, 131071, 391711, 524287, 783421]) := check (add b90 empty) (by decide +kernel)
  exact check (add b87 (add b88 (add b89 (add b91 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 19423, 35311, 155383]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b94 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381]) := by
  have b74 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 141241]) := check empty (by decide +kernel)
  have b75 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 2259871]) := check empty (by decide +kernel)
  have b76 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 3340927]) := check empty (by decide +kernel)
  have b77 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 3995647, 6152191]) := check empty (by decide +kernel)
  have b78 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481, 35311, 70621, 131071, 524287, 3995647]) := check (add b77 empty) (by decide +kernel)
  have b84 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 24481]) := check (add b74 (add b75 (add b76 (add b78 (add b83 empty))))) (by decide +kernel)
  have b85 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 16381, 35311]) := check empty (by decide +kernel)
  exact check (add b84 (add b85 (add b92 (add b93 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b102 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 15607]) := by
  have b95 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 15607, 19423, 35311, 131071, 499423]) := check empty (by decide +kernel)
  have b96 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 15607, 19423, 35311, 131071]) := check (add b95 empty) (by decide +kernel)
  have b97 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 15607, 19423, 35311, 262111]) := check empty (by decide +kernel)
  have b98 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 15607, 19423]) := check (add b96 (add b97 empty)) (by decide +kernel)
  have b99 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 15607, 24481, 35311, 131071, 262111]) := check empty (by decide +kernel)
  have b100 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 15607, 24481]) := check (add b99 empty) (by decide +kernel)
  have b101 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 15607, 35311, 52201, 70621, 131071]) := check empty (by decide +kernel)
  exact check (add b98 (add b100 (add b101 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b105 : Covers (walk [1951, 2207, 3061, 6121, 8191, 15607]) := by
  have b103 : Covers (walk [1951, 2207, 3061, 6121, 8191, 15607, 16381, 19423, 35311, 70621, 131071, 155383]) := check empty (by decide +kernel)
  have b104 : Covers (walk [1951, 2207, 3061, 6121, 8191, 15607, 16381, 19423, 35311, 70621, 131071, 141241, 524287]) := check empty (by decide +kernel)
  exact check (add b103 (add b104 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b106 : Covers (walk [1951, 3061, 5503, 6121]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : Covers (walk [1951, 3061, 5503, 6143]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b108 : Covers (walk [1951, 3061, 5503, 7283]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b109 : Covers (walk [1951, 3061, 6143]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b110 : Covers (walk [1951, 4127]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b111 : Covers (walk [2063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b112 : Covers (walk [2927]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 19423, 131071]) := by
  have b116 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 19423, 131071, 391711]) := check empty (by decide +kernel)
  have b117 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 19423, 131071, 528127]) := check empty (by decide +kernel)
  have b118 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 19423, 131071, 524287, 1566847]) := check empty (by decide +kernel)
  have b119 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 19423, 131071, 524287, 2991103]) := check empty (by decide +kernel)
  have b120 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 19423, 131071, 524287, 2112511, 6152191]) := check empty (by decide +kernel)
  have b121 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 19423, 131071, 524287, 2112511]) := check (add b120 empty) (by decide +kernel)
  exact check (add b116 (add b117 (add b118 (add b119 (add b121 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b127 : Covers (walk [1951, 2063, 3061, 6121]) := by
  have b113 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 24481, 94207, 131071, 524287, 2112511, 6152191]) := check empty (by decide +kernel)
  have b114 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 24481, 94207, 131071, 524287, 2112511, 4194271]) := check empty (by decide +kernel)
  have b115 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381, 24481]) := check (add b113 (add b114 empty)) (by decide +kernel)
  have b123 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 16381]) := check (add b115 (add b122 empty)) (by decide +kernel)
  have b124 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 19423, 24481, 94207, 131071, 155383]) := check empty (by decide +kernel)
  have b125 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 15607, 19423]) := check empty (by decide +kernel)
  have b126 : Covers (walk [1951, 2063, 3061, 6121, 8191, 12241, 15607, 24481, 131071, 262111]) := check empty (by decide +kernel)
  exact check (add b123 (add b124 (add b125 (add b126 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b129 : Covers (walk [1951, 2063]) := by
  have b128 : Covers (walk [1951, 2063, 3061, 6007, 6121, 12241, 19423]) := check empty (by decide +kernel)
  exact check (add b127 (add b128 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b138 : Covers (walk [1951, 2207, 3061, 6007, 6121, 8191, 35311, 70621]) := by
  have b137 : Covers (walk [1951, 2207, 3061, 6007, 6121, 8191, 35311, 70621, 131071, 141241, 249727]) := check empty (by decide +kernel)
  exact check (add b137 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b139 : Covers (walk [1951, 2207, 3061, 6007]) := by
  have b130 : Covers (walk [1951, 2207, 3061, 6007, 6121, 12241, 15607]) := check empty (by decide +kernel)
  have b131 : Covers (walk [1951, 2207, 3061, 6007, 6121, 12241, 19423, 35311, 70621, 131071]) := check empty (by decide +kernel)
  have b132 : Covers (walk [1951, 2207, 3061, 6007, 6121, 12241]) := check (add b130 (add b131 empty)) (by decide +kernel)
  have b133 : Covers (walk [1951, 2207, 3061, 6007, 6121, 8191, 19423, 131071, 155383, 524287, 1048447]) := check empty (by decide +kernel)
  have b134 : Covers (walk [1951, 2207, 3061, 6007, 6121, 8191, 19423, 131071, 155383]) := check (add b133 empty) (by decide +kernel)
  have b135 : Covers (walk [1951, 2207, 3061, 6007, 6121, 8191, 19423]) := check (add b134 empty) (by decide +kernel)
  have b136 : Covers (walk [1951, 2207, 3061, 6007, 6121, 8191, 16381]) := check empty (by decide +kernel)
  exact check (add b132 (add b135 (add b136 (add b138 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b145 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 19423]) := by
  have b140 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 19423, 24481, 35311, 70621, 141241]) := check empty (by decide +kernel)
  have b141 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 19423, 24481, 35311, 70621, 131071, 155383]) := check empty (by decide +kernel)
  have b142 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 19423, 24481, 35311, 70621, 131071, 141241, 524287]) := check empty (by decide +kernel)
  have b143 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 19423, 24481, 35311, 70621, 131071, 141241, 282481]) := check empty (by decide +kernel)
  have b144 : Covers (walk [1951, 2207, 3061, 6121, 8191, 12241, 19423, 24481, 35311, 70621, 131071, 249727, 262111, 524221, 524287]) := check empty (by decide +kernel)
  exact check (add b140 (add b141 (add b142 (add b143 (add b144 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b146 : Covers (walk []) := by
  have b26 : Covers (walk [1951, 3061, 5503, 6007, 6121, 6143]) := check (add b25 empty) (by decide +kernel)
  have b27 : Covers (walk [1951, 3061, 6007, 6121, 6143, 8191, 12241, 15607]) := check empty (by decide +kernel)
  have b28 : Covers (walk [1951, 3061, 6007]) := check (add b27 empty) (by decide +kernel)
  have b29 : Covers (walk [1951, 3061, 5503, 6007, 6121, 7283, 8191, 12241, 15607]) := check empty (by decide +kernel)
  have b30 : Covers (walk [1951, 3061, 5503, 6007, 6121, 7283]) := check (add b29 empty) (by decide +kernel)
  have b31 : Covers (walk [1951, 3061, 4127]) := check empty (by decide +kernel)
  have b65 : Covers (walk [2207]) := check empty (by decide +kernel)
  exact check (add b26 (add b28 (add b30 (add b31 (add b60 (add b64 (add b65 (add b66 (add b67 (add b68 (add b69 (add b70 (add b71 (add b72 (add b73 (add b94 (add b102 (add b105 (add b106 (add b107 (add b108 (add b109 (add b110 (add b111 (add b112 (add b129 (add b139 (add b145 empty)))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b146 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383BH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := Window383BH2.solved
