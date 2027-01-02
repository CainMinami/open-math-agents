import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/- H2 for the prefix ending with 383 → 487 → 607 → 1531.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383AH2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window383.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1897615821879625383936, 1185967870107214422383, [1531, 607, 487, 127, 47, 43, 23], 1531, 5)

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
private theorem b12 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571, 97927, 131071]) := by
  have b11 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571, 97927, 131071, 786271, 50138623]) := check empty (by decide +kernel)
  exact check (add b11 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571]) := by
  have b4 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571, 94207, 391711]) := check empty (by decide +kernel)
  have b5 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571, 94207]) := check (add b4 empty) (by decide +kernel)
  have b6 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571, 131071, 155383, 524287, 786271]) := check empty (by decide +kernel)
  have b7 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571, 131071, 155383, 524287, 699007]) := check empty (by decide +kernel)
  have b8 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571, 131071, 155383, 524287, 770047, 786271, 1994623]) := check empty (by decide +kernel)
  have b9 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571, 131071, 155383, 524287]) := check (add b6 (add b7 (add b8 empty))) (by decide +kernel)
  have b10 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24571, 131071, 155383, 391711, 524287]) := check empty (by decide +kernel)
  exact check (add b5 (add b9 (add b10 (add b12 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 24481, 24571, 52201, 131071, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381]) := by
  have b14 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24481, 131071, 155383, 524287, 699007, 1048573]) := check empty (by decide +kernel)
  have b15 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24481, 131071, 155383, 524287, 770047, 1048573, 1994623, 4194271, 33554167, 200548351]) := check empty (by decide +kernel)
  have b16 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24481, 131071, 155383, 524287, 770047, 1048573, 1994623, 4194271, 33554167]) := check (add b15 empty) (by decide +kernel)
  have b17 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24481, 131071, 155383, 524287, 770047, 1048573]) := check (add b16 empty) (by decide +kernel)
  have b18 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24481, 131071]) := check (add b14 (add b17 empty)) (by decide +kernel)
  have b19 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423, 24481, 94207, 131071, 1994623]) := check empty (by decide +kernel)
  have b20 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 16381, 19423]) := check (add b13 (add b18 (add b19 empty))) (by decide +kernel)
  exact check (add b20 (add b21 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15823]) := by
  have b25 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15823, 16381, 19423, 24571, 126583]) := check empty (by decide +kernel)
  have b26 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15823, 16381, 19423, 24571]) := check (add b25 empty) (by decide +kernel)
  exact check (add b26 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : Covers (walk [3061, 6121, 6143, 8191, 12241]) := by
  have b0 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 15823, 19423, 24481, 131071, 155383]) := check empty (by decide +kernel)
  have b1 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 15823, 19423, 24481]) := check (add b0 empty) (by decide +kernel)
  have b2 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 15823, 19423, 24571, 131071]) := check empty (by decide +kernel)
  have b3 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 15823]) := check (add b1 (add b2 empty)) (by decide +kernel)
  have b23 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583, 19423, 24481, 24571, 34591, 131071]) := check empty (by decide +kernel)
  have b24 : Covers (walk [3061, 6121, 6143, 8191, 12241, 15583]) := check (add b3 (add b22 (add b23 empty))) (by decide +kernel)
  have b28 : Covers (walk [3061, 6121, 6143, 8191, 12241, 16381]) := check empty (by decide +kernel)
  exact check (add b24 (add b27 (add b28 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : Covers (walk [3061, 5503, 6121, 7283, 8191, 12241, 15583]) := by
  have b30 : Covers (walk [3061, 5503, 6121, 7283, 8191, 12241, 15583, 131071, 391711, 524287, 770047, 783421]) := check empty (by decide +kernel)
  have b31 : Covers (walk [3061, 5503, 6121, 7283, 8191, 12241, 15583, 131071, 391711, 524287, 770047]) := check (add b30 empty) (by decide +kernel)
  have b32 : Covers (walk [3061, 5503, 6121, 7283, 8191, 12241, 15583, 131071, 391711, 524287, 783421, 1048447]) := check empty (by decide +kernel)
  have b33 : Covers (walk [3061, 5503, 6121, 7283, 8191, 12241, 15583, 131071, 391711]) := check (add b31 (add b32 empty)) (by decide +kernel)
  have b34 : Covers (walk [3061, 5503, 6121, 7283, 8191, 12241, 15583, 131071, 262111, 524287, 1048573]) := check empty (by decide +kernel)
  have b35 : Covers (walk [3061, 5503, 6121, 7283, 8191, 12241, 15583, 131071, 262111, 524287]) := check (add b34 empty) (by decide +kernel)
  have b36 : Covers (walk [3061, 5503, 6121, 7283, 8191, 12241, 15583, 131071]) := check (add b33 (add b35 empty)) (by decide +kernel)
  exact check (add b36 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (walk [3061, 4127]) := by
  have b45 : Covers (walk [3061, 4127, 6121, 8191, 12241, 15583, 19423]) := check empty (by decide +kernel)
  have b46 : Covers (walk [3061, 4127, 6121, 8191, 12241]) := check (add b45 empty) (by decide +kernel)
  exact check (add b46 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (walk [3061, 5503, 6121, 6143, 8647]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : Covers (walk [3061, 5503, 6121, 6143, 8191, 19423]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : Covers (walk [3061, 6121, 6143, 12241]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : Covers (walk [3061, 6143]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (walk [3061, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 34591]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : Covers (walk [3061, 6121, 8647]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 35327]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 48767]) := by
  have b63 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 48767, 131071]) := check empty (by decide +kernel)
  exact check (add b63 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381]) := by
  have b55 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 94207, 97927, 131071]) := check empty (by decide +kernel)
  have b56 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 94207]) := check (add b55 empty) (by decide +kernel)
  have b57 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 93497]) := check empty (by decide +kernel)
  have b58 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 34591, 131071, 391711]) := check empty (by decide +kernel)
  have b59 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 34591, 131071, 524287, 1048573, 1397761]) := check empty (by decide +kernel)
  have b60 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 34591, 131071]) := check (add b58 (add b59 empty)) (by decide +kernel)
  have b61 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583, 16381, 19423, 34591]) := check (add b60 empty) (by decide +kernel)
  exact check (add b56 (add b57 (add b61 (add b62 (add b64 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b77 : Covers (walk [3061, 5503, 6121, 8191, 8647, 15583, 17293]) := by
  have b75 : Covers (walk [3061, 5503, 6121, 8191, 8647, 15583, 17293, 19423, 131071, 524287]) := check empty (by decide +kernel)
  have b76 : Covers (walk [3061, 5503, 6121, 8191, 8647, 15583, 17293, 19423, 131071]) := check (add b75 empty) (by decide +kernel)
  exact check (add b76 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (walk [3061, 5503, 6121, 8191, 8647]) := by
  have b70 : Covers (walk [3061, 5503, 6121, 8191, 8647, 12241, 17293]) := check empty (by decide +kernel)
  have b71 : Covers (walk [3061, 5503, 6121, 8191, 8647, 12241, 19423, 24481, 131071]) := check empty (by decide +kernel)
  have b72 : Covers (walk [3061, 5503, 6121, 8191, 8647, 12241, 19423]) := check (add b71 empty) (by decide +kernel)
  have b73 : Covers (walk [3061, 5503, 6121, 8191, 8647, 12241]) := check (add b70 (add b72 empty)) (by decide +kernel)
  have b74 : Covers (walk [3061, 5503, 6121, 8191, 8647, 16381]) := check empty (by decide +kernel)
  exact check (add b73 (add b74 (add b77 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b84 : Covers (walk [3061, 5503, 6121, 8191, 8831]) := by
  have b79 : Covers (walk [3061, 5503, 6121, 8191, 8831, 15583]) := check empty (by decide +kernel)
  have b80 : Covers (walk [3061, 5503, 6121, 8191, 8831, 12241, 19423, 35323, 131071]) := check empty (by decide +kernel)
  have b81 : Covers (walk [3061, 5503, 6121, 8191, 8831, 12241, 19423]) := check (add b80 empty) (by decide +kernel)
  have b82 : Covers (walk [3061, 5503, 6121, 8191, 8831, 12241, 15583, 35323, 131071, 524287]) := check empty (by decide +kernel)
  have b83 : Covers (walk [3061, 5503, 6121, 8191, 8831, 12241, 15583]) := check (add b82 empty) (by decide +kernel)
  exact check (add b79 (add b81 (add b83 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b85 : Covers (walk [3061, 5503, 6121, 8191]) := by
  have b66 : Covers (walk [3061, 5503, 6121, 8191, 12241, 15583]) := check (add b65 empty) (by decide +kernel)
  have b67 : Covers (walk [3061, 5503, 6121, 8191, 12241]) := check (add b66 empty) (by decide +kernel)
  have b68 : Covers (walk [3061, 5503, 6121, 8191, 15583]) := check empty (by decide +kernel)
  have b69 : Covers (walk [3061, 5503, 6121, 8191, 16381]) := check empty (by decide +kernel)
  exact check (add b67 (add b68 (add b69 (add b78 (add b84 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : Covers (walk [3061, 6121, 6143, 8191, 8647, 12241, 17293, 24571]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b94 : Covers (walk [3061, 6121, 6143, 8191, 8647, 12241, 17293, 19423, 131071, 524287]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b95 : Covers (walk [3061, 6121, 6143, 8191, 8647]) := by
  have b86 : Covers (walk [3061, 6121, 6143, 8191, 8647, 12241, 15583, 24481]) := check empty (by decide +kernel)
  have b87 : Covers (walk [3061, 6121, 6143, 8191, 8647, 12241, 15583, 24571, 131071, 391711, 524287, 786271]) := check empty (by decide +kernel)
  have b88 : Covers (walk [3061, 6121, 6143, 8191, 8647, 12241, 15583, 24571, 131071, 391711]) := check (add b87 empty) (by decide +kernel)
  have b89 : Covers (walk [3061, 6121, 6143, 8191, 8647, 12241, 15583, 24571, 131071]) := check (add b88 empty) (by decide +kernel)
  have b90 : Covers (walk [3061, 6121, 6143, 8191, 8647, 12241, 15583]) := check (add b86 (add b89 empty)) (by decide +kernel)
  have b91 : Covers (walk [3061, 6121, 6143, 8191, 8647, 12241, 16381, 17293]) := check empty (by decide +kernel)
  have b92 : Covers (walk [3061, 6121, 6143, 8191, 8647, 12241, 16381]) := check (add b91 empty) (by decide +kernel)
  exact check (add b90 (add b92 (add b93 (add b94 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b101 : Covers (walk [3061, 5503, 5843]) := by
  have b96 : Covers (walk [3061, 5503, 5843, 6121, 8191, 12241, 34591]) := check empty (by decide +kernel)
  have b97 : Covers (walk [3061, 5503, 5843, 6121, 8191, 12241, 24481]) := check empty (by decide +kernel)
  have b98 : Covers (walk [3061, 5503, 5843, 6121, 8191, 12241]) := check (add b96 (add b97 empty)) (by decide +kernel)
  have b99 : Covers (walk [3061, 5503, 5843, 6121, 8191, 8647]) := check empty (by decide +kernel)
  have b100 : Covers (walk [3061, 5503, 5843, 6121, 8191, 16381, 19423, 131071]) := check empty (by decide +kernel)
  exact check (add b98 (add b99 (add b100 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b102 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 24571]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b103 : Covers (walk [2063]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b104 : Covers (walk [3061, 5503, 6121, 6143, 8191, 16381]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b105 : Covers (walk [3061, 6121, 7283]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b106 : Covers (walk [5843]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : Covers (walk [6143]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b116 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 262111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b117 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 391711, 783421]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 391711, 524287]) := by
  have b118 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 391711, 524287, 786271]) := check empty (by decide +kernel)
  have b119 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 391711, 524287, 783421]) := check empty (by decide +kernel)
  have b120 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 391711, 524287, 1048447]) := check empty (by decide +kernel)
  exact check (add b118 (add b119 (add b120 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 391711, 770047, 783421]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071]) := by
  have b109 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 524287, 770047, 786271, 1048573, 1397761, 2795521, 89456671]) := check empty (by decide +kernel)
  have b110 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 524287, 770047, 786271, 1048573]) := check (add b109 empty) (by decide +kernel)
  have b111 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 524287, 770047, 786271, 1048447, 1397761, 2795521, 100278271, 357826687, 2147483647]) := check empty (by decide +kernel)
  have b112 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 524287, 770047, 786271, 1048447, 1397761]) := check (add b111 empty) (by decide +kernel)
  have b113 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 524287, 770047]) := check (add b110 (add b112 empty)) (by decide +kernel)
  have b114 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 524287, 786271, 1048447, 1048573, 1397761]) := check empty (by decide +kernel)
  have b115 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 131071, 524287]) := check (add b113 (add b114 empty)) (by decide +kernel)
  exact check (add b115 (add b116 (add b117 (add b121 (add b122 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b132 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24481, 131071]) := by
  have b125 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24481, 131071, 524287, 553471]) := check empty (by decide +kernel)
  have b126 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24481, 131071, 524287, 770047, 1048447, 1397761]) := check empty (by decide +kernel)
  have b127 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24481, 131071, 524287, 770047, 1048447, 1048573, 1397761]) := check empty (by decide +kernel)
  have b128 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24481, 131071, 524287, 770047]) := check (add b126 (add b127 empty)) (by decide +kernel)
  have b129 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24481, 131071, 262111, 524221]) := check empty (by decide +kernel)
  have b130 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24481, 131071, 262111, 524287, 1572607]) := check empty (by decide +kernel)
  have b131 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24481, 131071, 262111, 524287]) := check (add b130 empty) (by decide +kernel)
  exact check (add b125 (add b128 (add b129 (add b131 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b138 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241]) := by
  have b108 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571, 97927]) := check empty (by decide +kernel)
  have b124 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24571]) := check (add b108 (add b123 empty)) (by decide +kernel)
  have b133 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 24481]) := check (add b132 empty) (by decide +kernel)
  have b134 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 19423, 524287, 1048447]) := check empty (by decide +kernel)
  have b135 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 19423]) := check (add b134 empty) (by decide +kernel)
  have b136 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 34591]) := check empty (by decide +kernel)
  have b137 : Covers (walk [3061, 5503, 6121, 6143, 8191, 12241, 55843]) := check empty (by decide +kernel)
  exact check (add b124 (add b133 (add b135 (add b136 (add b137 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b147 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423, 131071, 155383]) := by
  have b143 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423, 131071, 155383, 524287, 770047]) := check empty (by decide +kernel)
  have b144 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423, 131071, 155383, 524287, 783487]) := check empty (by decide +kernel)
  have b145 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423, 131071, 155383, 524287]) := check (add b143 (add b144 empty)) (by decide +kernel)
  have b146 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423, 131071, 155383, 262111, 524287]) := check empty (by decide +kernel)
  exact check (add b145 (add b146 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b148 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423]) := by
  have b139 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423, 94207, 131071, 524287, 1572607]) := check empty (by decide +kernel)
  have b140 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423, 94207, 131071, 524287]) := check (add b139 empty) (by decide +kernel)
  have b141 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423, 94207, 131071]) := check (add b140 empty) (by decide +kernel)
  have b142 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 19423, 94207]) := check (add b141 empty) (by decide +kernel)
  exact check (add b142 (add b147 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b153 : Covers (walk [3061, 5843]) := by
  have b149 : Covers (walk [3061, 5843, 6121, 8191, 8647, 12241, 17293, 23371]) := check empty (by decide +kernel)
  have b150 : Covers (walk [3061, 5843, 6121, 8191, 8647, 12241, 17293]) := check (add b149 empty) (by decide +kernel)
  have b151 : Covers (walk [3061, 5843, 6121, 8191, 8647, 12241, 19423, 23371]) := check empty (by decide +kernel)
  have b152 : Covers (walk [3061, 5843, 6121, 8191, 8647]) := check (add b150 (add b151 empty)) (by decide +kernel)
  exact check (add b152 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b155 : Covers (walk [3061, 6121, 8191]) := by
  have b154 : Covers (walk [3061, 6121, 8191, 8647, 12241, 15583, 16381, 17293, 19423, 24481, 131071, 1994623]) := check empty (by decide +kernel)
  exact check (add b154 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b156 : Covers (walk [3061, 5503, 6143]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b157 : Covers (walk [3061, 5503, 6121, 8647]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b158 : Covers (walk [3061, 5503, 6121, 6143, 8191, 24571]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b159 : Covers (walk [3061, 6121, 6143, 8191, 15823]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b160 : Covers (walk [3061, 6121, 8831]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b161 : Covers (walk [3061, 7283]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b162 : Covers (walk [4127]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b171 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1994623, 4194271]) := by
  have b165 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1994623, 4194271, 33548287]) := check empty (by decide +kernel)
  have b166 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1994623, 4194271, 19886533]) := check empty (by decide +kernel)
  have b167 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1994623, 4194271, 12535807]) := check empty (by decide +kernel)
  have b168 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1994623, 4194271, 33554167, 35422207, 70844413, 100646911, 255311743]) := check empty (by decide +kernel)
  have b169 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1994623, 4194271, 33554167]) := check (add b168 empty) (by decide +kernel)
  have b170 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1994623, 4194271, 25161727, 35422207]) := check empty (by decide +kernel)
  exact check (add b165 (add b166 (add b167 (add b169 (add b170 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b179 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1397761]) := by
  have b174 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1397761, 1572607]) := check empty (by decide +kernel)
  have b175 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1397761, 1994623, 2795521, 12535807]) := check empty (by decide +kernel)
  have b176 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1397761, 1994623, 2795521, 5591041, 67108351, 100646911]) := check empty (by decide +kernel)
  have b177 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1397761, 1994623, 2795521, 5591041]) := check (add b176 empty) (by decide +kernel)
  have b178 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1397761, 1994623, 2795521]) := check (add b175 (add b177 empty)) (by decide +kernel)
  exact check (add b174 (add b178 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b186 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 783487, 1994623]) := by
  have b183 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 783487, 1994623, 255311743, 2147483647]) := check empty (by decide +kernel)
  have b184 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 783487, 1994623, 255311743, 1577046271]) := check empty (by decide +kernel)
  have b185 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 783487, 1994623, 255311743]) := check (add b183 (add b184 empty)) (by decide +kernel)
  exact check (add b185 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b187 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287]) := by
  have b163 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1397761]) := check empty (by decide +kernel)
  have b164 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1994623, 3079627]) := check empty (by decide +kernel)
  have b172 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573, 1994623]) := check (add b164 (add b171 empty)) (by decide +kernel)
  have b173 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1048573]) := check (add b163 (add b172 empty)) (by decide +kernel)
  have b180 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1554733]) := check empty (by decide +kernel)
  have b181 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 1572607]) := check empty (by decide +kernel)
  have b182 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 524287, 770047]) := check empty (by decide +kernel)
  exact check (add b173 (add b179 (add b180 (add b181 (add b182 (add b186 empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b190 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381]) := by
  have b188 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 770047, 1397761]) := check empty (by decide +kernel)
  have b189 : Covers (walk [3061, 5503, 6121, 6143, 8191, 15583, 16381, 131071, 770047]) := check (add b188 empty) (by decide +kernel)
  exact check (add b187 (add b189 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b199 : Covers (walk [2161, 3061, 6121, 8191, 131071, 262111]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b200 : Covers (walk [2161, 3061, 6121]) := by
  have b192 : Covers (walk [2161, 3061, 6121, 12241, 33023]) := check empty (by decide +kernel)
  have b193 : Covers (walk [2161, 3061, 6121, 12241]) := check (add b192 empty) (by decide +kernel)
  have b194 : Covers (walk [2161, 3061, 6121, 15583, 19423, 69151, 155383]) := check empty (by decide +kernel)
  have b195 : Covers (walk [2161, 3061, 6121, 15583, 19423, 69151, 131071, 524287]) := check empty (by decide +kernel)
  have b196 : Covers (walk [2161, 3061, 6121, 15583]) := check (add b194 (add b195 empty)) (by decide +kernel)
  have b197 : Covers (walk [2161, 3061, 6121, 8191, 69151, 524287, 1048447]) := check empty (by decide +kernel)
  have b198 : Covers (walk [2161, 3061, 6121, 8191, 69151]) := check (add b197 empty) (by decide +kernel)
  exact check (add b193 (add b196 (add b198 (add b199 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b206 : Covers (walk [2161]) := by
  have b191 : Covers (walk [2161, 3061, 5843]) := check empty (by decide +kernel)
  have b201 : Covers (walk [2161, 3061, 6143]) := check empty (by decide +kernel)
  have b202 : Covers (walk [2161, 3061, 8191]) := check empty (by decide +kernel)
  have b203 : Covers (walk [2161, 5503, 6143, 8191, 15583, 19423, 48991, 69151, 131071, 524287, 1048447, 1048573]) := check empty (by decide +kernel)
  have b204 : Covers (walk [2161, 5503, 6143, 8191, 15583, 19423, 48991]) := check (add b203 empty) (by decide +kernel)
  have b205 : Covers (walk [2161, 5503, 6143]) := check (add b204 empty) (by decide +kernel)
  exact check (add b191 (add b200 (add b201 (add b202 (add b205 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b210 : Covers (walk [3061, 5503, 6121, 6143, 12241]) := by
  have b207 : Covers (walk [3061, 5503, 6121, 6143, 12241, 15583, 19423, 24571, 131071, 155383, 391711, 524287]) := check empty (by decide +kernel)
  have b208 : Covers (walk [3061, 5503, 6121, 6143, 12241, 15583, 19423, 24571, 131071]) := check (add b207 empty) (by decide +kernel)
  have b209 : Covers (walk [3061, 5503, 6121, 6143, 12241, 15583, 19423, 24571]) := check (add b208 empty) (by decide +kernel)
  exact check (add b209 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b211 : Covers (walk [3061, 6121, 6143, 8647]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b212 : Covers (walk [3061, 5503, 7283]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b213 : Covers (walk [3061, 6121, 6143, 8191, 15583]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b214 : Covers (walk [3061, 5503, 6121, 6143, 8191, 8647]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b215 : Covers (walk [3061, 5503, 6121, 8831]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b216 : Covers (walk [5503]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b217 : Covers (walk [3061, 5503, 6121, 12241]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b218 : Covers (walk [3061, 5503, 8191]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b219 : Covers (walk []) := by
  have b38 : Covers (walk [3061, 5503, 6121, 7283, 8191, 12241]) := check (add b37 empty) (by decide +kernel)
  have b39 : Covers (walk [3061, 5503, 6121, 7283]) := check (add b38 empty) (by decide +kernel)
  have b40 : Covers (walk [2207, 3061, 8191]) := check empty (by decide +kernel)
  have b41 : Covers (walk [2207, 3061, 6121, 12241, 35311]) := check empty (by decide +kernel)
  have b42 : Covers (walk [2207, 3061, 6121, 12241]) := check (add b41 empty) (by decide +kernel)
  have b43 : Covers (walk [2207, 3061, 5503, 8191]) := check empty (by decide +kernel)
  have b44 : Covers (walk [2207]) := check (add b40 (add b42 (add b43 empty))) (by decide +kernel)
  exact check (add b29 (add b39 (add b44 (add b47 (add b48 (add b49 (add b50 (add b51 (add b52 (add b53 (add b54 (add b85 (add b95 (add b101 (add b102 (add b103 (add b104 (add b105 (add b106 (add b107 (add b138 (add b148 (add b153 (add b155 (add b156 (add b157 (add b158 (add b159 (add b160 (add b161 (add b162 (add b190 (add b206 (add b210 (add b211 (add b212 (add b213 (add b214 (add b215 (add b216 (add b217 (add b218 empty)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b219 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383AH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := Window383AH2.solved
