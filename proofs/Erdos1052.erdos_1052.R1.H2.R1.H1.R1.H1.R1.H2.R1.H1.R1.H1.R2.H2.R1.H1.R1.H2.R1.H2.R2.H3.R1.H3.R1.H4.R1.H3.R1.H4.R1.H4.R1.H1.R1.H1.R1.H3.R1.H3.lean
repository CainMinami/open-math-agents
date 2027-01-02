import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/- Continuations of the original 367, 383, 607 prefix. Part 3. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Route607Part3

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1430988980433815863296, 893737594105436741303, [1531, 607, 367, 127, 61, 47, 43], 1531, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private def via63963007x0 (tail : List ℕ) := 6143 :: 8191 :: 11743 :: 24571 :: 131071 :: 499711 :: 524287 :: 1048447 :: 16777183 :: 63963007 :: tail
private def via7995391x1 (tail : List ℕ) := 6143 :: 8191 :: 11743 :: 24571 :: 131071 :: 524287 :: 770047 :: 786271 :: 4194271 :: 7995391 :: tail
private def via2096893x2 (tail : List ℕ) := 6143 :: 8191 :: 11743 :: 24571 :: 131071 :: 524287 :: 786271 :: 1048447 :: 2096893 :: tail
private def via155383x3 (tail : List ℕ) := 6143 :: 8191 :: 19423 :: 24571 :: 48991 :: 131071 :: 155383 :: tail
private def via524287x4 (tail : List ℕ) := 6143 :: 8191 :: 11743 :: 24571 :: 131071 :: 524287 :: tail
private def via131071x5 (tail : List ℕ) := 6143 :: 8191 :: 16381 :: 24571 :: 48991 :: 131071 :: tail
private def via131071x6 (tail : List ℕ) := 6143 :: 8191 :: 19423 :: 24571 :: 31231 :: 131071 :: tail
private def via131071x7 (tail : List ℕ) := 6143 :: 8191 :: 11743 :: 24571 :: 131071 :: tail
private def via524287x8 (tail : List ℕ) := 3061 :: 11743 :: 131071 :: 524287 :: tail
private def via24571x9 (tail : List ℕ) := 6143 :: 8191 :: 11743 :: 24571 :: tail
private def via11743x10 (tail : List ℕ) := 6143 :: 8191 :: 11743 :: tail
private def via16381x11 (tail : List ℕ) := 6143 :: 8191 :: 16381 :: tail
private def via8191x12 (tail : List ℕ) := 6143 :: 8191 :: tail

private theorem check (path : List ℕ) {xs : List State} (below : ∀ t ∈ xs, Covers t) :
    type_of% (@No37Window367.of_check (walk path) xs below) :=
  @No37Window367.of_check (walk path) xs below

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : Covers (walk (via524287x4 [])) := by
  have b0 := check (via524287x4 [1048447]) empty (by decide +kernel)
  have b1 := check (via524287x4 [770047, 786271, 3135487, 7995391, 67108351]) empty (by decide +kernel)
  have b2 := check (via524287x4 [770047, 786271, 3135487, 7995391]) (add b1 empty) (by decide +kernel)
  have b3 := check (via7995391x1 [16777183, 33554167, 143828263]) empty (by decide +kernel)
  have b4 := check (via7995391x1 [16777183, 33554167, 134825983]) empty (by decide +kernel)
  have b5 := check (via7995391x1 [16777183]) (add b3 (add b4 empty)) (by decide +kernel)
  have b6 := check (via7995391x1 []) (add b5 empty) (by decide +kernel)
  have b7 := check (via524287x4 [770047, 786271]) (add b2 (add b6 empty)) (by decide +kernel)
  have b8 := check (via524287x4 [770047, 1048447, 3135487, 4194271, 7995391, 15990781]) empty (by decide +kernel)
  have b9 := check (via524287x4 [770047, 1048447, 3135487]) (add b8 empty) (by decide +kernel)
  have b10 := check (via524287x4 [770047, 1048447, 2096893, 4194271]) empty (by decide +kernel)
  have b11 := check (via524287x4 [770047, 1048573, 3135487, 4194271]) empty (by decide +kernel)
  have b12 := check (via524287x4 [770047]) (add b7 (add b9 (add b10 (add b11 empty)))) (by decide +kernel)
  have b13 := check (via524287x4 [786271, 1048447, 3135487]) empty (by decide +kernel)
  have b14 := check (via2096893x2 [4194271, 16777183, 33554167, 157878271]) empty (by decide +kernel)
  have b15 := check (via2096893x2 [4194271, 16777183]) (add b14 empty) (by decide +kernel)
  have b16 := check (via2096893x2 [4194271]) (add b15 empty) (by decide +kernel)
  have b17 := check (via2096893x2 [3135487, 100335583]) empty (by decide +kernel)
  have b18 := check (via2096893x2 [3135487]) (add b17 empty) (by decide +kernel)
  have b19 := check (via2096893x2 []) (add b16 (add b18 empty)) (by decide +kernel)
  have b20 := check (via524287x4 [786271, 1048447]) (add b13 (add b19 empty)) (by decide +kernel)
  have b21 := check (via524287x4 [786271, 1048573, 3135487]) empty (by decide +kernel)
  have b22 := check (via524287x4 [786271]) (add b20 (add b21 empty)) (by decide +kernel)
  have b23 := check (via524287x4 [699007, 1048447]) empty (by decide +kernel)
  have b24 := check (via524287x4 [699007, 786271]) empty (by decide +kernel)
  have b25 := check (via524287x4 [699007]) (add b23 (add b24 empty)) (by decide +kernel)
  exact check (via524287x4 []) (add b0 (add b12 (add b22 (add b25 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : Covers (walk (via24571x9 [])) := by
  have b27 := check (via131071x7 [1026667]) empty (by decide +kernel)
  have b28 := check (via131071x7 [499711, 786271]) empty (by decide +kernel)
  have b29 := check (via131071x7 [499711, 770047]) empty (by decide +kernel)
  have b30 := check (via63963007x0 [143828263]) empty (by decide +kernel)
  have b31 := check (via63963007x0 [157878271, 1577046271]) empty (by decide +kernel)
  have b32 := check (via63963007x0 []) (add b30 (add b31 empty)) (by decide +kernel)
  have b33 := check (via131071x7 [499711, 524287, 1048447]) (add b32 empty) (by decide +kernel)
  have b34 := check (via131071x7 [499711]) (add b28 (add b29 (add b33 empty))) (by decide +kernel)
  have b35 := check (via131071x7 [208807]) empty (by decide +kernel)
  have b36 := check (via131071x7 [335743]) empty (by decide +kernel)
  have b37 := check (via131071x7 [262111]) empty (by decide +kernel)
  have b38 := check (via131071x7 [770047]) empty (by decide +kernel)
  have b39 := check (via131071x7 [699007]) empty (by decide +kernel)
  have b40 := check (via131071x7 [786271]) empty (by decide +kernel)
  have b41 := check (via131071x7 [493123]) empty (by decide +kernel)
  have b42 := check (via131071x7 []) (add b26 (add b27 (add b34 (add b35 (add b36 (add b37 (add b38 (add b39 (add b40 (add b41 empty)))))))))) (by decide +kernel)
  have b43 := check (via24571x9 [195967, 499711]) empty (by decide +kernel)
  have b44 := check (via24571x9 [195967]) (add b43 empty) (by decide +kernel)
  have b45 := check (via24571x9 [183487]) empty (by decide +kernel)
  have b46 := check (via24571x9 [208807]) empty (by decide +kernel)
  have b47 := check (via24571x9 [262111]) empty (by decide +kernel)
  have b48 := check (via24571x9 [499711]) empty (by decide +kernel)
  have b49 := check (via24571x9 [335743]) empty (by decide +kernel)
  have b50 := check (via24571x9 [493123]) empty (by decide +kernel)
  exact check (via24571x9 []) (add b42 (add b44 (add b45 (add b46 (add b47 (add b48 (add b49 (add b50 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : Covers (walk (via16381x11 [])) := by
  have b61 := check (via16381x11 [24571, 52201, 131071, 372871]) empty (by decide +kernel)
  have b62 := check (via16381x11 [24571, 52201]) (add b61 empty) (by decide +kernel)
  have b63 := check (via131071x5 [183487]) empty (by decide +kernel)
  have b64 := check (via131071x5 [372871, 524287, 745741, 786271, 1048573, 4194271, 7995391, 23863711]) empty (by decide +kernel)
  have b65 := check (via131071x5 [372871, 524287, 745741, 786271, 1048573]) (add b64 empty) (by decide +kernel)
  have b66 := check (via131071x5 [372871, 524287]) (add b65 empty) (by decide +kernel)
  have b67 := check (via131071x5 [372871]) (add b66 empty) (by decide +kernel)
  have b68 := check (via16381x11 [24571, 48991]) (add b63 (add b67 empty)) (by decide +kernel)
  have b69 := check (via16381x11 [24571]) (add b62 (add b68 empty)) (by decide +kernel)
  have b70 := check (via16381x11 [19423, 131071, 155383, 183487]) empty (by decide +kernel)
  have b71 := check (via16381x11 [19423, 131071, 155383, 195967, 499711]) empty (by decide +kernel)
  have b72 := check (via16381x11 [19423, 131071, 155383, 195967, 372871, 524287]) empty (by decide +kernel)
  have b73 := check (via16381x11 [19423, 131071]) (add b70 (add b71 (add b72 empty))) (by decide +kernel)
  have b74 := check (via16381x11 [19423, 48991, 499711]) empty (by decide +kernel)
  have b75 := check (via16381x11 [19423, 48991]) (add b74 empty) (by decide +kernel)
  exact check (via16381x11 []) (add b69 (add b73 (add b75 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : Covers (walk (via8191x12 [])) := by
  have b52 := check (via11743x10 [48991, 52201, 131071, 524287]) empty (by decide +kernel)
  have b53 := check (via11743x10 [48991, 52201, 131071, 262111, 524221]) empty (by decide +kernel)
  have b54 := check (via11743x10 [48991, 52201, 131071, 262111, 524287, 4194271]) empty (by decide +kernel)
  have b55 := check (via11743x10 [48991]) (add b52 (add b53 (add b54 empty))) (by decide +kernel)
  have b56 := check (via11743x10 [19423]) empty (by decide +kernel)
  have b57 := check (via11743x10 [31231]) empty (by decide +kernel)
  have b58 := check (via11743x10 [20983]) empty (by decide +kernel)
  have b59 := check (via11743x10 [52201]) empty (by decide +kernel)
  have b60 := check (via11743x10 []) (add b51 (add b55 (add b56 (add b57 (add b58 (add b59 empty)))))) (by decide +kernel)
  have b77 := check (via8191x12 [19423, 20983]) empty (by decide +kernel)
  have b78 := check (via8191x12 [19423, 24571, 44773]) empty (by decide +kernel)
  have b79 := check (via131071x6 [372871]) empty (by decide +kernel)
  have b80 := check (via131071x6 [524287]) empty (by decide +kernel)
  have b81 := check (via131071x6 [195967]) empty (by decide +kernel)
  have b82 := check (via131071x6 []) (add b79 (add b80 (add b81 empty))) (by decide +kernel)
  have b83 := check (via8191x12 [19423, 24571, 31231]) (add b82 empty) (by decide +kernel)
  have b84 := check (via155383x3 [262111, 499711]) empty (by decide +kernel)
  have b85 := check (via155383x3 [262111, 524221]) empty (by decide +kernel)
  have b86 := check (via155383x3 [262111]) (add b84 (add b85 empty)) (by decide +kernel)
  have b87 := check (via155383x3 []) (add b86 empty) (by decide +kernel)
  have b88 := check (via8191x12 [19423]) (add b77 (add b78 (add b83 (add b87 empty)))) (by decide +kernel)
  have b89 := check (via8191x12 [15493, 16381]) empty (by decide +kernel)
  have b90 := check (via8191x12 [15493, 19423, 131071, 155383]) empty (by decide +kernel)
  have b91 := check (via8191x12 [15493, 24571, 48991, 131071, 524287, 786271]) empty (by decide +kernel)
  have b92 := check (via8191x12 [15493, 24571, 48991]) (add b91 empty) (by decide +kernel)
  have b93 := check (via8191x12 [15493]) (add b89 (add b90 (add b92 empty))) (by decide +kernel)
  have b94 := check (via8191x12 [11467]) empty (by decide +kernel)
  have b95 := check (via8191x12 [20983]) empty (by decide +kernel)
  have b96 := check (via8191x12 [24571]) empty (by decide +kernel)
  exact check (via8191x12 []) (add b60 (add b76 (add b88 (add b93 (add b94 (add b95 (add b96 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  have b98 := check [6143, 11743] empty (by decide +kernel)
  have b99 := check [6143, 11467] empty (by decide +kernel)
  have b100 := check [6143, 15493] empty (by decide +kernel)
  have b101 := check [6143] (add b97 (add b98 (add b99 (add b100 empty)))) (by decide +kernel)
  have b102 := check (via524287x8 [770047]) empty (by decide +kernel)
  have b103 := check (via524287x8 [1048573, 1864703]) empty (by decide +kernel)
  have b104 := check (via524287x8 [1048573]) (add b103 empty) (by decide +kernel)
  have b105 := check (via524287x8 [699007]) empty (by decide +kernel)
  have b106 := check (via524287x8 [563663]) empty (by decide +kernel)
  have b107 := check (via524287x8 []) (add b102 (add b104 (add b105 (add b106 empty)))) (by decide +kernel)
  have b108 := check [3061, 11743] (add b107 empty) (by decide +kernel)
  have b109 := check [3061, 19423, 31231] empty (by decide +kernel)
  have b110 := check [3061] (add b108 (add b109 empty)) (by decide +kernel)
  have b111 := check [2927] empty (by decide +kernel)
  have b112 := check [8191, 11743, 15493, 16381, 19423] empty (by decide +kernel)
  have b113 := check [8191, 11743] (add b112 empty) (by decide +kernel)
  have b114 := check [8191, 8807, 16381] empty (by decide +kernel)
  have b115 := check [8191, 8807] (add b114 empty) (by decide +kernel)
  have b116 := check [8191, 11467, 11743, 16381, 19423, 131071, 155383] empty (by decide +kernel)
  have b117 := check [8191] (add b113 (add b115 (add b116 empty))) (by decide +kernel)
  have b118 := check [7283, 8191, 11743] empty (by decide +kernel)
  have b119 := check [7283] (add b118 empty) (by decide +kernel)
  have b120 := check [4127] empty (by decide +kernel)
  have b121 := check [11743] empty (by decide +kernel)
  have b122 := check [8807] empty (by decide +kernel)
  have b123 := check [11467] empty (by decide +kernel)
  have b124 := check [15493] empty (by decide +kernel)
  exact (add b101 (add b110 (add b111 (add b117 (add b119 (add b120 (add b121 (add b122 (add b123 (add b124 empty))))))))))

end Route607Part3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := Route607Part3.solved
