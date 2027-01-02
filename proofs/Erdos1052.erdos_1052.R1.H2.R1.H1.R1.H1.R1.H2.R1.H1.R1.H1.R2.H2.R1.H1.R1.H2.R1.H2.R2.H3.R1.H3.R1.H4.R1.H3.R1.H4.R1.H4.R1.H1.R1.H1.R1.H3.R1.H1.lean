import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/- Continuations of the original 367, 383, 607 prefix. Part 1. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Route607Part1

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (7876163348307722511581184, 4918237980362218387390409, [5503, 1531, 607, 367, 127, 61, 47], 5503, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private def via67108351x0 (tail : List ℕ) := 8191 :: 11743 :: 48991 :: 131071 :: 499711 :: 524287 :: 770047 :: 1048447 :: 16777183 :: 25083391 :: 63963007 :: 67108351 :: tail
private def via524287x1 (tail : List ℕ) := 8191 :: 11743 :: 48991 :: 131071 :: 499711 :: 524287 :: tail
private def via233083x2 (tail : List ℕ) := 8191 :: 11743 :: 58271 :: 131071 :: 233083 :: tail
private def via131071x3 (tail : List ℕ) := 8191 :: 19423 :: 31231 :: 48991 :: 131071 :: tail
private def via131071x4 (tail : List ℕ) := 8191 :: 11743 :: 48991 :: 131071 :: tail
private def via131071x5 (tail : List ℕ) := 8191 :: 18371 :: 19423 :: 131071 :: tail
private def via48991x6 (tail : List ℕ) := 8191 :: 11743 :: 48991 :: tail
private def via11743x7 (tail : List ℕ) := 8191 :: 11743 :: tail
private def via16381x8 (tail : List ℕ) := 8191 :: 16381 :: tail

private theorem check (path : List ℕ) {xs : List State} (below : ∀ t ∈ xs, Covers t) :
    type_of% (@No37Window367.of_check (walk path) xs below) :=
  @No37Window367.of_check (walk path) xs below

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : Covers (walk (via131071x4 [499711])) := by
  have b0 := check (via524287x1 [1048573]) empty (by decide +kernel)
  have b1 := check (via524287x1 [1048447, 1048573, 4194271, 6291437, 25083391, 33554167, 63963007]) empty (by decide +kernel)
  have b2 := check (via524287x1 [1048447, 1048573, 4194271]) (add b1 empty) (by decide +kernel)
  have b3 := check (via524287x1 [1048447, 1048573]) (add b2 empty) (by decide +kernel)
  have b4 := check (via524287x1 [1048447, 1397761, 2795521, 4194271, 16777183, 25083391, 63963007, 89456671]) empty (by decide +kernel)
  have b5 := check (via524287x1 [1048447, 1397761, 2795521, 4194271, 16777183]) (add b4 empty) (by decide +kernel)
  have b6 := check (via524287x1 [1048447]) (add b3 (add b5 empty)) (by decide +kernel)
  have b7 := check (via524287x1 [770047, 1048573, 9943873, 63963007, 67108351, 127926013]) empty (by decide +kernel)
  have b8 := check (via524287x1 [770047, 1048573]) (add b7 empty) (by decide +kernel)
  have b9 := check (via524287x1 [770047, 1397761]) empty (by decide +kernel)
  have b10 := check (via67108351x0 [127926013, 536866807, 802668511, 16374529663]) empty (by decide +kernel)
  have b11 := check (via67108351x0 [127926013, 536866807, 802668511]) (add b10 empty) (by decide +kernel)
  have b12 := check (via67108351x0 [127926013, 536866807]) (add b11 empty) (by decide +kernel)
  have b13 := check (via67108351x0 [127926013]) (add b12 empty) (by decide +kernel)
  have b14 := check (via67108351x0 []) (add b13 empty) (by decide +kernel)
  have b15 := check (via524287x1 [770047]) (add b8 (add b9 (add b14 empty))) (by decide +kernel)
  have b16 := check (via524287x1 []) (add b0 (add b6 (add b15 empty))) (by decide +kernel)
  exact check (via131071x4 [499711]) (add b16 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : Covers (walk (via131071x4 [])) := by
  have b18 := check (via131071x4 [196583]) empty (by decide +kernel)
  have b19 := check (via131071x4 [183487]) empty (by decide +kernel)
  have b20 := check (via131071x4 [563663]) empty (by decide +kernel)
  have b21 := check (via131071x4 [587891]) empty (by decide +kernel)
  have b22 := check (via131071x4 [786431]) empty (by decide +kernel)
  have b23 := check (via131071x4 [780287]) empty (by decide +kernel)
  have b24 := check (via131071x4 [743711]) empty (by decide +kernel)
  have b25 := check (via131071x4 [524287, 786431]) empty (by decide +kernel)
  have b26 := check (via131071x4 [524287, 563663, 770047, 1048447]) empty (by decide +kernel)
  have b27 := check (via131071x4 [524287, 563663, 770047]) (add b26 empty) (by decide +kernel)
  have b28 := check (via131071x4 [524287, 563663]) (add b27 empty) (by decide +kernel)
  have b29 := check (via131071x4 [524287, 770047, 786431]) empty (by decide +kernel)
  have b30 := check (via131071x4 [524287, 770047, 1048447, 1048573, 1397761]) empty (by decide +kernel)
  have b31 := check (via131071x4 [524287, 770047, 1048447, 1397761, 2096893]) empty (by decide +kernel)
  have b32 := check (via131071x4 [524287, 770047]) (add b29 (add b30 (add b31 empty))) (by decide +kernel)
  have b33 := check (via131071x4 [524287]) (add b25 (add b28 (add b32 empty))) (by decide +kernel)
  have b34 := check (via131071x4 [262111, 524287, 1864703, 25083391, 802668511]) empty (by decide +kernel)
  have b35 := check (via131071x4 [262111, 524287, 1864703]) (add b34 empty) (by decide +kernel)
  have b36 := check (via131071x4 [262111, 524287, 4194271, 7303423]) empty (by decide +kernel)
  have b37 := check (via131071x4 [262111, 524287]) (add b35 (add b36 empty)) (by decide +kernel)
  have b38 := check (via131071x4 [262111, 524221, 1864703]) empty (by decide +kernel)
  have b39 := check (via131071x4 [262111, 524221]) (add b38 empty) (by decide +kernel)
  have b40 := check (via131071x4 [262111]) (add b37 (add b39 empty)) (by decide +kernel)
  have b41 := check (via131071x4 [374783]) empty (by decide +kernel)
  have b42 := check (via131071x4 [342347]) empty (by decide +kernel)
  have b43 := check (via131071x4 [288767]) empty (by decide +kernel)
  have b44 := check (via131071x4 [195071]) empty (by decide +kernel)
  have b45 := check (via131071x4 [222161]) empty (by decide +kernel)
  have b46 := check (via131071x4 [770047]) empty (by decide +kernel)
  exact check (via131071x4 []) (add b17 (add b18 (add b19 (add b20 (add b21 (add b22 (add b23 (add b24 (add b33 (add b40 (add b41 (add b42 (add b43 (add b44 (add b45 (add b46 empty)))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : Covers (walk (via48991x6 [])) := by
  have b48 := check (via48991x6 [288767]) empty (by decide +kernel)
  have b49 := check (via48991x6 [374783]) empty (by decide +kernel)
  have b50 := check (via48991x6 [342347]) empty (by decide +kernel)
  have b51 := check (via48991x6 [183487]) empty (by decide +kernel)
  have b52 := check (via48991x6 [144383]) empty (by decide +kernel)
  have b53 := check (via48991x6 [262111]) empty (by decide +kernel)
  have b54 := check (via48991x6 [132071]) empty (by decide +kernel)
  have b55 := check (via48991x6 [195071]) empty (by decide +kernel)
  have b56 := check (via48991x6 [222161]) empty (by decide +kernel)
  have b57 := check (via48991x6 [499711]) empty (by decide +kernel)
  have b58 := check (via48991x6 [524287]) empty (by decide +kernel)
  have b59 := check (via48991x6 [196583]) empty (by decide +kernel)
  exact check (via48991x6 []) (add b47 (add b48 (add b49 (add b50 (add b51 (add b52 (add b53 (add b54 (add b55 (add b56 (add b57 (add b58 (add b59 empty))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b81 : Covers (walk (via11743x7 [])) := by
  have b61 := check (via11743x7 [195967]) empty (by decide +kernel)
  have b62 := check (via233083x2 [499711]) empty (by decide +kernel)
  have b63 := check (via233083x2 [524287, 770047, 1048447, 1048573, 7995391, 67108351, 255852511, 511705021, 536866807]) empty (by decide +kernel)
  have b64 := check (via233083x2 [524287, 770047, 1048447]) (add b63 empty) (by decide +kernel)
  have b65 := check (via233083x2 []) (add b62 (add b64 empty)) (by decide +kernel)
  have b66 := check (via11743x7 [58271]) (add b65 empty) (by decide +kernel)
  have b67 := check (via11743x7 [70457, 131071, 183487, 366973]) empty (by decide +kernel)
  have b68 := check (via11743x7 [70457, 131071, 183487]) (add b67 empty) (by decide +kernel)
  have b69 := check (via11743x7 [70457, 131071, 262111]) empty (by decide +kernel)
  have b70 := check (via11743x7 [70457, 131071, 195967, 499711]) empty (by decide +kernel)
  have b71 := check (via11743x7 [70457]) (add b68 (add b69 (add b70 empty))) (by decide +kernel)
  have b72 := check (via11743x7 [48767, 131071, 262111]) empty (by decide +kernel)
  have b73 := check (via11743x7 [48767]) (add b72 empty) (by decide +kernel)
  have b74 := check (via11743x7 [31231]) empty (by decide +kernel)
  have b75 := check (via11743x7 [131071]) empty (by decide +kernel)
  have b76 := check (via11743x7 [34403]) empty (by decide +kernel)
  have b77 := check (via11743x7 [183487]) empty (by decide +kernel)
  have b78 := check (via11743x7 [144383]) empty (by decide +kernel)
  have b79 := check (via11743x7 [195071]) empty (by decide +kernel)
  have b80 := check (via11743x7 [132071]) empty (by decide +kernel)
  exact check (via11743x7 []) (add b60 (add b61 (add b66 (add b71 (add b73 (add b74 (add b75 (add b76 (add b77 (add b78 (add b79 (add b80 empty)))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : Covers (walk [8191, 19423]) := by
  have b82 := check (via131071x3 [262111, 524221]) empty (by decide +kernel)
  have b83 := check (via131071x3 [262111]) (add b82 empty) (by decide +kernel)
  have b84 := check (via131071x3 [155383, 1048447, 2096893, 22923553]) empty (by decide +kernel)
  have b85 := check (via131071x3 [155383]) (add b84 empty) (by decide +kernel)
  have b86 := check (via131071x3 [196583]) empty (by decide +kernel)
  have b87 := check (via131071x3 [372871]) empty (by decide +kernel)
  have b88 := check (via131071x3 []) (add b83 (add b85 (add b86 (add b87 empty)))) (by decide +kernel)
  have b89 := check [8191, 19423, 31231, 48991, 155383] empty (by decide +kernel)
  have b90 := check [8191, 19423, 31231] (add b88 (add b89 empty)) (by decide +kernel)
  have b91 := check [8191, 19423, 44773] empty (by decide +kernel)
  exact check [8191, 19423] (add b90 (add b91 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : Covers (walk [8191]) := by
  have b93 := check (via131071x5 [372871]) empty (by decide +kernel)
  have b94 := check (via131071x5 [524287]) empty (by decide +kernel)
  have b95 := check (via131071x5 []) (add b93 (add b94 empty)) (by decide +kernel)
  have b96 := check [8191, 18371] (add b95 empty) (by decide +kernel)
  have b97 := check [8191, 8807, 499711] empty (by decide +kernel)
  have b98 := check [8191, 8807] (add b97 empty) (by decide +kernel)
  have b99 := check [8191, 15493] empty (by decide +kernel)
  have b100 := check [8191, 31231] empty (by decide +kernel)
  have b101 := check [8191, 44773] empty (by decide +kernel)
  have b102 := check [8191, 48767] empty (by decide +kernel)
  have b103 := check [8191, 34403] empty (by decide +kernel)
  have b104 := check (via16381x8 [19423, 372871]) empty (by decide +kernel)
  have b105 := check (via16381x8 [19423, 155383]) empty (by decide +kernel)
  have b106 := check (via16381x8 [19423, 144383]) empty (by decide +kernel)
  have b107 := check (via16381x8 [19423]) (add b104 (add b105 (add b106 empty))) (by decide +kernel)
  have b108 := check (via16381x8 [18047]) empty (by decide +kernel)
  have b109 := check (via16381x8 [31231, 48991, 372871]) empty (by decide +kernel)
  have b110 := check (via16381x8 [31231]) (add b109 empty) (by decide +kernel)
  have b111 := check (via16381x8 [44773]) empty (by decide +kernel)
  have b112 := check (via16381x8 [18371]) empty (by decide +kernel)
  have b113 := check (via16381x8 []) (add b107 (add b108 (add b110 (add b111 (add b112 empty))))) (by decide +kernel)
  have b114 := check [8191, 11467, 48991, 131071, 524287, 1048447] empty (by decide +kernel)
  have b115 := check [8191, 11467, 48991, 131071, 524287] (add b114 empty) (by decide +kernel)
  have b116 := check [8191, 11467, 48991] (add b115 empty) (by decide +kernel)
  have b117 := check [8191, 11467] (add b116 empty) (by decide +kernel)
  have b118 := check [8191, 18047, 19423, 131071, 499711] empty (by decide +kernel)
  have b119 := check [8191, 18047, 19423, 131071] (add b118 empty) (by decide +kernel)
  have b120 := check [8191, 18047] (add b119 empty) (by decide +kernel)
  exact check [8191] (add b81 (add b92 (add b96 (add b98 (add b99 (add b100 (add b101 (add b102 (add b103 (add b113 (add b117 (add b120 empty)))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  have b122 := check [6143] empty (by decide +kernel)
  have b123 := check [11467] empty (by decide +kernel)
  have b124 := check [7283] empty (by decide +kernel)
  have b125 := check [15493] empty (by decide +kernel)
  have b126 := check [18047] empty (by decide +kernel)
  have b127 := check [18371] empty (by decide +kernel)
  have b128 := check [11743] empty (by decide +kernel)
  have b129 := check [8807] empty (by decide +kernel)
  have b130 := check [] (add b121 (add b122 (add b123 (add b124 (add b125 (add b126 (add b127 (add b128 (add b129 empty))))))))) (by decide +kernel)
  exact b130

end Route607Part1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := Route607Part1.solved
