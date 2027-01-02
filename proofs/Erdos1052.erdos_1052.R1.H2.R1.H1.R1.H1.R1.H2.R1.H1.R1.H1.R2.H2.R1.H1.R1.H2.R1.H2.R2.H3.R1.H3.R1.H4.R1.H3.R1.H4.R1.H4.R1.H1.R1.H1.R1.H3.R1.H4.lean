import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/- Continuations of the original 367, 383, 607 prefix. Part 4. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Route607Part4

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (934065914121289728, 583760675444439413, [607, 383, 367, 127, 61, 47, 43], 607, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private def via1048447x0 (tail : List ℕ) := 1213 :: 8191 :: 11743 :: 31231 :: 131071 :: 524287 :: 770047 :: 1048447 :: tail
private def via131071x1 (tail : List ℕ) := 1213 :: 8191 :: 11743 :: 31231 :: 131071 :: tail
private def via131071x2 (tail : List ℕ) := 1213 :: 8191 :: 11743 :: 33023 :: 131071 :: tail
private def via131071x3 (tail : List ℕ) := 1213 :: 8191 :: 16381 :: 18047 :: 131071 :: tail
private def via131071x4 (tail : List ℕ) := 1213 :: 8191 :: 8807 :: 131071 :: tail
private def via20983x5 (tail : List ℕ) := 1213 :: 8191 :: 16381 :: 20983 :: tail
private def via16381x6 (tail : List ℕ) := 1523 :: 6091 :: 8191 :: 16381 :: tail
private def via11743x7 (tail : List ℕ) := 1213 :: 8191 :: 11743 :: tail
private def via8191x8 (tail : List ℕ) := 1213 :: 8191 :: tail

private theorem check (path : List ℕ) {xs : List State} (below : ∀ t ∈ xs, Covers t) :
    type_of% (@No37Window367.of_check (walk path) xs below) :=
  @No37Window367.of_check (walk path) xs below

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : Covers (walk (via11743x7 [31231])) := by
  have b0 := check (via11743x7 [31231, 262111]) empty (by decide +kernel)
  have b1 := check (via131071x1 [524287, 1048447]) empty (by decide +kernel)
  have b2 := check (via131071x1 [524287, 749543]) empty (by decide +kernel)
  have b3 := check (via131071x1 [524287, 576031]) empty (by decide +kernel)
  have b4 := check (via131071x1 [524287, 563663]) empty (by decide +kernel)
  have b5 := check (via131071x1 [524287, 699007, 1048447]) empty (by decide +kernel)
  have b6 := check (via131071x1 [524287, 699007]) (add b5 empty) (by decide +kernel)
  have b7 := check (via131071x1 [524287, 1026667]) empty (by decide +kernel)
  have b8 := check (via1048447x0 [1048573, 6291437, 67108351, 635961343]) empty (by decide +kernel)
  have b9 := check (via1048447x0 [1048573, 6291437]) (add b8 empty) (by decide +kernel)
  have b10 := check (via1048447x0 [1048573]) (add b9 empty) (by decide +kernel)
  have b11 := check (via1048447x0 [1568767, 2096893]) empty (by decide +kernel)
  have b12 := check (via1048447x0 []) (add b10 (add b11 empty)) (by decide +kernel)
  have b13 := check (via131071x1 [524287]) (add b1 (add b2 (add b3 (add b4 (add b6 (add b7 (add b12 empty))))))) (by decide +kernel)
  have b14 := check (via131071x1 [417271, 524287, 1048573]) empty (by decide +kernel)
  have b15 := check (via131071x1 [417271]) (add b14 empty) (by decide +kernel)
  have b16 := check (via131071x1 [262111, 770047]) empty (by decide +kernel)
  have b17 := check (via131071x1 [262111]) (add b16 empty) (by decide +kernel)
  have b18 := check (via131071x1 [308101, 524287, 16777183]) empty (by decide +kernel)
  have b19 := check (via131071x1 [308101, 524287]) (add b18 empty) (by decide +kernel)
  have b20 := check (via131071x1 [308101]) (add b19 empty) (by decide +kernel)
  have b21 := check (via131071x1 [374771]) empty (by decide +kernel)
  have b22 := check (via131071x1 []) (add b13 (add b15 (add b17 (add b20 (add b21 empty))))) (by decide +kernel)
  exact check (via11743x7 [31231]) (add b0 (add b22 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : Covers (walk (via11743x7 [])) := by
  have b24 := check (via11743x7 [116447]) empty (by decide +kernel)
  have b25 := check (via11743x7 [131063]) empty (by decide +kernel)
  have b26 := check (via11743x7 [140177]) empty (by decide +kernel)
  have b27 := check (via11743x7 [33023, 98047]) empty (by decide +kernel)
  have b28 := check (via131071x2 [308101, 524287, 1048447]) empty (by decide +kernel)
  have b29 := check (via131071x2 [308101, 524287, 1048573]) empty (by decide +kernel)
  have b30 := check (via131071x2 [308101]) (add b28 (add b29 empty)) (by decide +kernel)
  have b31 := check (via131071x2 [262111, 524287, 1568767]) empty (by decide +kernel)
  have b32 := check (via131071x2 [262111, 524287]) (add b31 empty) (by decide +kernel)
  have b33 := check (via131071x2 [262111]) (add b32 empty) (by decide +kernel)
  have b34 := check (via131071x2 [499711, 524287, 770047]) empty (by decide +kernel)
  have b35 := check (via131071x2 [499711]) (add b34 empty) (by decide +kernel)
  have b36 := check (via11743x7 [33023]) (add b27 (add b30 (add b33 (add b35 empty)))) (by decide +kernel)
  have b37 := check (via11743x7 [70457, 98047, 131071, 262111]) empty (by decide +kernel)
  have b38 := check (via11743x7 [70457]) (add b37 empty) (by decide +kernel)
  have b39 := check (via11743x7 [36767]) empty (by decide +kernel)
  have b40 := check (via11743x7 [48767]) empty (by decide +kernel)
  have b41 := check (via11743x7 [34403]) empty (by decide +kernel)
  have b42 := check (via11743x7 [24251]) empty (by decide +kernel)
  have b43 := check (via11743x7 [66047]) empty (by decide +kernel)
  have b44 := check (via11743x7 [98047]) empty (by decide +kernel)
  have b45 := check (via11743x7 [131071]) empty (by decide +kernel)
  have b46 := check (via11743x7 [97007]) empty (by decide +kernel)
  have b47 := check (via11743x7 [144383]) empty (by decide +kernel)
  exact check (via11743x7 []) (add b23 (add b24 (add b25 (add b26 (add b36 (add b38 (add b39 (add b40 (add b41 (add b42 (add b43 (add b44 (add b45 (add b46 (add b47 empty))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : Covers (walk (via8191x8 [16381])) := by
  have b49 := check (via8191x8 [16381, 31231]) empty (by decide +kernel)
  have b50 := check (via20983x5 [98047, 131071, 524287, 770047]) empty (by decide +kernel)
  have b51 := check (via20983x5 [98047]) (add b50 empty) (by decide +kernel)
  have b52 := check (via20983x5 [131071, 167863, 372871]) empty (by decide +kernel)
  have b53 := check (via20983x5 [131071, 167863, 308101]) empty (by decide +kernel)
  have b54 := check (via20983x5 [131071]) (add b52 (add b53 empty)) (by decide +kernel)
  have b55 := check (via131071x3 [372871]) empty (by decide +kernel)
  have b56 := check (via131071x3 [499711]) empty (by decide +kernel)
  have b57 := check (via131071x3 [288751, 524287, 4194271]) empty (by decide +kernel)
  have b58 := check (via131071x3 [288751, 524287]) (add b57 empty) (by decide +kernel)
  have b59 := check (via131071x3 [288751]) (add b58 empty) (by decide +kernel)
  have b60 := check (via131071x3 [308101, 524287]) empty (by decide +kernel)
  have b61 := check (via131071x3 []) (add b55 (add b56 (add b59 (add b60 empty)))) (by decide +kernel)
  exact check (via8191x8 [16381]) (add b49 (add b51 (add b54 (add b61 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b87 : Covers (walk (via8191x8 [])) := by
  have b63 := check (via8191x8 [11467, 33023]) empty (by decide +kernel)
  have b64 := check (via8191x8 [11467]) (add b63 empty) (by decide +kernel)
  have b65 := check (via131071x4 [308101, 524287]) empty (by decide +kernel)
  have b66 := check (via131071x4 [308101]) (add b65 empty) (by decide +kernel)
  have b67 := check (via131071x4 [262111, 524287, 699007]) empty (by decide +kernel)
  have b68 := check (via131071x4 [262111, 524287]) (add b67 empty) (by decide +kernel)
  have b69 := check (via131071x4 [262111, 524221, 524287, 1048573]) empty (by decide +kernel)
  have b70 := check (via131071x4 [262111, 524221]) (add b69 empty) (by decide +kernel)
  have b71 := check (via131071x4 [262111, 499711]) empty (by decide +kernel)
  have b72 := check (via131071x4 [262111]) (add b68 (add b70 (add b71 empty))) (by decide +kernel)
  have b73 := check (via131071x4 [183487]) empty (by decide +kernel)
  have b74 := check (via131071x4 []) (add b66 (add b72 (add b73 empty))) (by decide +kernel)
  have b75 := check (via8191x8 [8807]) (add b74 empty) (by decide +kernel)
  have b76 := check (via8191x8 [15493, 16381]) empty (by decide +kernel)
  have b77 := check (via8191x8 [15493]) (add b76 empty) (by decide +kernel)
  have b78 := check (via8191x8 [18047]) empty (by decide +kernel)
  have b79 := check (via8191x8 [15737]) empty (by decide +kernel)
  have b80 := check (via8191x8 [31231]) empty (by decide +kernel)
  have b81 := check (via8191x8 [20983]) empty (by decide +kernel)
  have b82 := check (via8191x8 [24251]) empty (by decide +kernel)
  have b83 := check (via8191x8 [33023]) empty (by decide +kernel)
  have b84 := check (via8191x8 [36767]) empty (by decide +kernel)
  have b85 := check (via8191x8 [34403]) empty (by decide +kernel)
  have b86 := check (via8191x8 [44773]) empty (by decide +kernel)
  exact check (via8191x8 []) (add b48 (add b62 (add b64 (add b75 (add b77 (add b78 (add b79 (add b80 (add b81 (add b82 (add b83 (add b84 (add b85 (add b86 empty)))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
  have b88 := check [1213, 6143] empty (by decide +kernel)
  have b89 := check [1213, 5503, 18047] empty (by decide +kernel)
  have b90 := check [1213, 5503] (add b89 empty) (by decide +kernel)
  have b91 := check [1213, 4127] empty (by decide +kernel)
  have b92 := check [1213, 8807] empty (by decide +kernel)
  have b93 := check [1213, 11743] empty (by decide +kernel)
  have b94 := check [1213, 11467] empty (by decide +kernel)
  have b95 := check [1213, 18047] empty (by decide +kernel)
  have b96 := check [1213, 15737] empty (by decide +kernel)
  have b97 := check [1213, 20983] empty (by decide +kernel)
  have b98 := check [1213, 15493] empty (by decide +kernel)
  have b99 := check [1213] (add b87 (add b88 (add b90 (add b91 (add b92 (add b93 (add b94 (add b95 (add b96 (add b97 (add b98 empty))))))))))) (by decide +kernel)
  have b100 := check [1523, 5503, 6091] empty (by decide +kernel)
  have b101 := check [1523, 5503] (add b100 empty) (by decide +kernel)
  have b102 := check (via16381x6 [19423, 131071, 155383]) empty (by decide +kernel)
  have b103 := check (via16381x6 [19423, 98047, 131071, 524287, 1048573, 4194271]) empty (by decide +kernel)
  have b104 := check (via16381x6 [19423, 98047, 131071]) (add b103 empty) (by decide +kernel)
  have b105 := check (via16381x6 []) (add b102 (add b104 empty)) (by decide +kernel)
  have b106 := check [1523, 6091, 8191, 11743, 31231] empty (by decide +kernel)
  have b107 := check [1523] (add b101 (add b105 (add b106 empty))) (by decide +kernel)
  have b108 := check [1031] empty (by decide +kernel)
  have b109 := check [2297] empty (by decide +kernel)
  have b110 := check [5503] empty (by decide +kernel)
  have b111 := check [2063] empty (by decide +kernel)
  have b112 := check [2927] empty (by decide +kernel)
  have b113 := check [4127] empty (by decide +kernel)
  exact (add b99 (add b107 (add b108 (add b109 (add b110 (add b111 (add b112 (add b113 empty))))))))

end Route607Part4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := Route607Part4.solved
