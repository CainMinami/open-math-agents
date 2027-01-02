import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/- Continuations of the original 367, 383, 607 prefix. Part 2. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Route607Part2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1823296664364757549056, 1138917077792101294763, [1951, 607, 383, 367, 127, 47, 43], 1951, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private def via100646911x0 (tail : List ℕ) := 5503 :: 6143 :: 8191 :: 11743 :: 131071 :: 524287 :: 770047 :: 1048447 :: 4194271 :: 16777183 :: 100646911 :: tail
private def via536866807x1 (tail : List ℕ) := 5503 :: 6143 :: 8191 :: 11743 :: 131071 :: 524287 :: 1048447 :: 1048573 :: 1572607 :: 67108351 :: 536866807 :: tail
private def via4194271x2 (tail : List ℕ) := 5503 :: 6143 :: 8191 :: 11743 :: 131071 :: 524287 :: 770047 :: 1048447 :: 4194271 :: tail
private def via4194271x3 (tail : List ℕ) := 5503 :: 6143 :: 8191 :: 11743 :: 131071 :: 524287 :: 770047 :: 1048573 :: 4194271 :: tail
private def via1568767x4 (tail : List ℕ) := 5503 :: 6143 :: 8191 :: 11743 :: 131071 :: 524287 :: 1048447 :: 1048573 :: 1568767 :: tail
private def via770047x5 (tail : List ℕ) := 5503 :: 6143 :: 8191 :: 11743 :: 131071 :: 524287 :: 770047 :: tail
private def via1048447x6 (tail : List ℕ) := 5503 :: 6143 :: 8191 :: 11743 :: 131071 :: 524287 :: 1048447 :: tail
private def via131071x7 (tail : List ℕ) := 5503 :: 6143 :: 8191 :: 11743 :: 131071 :: tail
private def via8191x8 (tail : List ℕ) := 5503 :: 6143 :: 8191 :: tail

private theorem check (path : List ℕ) {xs : List State} (below : ∀ t ∈ xs, Covers t) :
    type_of% (@No37Window367.of_check (walk path) xs below) :=
  @No37Window367.of_check (walk path) xs below

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : Covers (walk (via770047x5 [1048447])) := by
  have b0 := check (via100646911x0 [2147483647, 12882804607, 98507423743]) empty (by decide +kernel)
  have b1 := check (via100646911x0 [2147483647, 12882804607, 100931600383, 137422045183]) empty (by decide +kernel)
  have b2 := check (via100646911x0 [2147483647, 12882804607]) (add b0 (add b1 empty)) (by decide +kernel)
  have b3 := check (via100646911x0 [2147483647]) (add b2 empty) (by decide +kernel)
  have b4 := check (via100646911x0 [4091543551, 4261412863]) empty (by decide +kernel)
  have b5 := check (via100646911x0 [4091543551]) (add b4 empty) (by decide +kernel)
  have b6 := check (via100646911x0 [2885156863, 12882804607]) empty (by decide +kernel)
  have b7 := check (via100646911x0 [2885156863, 8588877823]) empty (by decide +kernel)
  have b8 := check (via100646911x0 [2885156863]) (add b6 (add b7 empty)) (by decide +kernel)
  have b9 := check (via4194271x2 [16777183]) (add b3 (add b5 (add b8 empty))) (by decide +kernel)
  have b10 := check (via4194271x2 [25100287, 50200573, 100646911, 4091543551]) empty (by decide +kernel)
  have b11 := check (via4194271x2 [25100287, 50200573, 100646911, 2885156863]) empty (by decide +kernel)
  have b12 := check (via4194271x2 [25100287, 50200573, 100646911, 4261412863]) empty (by decide +kernel)
  have b13 := check (via4194271x2 [25100287, 50200573]) (add b10 (add b11 (add b12 empty))) (by decide +kernel)
  have b14 := check (via4194271x2 [25100287, 33554167, 2885156863]) empty (by decide +kernel)
  have b15 := check (via4194271x2 [25100287]) (add b13 (add b14 empty)) (by decide +kernel)
  have b16 := check (via4194271x2 [33554167]) empty (by decide +kernel)
  have b17 := check (via4194271x2 [25161727, 33554167, 2147483647]) empty (by decide +kernel)
  have b18 := check (via4194271x2 [25161727, 33554167]) (add b17 empty) (by decide +kernel)
  have b19 := check (via4194271x2 []) (add b9 (add b15 (add b16 (add b18 empty)))) (by decide +kernel)
  exact check (via770047x5 [1048447]) (add b19 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : Covers (walk (via1048447x6 [])) := by
  have b38 := check (via1048447x6 [1397761, 2795521]) empty (by decide +kernel)
  have b39 := check (via1048447x6 [1397761, 2096893, 2795521]) empty (by decide +kernel)
  have b40 := check (via1048447x6 [1397761]) (add b38 (add b39 empty)) (by decide +kernel)
  have b41 := check (via1568767x4 [100646911, 255721471, 511442941]) empty (by decide +kernel)
  have b42 := check (via1568767x4 [100646911, 255721471]) (add b41 empty) (by decide +kernel)
  have b43 := check (via1568767x4 [100646911, 228096031]) empty (by decide +kernel)
  have b44 := check (via1568767x4 [100646911]) (add b42 (add b43 empty)) (by decide +kernel)
  have b45 := check (via1568767x4 [67108351, 2147477503]) empty (by decide +kernel)
  have b46 := check (via1568767x4 [67108351, 2147483647, 2885156863]) empty (by decide +kernel)
  have b47 := check (via1568767x4 []) (add b44 (add b45 (add b46 empty))) (by decide +kernel)
  have b48 := check (via536866807x1 [2147477503, 2885156863]) empty (by decide +kernel)
  have b49 := check (via536866807x1 [2147477503]) (add b48 empty) (by decide +kernel)
  have b50 := check (via536866807x1 [2147483647, 2885156863, 98507423743]) empty (by decide +kernel)
  have b51 := check (via536866807x1 [2147483647, 2885156863]) (add b50 empty) (by decide +kernel)
  have b52 := check (via536866807x1 [2147483647, 4091543551]) empty (by decide +kernel)
  have b53 := check (via536866807x1 [2147483647]) (add b51 (add b52 empty)) (by decide +kernel)
  have b54 := check (via536866807x1 []) (add b49 (add b53 empty)) (by decide +kernel)
  have b55 := check (via1048447x6 [1048573, 1572607, 67108351, 763576831]) empty (by decide +kernel)
  have b56 := check (via1048447x6 [1048573, 1572607, 67108351]) (add b54 (add b55 empty)) (by decide +kernel)
  have b57 := check (via1048447x6 [1048573]) (add b47 (add b56 empty)) (by decide +kernel)
  have b58 := check (via1048447x6 [1568767, 1572607, 4194271, 16777183, 33554167, 255721471]) empty (by decide +kernel)
  exact check (via1048447x6 []) (add b40 (add b57 (add b58 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : Covers (walk (via131071x7 [])) := by
  have b21 := check (via770047x5 [1048573, 3995647]) empty (by decide +kernel)
  have b22 := check (via4194271x3 [25100287, 50200573, 100646911, 2885156863]) empty (by decide +kernel)
  have b23 := check (via4194271x3 [25100287, 50200573, 100646911, 2147483647]) empty (by decide +kernel)
  have b24 := check (via4194271x3 [25100287, 50200573]) (add b22 (add b23 empty)) (by decide +kernel)
  have b25 := check (via4194271x3 [25100287, 33554167, 2147483647]) empty (by decide +kernel)
  have b26 := check (via4194271x3 [25100287]) (add b24 (add b25 empty)) (by decide +kernel)
  have b27 := check (via4194271x3 [33554167]) empty (by decide +kernel)
  have b28 := check (via4194271x3 [25161727, 33554167, 2885156863]) empty (by decide +kernel)
  have b29 := check (via4194271x3 [25161727, 33554167, 2147483647]) empty (by decide +kernel)
  have b30 := check (via4194271x3 [25161727, 33554167]) (add b28 (add b29 empty)) (by decide +kernel)
  have b31 := check (via770047x5 [1048573]) (add b21 (add b26 (add b27 (add b30 empty)))) (by decide +kernel)
  have b32 := check (via770047x5 [1397761, 2795521, 5591041, 100646911, 4091543551]) empty (by decide +kernel)
  have b33 := check (via770047x5 [1397761]) (add b32 empty) (by decide +kernel)
  have b34 := check (via770047x5 [1568767]) empty (by decide +kernel)
  have b35 := check (via770047x5 [1572607]) empty (by decide +kernel)
  have b36 := check (via770047x5 [3120643]) empty (by decide +kernel)
  have b37 := check (via770047x5 []) (add b20 (add b31 (add b33 (add b34 (add b35 (add b36 empty)))))) (by decide +kernel)
  have b60 := check (via131071x7 [524287, 1048573, 1397761, 2795521]) empty (by decide +kernel)
  have b61 := check (via131071x7 [524287, 1048573, 1397761, 1572607]) empty (by decide +kernel)
  have b62 := check (via131071x7 [524287, 1048573]) (add b60 (add b61 empty)) (by decide +kernel)
  have b63 := check (via131071x7 [524287, 1397761]) empty (by decide +kernel)
  have b64 := check (via131071x7 [524287, 576031]) empty (by decide +kernel)
  have b65 := check (via131071x7 [524287]) (add b37 (add b59 (add b62 (add b63 (add b64 empty))))) (by decide +kernel)
  have b66 := check (via131071x7 [262111, 1568767]) empty (by decide +kernel)
  have b67 := check (via131071x7 [262111, 1572607, 67108351, 536866807]) empty (by decide +kernel)
  have b68 := check (via131071x7 [262111]) (add b66 (add b67 empty)) (by decide +kernel)
  have b69 := check (via131071x7 [366787]) empty (by decide +kernel)
  have b70 := check (via131071x7 [770047]) empty (by decide +kernel)
  have b71 := check (via131071x7 [249727]) empty (by decide +kernel)
  have b72 := check (via131071x7 [576031]) empty (by decide +kernel)
  have b73 := check (via131071x7 [1048447]) empty (by decide +kernel)
  exact check (via131071x7 []) (add b65 (add b68 (add b69 (add b70 (add b71 (add b72 (add b73 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  have b75 := check (via8191x8 [11743, 249727]) empty (by decide +kernel)
  have b76 := check (via8191x8 [11743, 366787]) empty (by decide +kernel)
  have b77 := check (via8191x8 [11743, 98047]) empty (by decide +kernel)
  have b78 := check (via8191x8 [11743, 262111]) empty (by decide +kernel)
  have b79 := check (via8191x8 [11743]) (add b74 (add b75 (add b76 (add b77 (add b78 empty))))) (by decide +kernel)
  have b80 := check (via8191x8 [19423, 24571, 524287]) empty (by decide +kernel)
  have b81 := check (via8191x8 [19423]) (add b80 empty) (by decide +kernel)
  have b82 := check (via8191x8 [15607]) empty (by decide +kernel)
  have b83 := check (via8191x8 [16381]) empty (by decide +kernel)
  have b84 := check (via8191x8 []) (add b79 (add b81 (add b82 (add b83 empty)))) (by decide +kernel)
  have b85 := check [5503, 6143, 11743] empty (by decide +kernel)
  have b86 := check [5503, 6143, 15607] empty (by decide +kernel)
  have b87 := check [5503, 6143] (add b84 (add b85 (add b86 empty))) (by decide +kernel)
  have b88 := check [5503, 8191, 8807, 15607] empty (by decide +kernel)
  have b89 := check [5503, 8191] (add b88 empty) (by decide +kernel)
  have b90 := check [5503, 7283] empty (by decide +kernel)
  have b91 := check [5503, 11743] empty (by decide +kernel)
  have b92 := check [5503, 8807] empty (by decide +kernel)
  have b93 := check [5503] (add b87 (add b89 (add b90 (add b91 (add b92 empty))))) (by decide +kernel)
  have b94 := check [6143, 8191, 11743, 15607, 16381, 19423, 131071, 155383, 524287, 1048573] empty (by decide +kernel)
  have b95 := check [6143] (add b94 empty) (by decide +kernel)
  have b96 := check [4127] empty (by decide +kernel)
  have b97 := check [8191] empty (by decide +kernel)
  have b98 := check [7283] empty (by decide +kernel)
  have b99 := check [2297, 8191] empty (by decide +kernel)
  have b100 := check [2297] (add b99 empty) (by decide +kernel)
  have b101 := check [2063] empty (by decide +kernel)
  have b102 := check [] (add b93 (add b95 (add b96 (add b97 (add b98 (add b100 (add b101 empty))))))) (by decide +kernel)
  exact b102

end Route607Part2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := Route607Part2.solved
