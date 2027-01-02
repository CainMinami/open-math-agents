import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/- Continuations of the original 367, 607, 733 prefix. Part 1. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Via733Part1

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (49892978758224058127555297922890427200484409344, 31147980850075837397872025415755468524217439089, [524287, 131071, 8191, 6143, 5503, 1951, 751, 733, 607, 127], 524287, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private def via49217527x0 (tail : List ℕ) := 1397761 :: 2795521 :: 6152191 :: 49217527 :: tail
private def via16777183x1 (tail : List ℕ) := 1048447 :: 3995647 :: 16777183 :: tail
private def via6152191x2 (tail : List ℕ) := 1397761 :: 4194271 :: 6152191 :: tail
private def via4194271x3 (tail : List ℕ) := 1048447 :: 4194271 :: tail
private def via6152191x4 (tail : List ℕ) := 1048447 :: 6152191 :: tail
private def via4194271x5 (tail : List ℕ) := 1048573 :: 4194271 :: tail
private def via6152191x6 (tail : List ℕ) := 1048573 :: 6152191 :: tail
private def via2795521x7 (tail : List ℕ) := 1397761 :: 2795521 :: tail
private def via1048447x8 (tail : List ℕ) := 1048447 :: tail
private def via1048573x9 (tail : List ℕ) := 1048573 :: tail

private theorem check (path : List ℕ) {xs : List State} (below : ∀ t ∈ xs, Covers t) :
    type_of% (@No37Window367.of_check (walk path) xs below) :=
  @No37Window367.of_check (walk path) xs below

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : Covers (walk (via6152191x4 [])) := by
  have b0 := check (via6152191x4 [14915203, 16777183, 49217527, 67108351]) empty (by decide +kernel)
  have b1 := check (via6152191x4 [14915203, 16777183, 49217527]) (add b0 empty) (by decide +kernel)
  have b2 := check (via6152191x4 [14915203]) (add b1 empty) (by decide +kernel)
  have b3 := check (via6152191x4 [7928863]) empty (by decide +kernel)
  have b4 := check (via6152191x4 [14237791, 16777183, 67108351, 100646911]) empty (by decide +kernel)
  have b5 := check (via6152191x4 [14237791, 16777183]) (add b4 empty) (by decide +kernel)
  have b6 := check (via6152191x4 [14237791, 28475581, 49217527]) empty (by decide +kernel)
  have b7 := check (via6152191x4 [14237791, 25161727, 28475581]) empty (by decide +kernel)
  have b8 := check (via6152191x4 [14237791]) (add b5 (add b6 (add b7 empty))) (by decide +kernel)
  have b9 := check (via6152191x4 [6290681]) empty (by decide +kernel)
  have b10 := check (via6152191x4 [8386571]) empty (by decide +kernel)
  have b11 := check (via6152191x4 [14211083]) empty (by decide +kernel)
  have b12 := check (via6152191x4 [16777183, 25161727]) empty (by decide +kernel)
  exact check (via6152191x4 []) (add b2 (add b3 (add b8 (add b9 (add b10 (add b11 (add b12 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : Covers (walk (via4194271x3 [])) := by
  have b17 := check (via4194271x3 [25161727]) empty (by decide +kernel)
  have b18 := check (via4194271x3 [16777183, 49930303]) empty (by decide +kernel)
  have b19 := check (via4194271x3 [16777183, 100646911, 100663097, 255721471]) empty (by decide +kernel)
  have b20 := check (via4194271x3 [16777183, 100646911]) (add b19 empty) (by decide +kernel)
  have b21 := check (via4194271x3 [16777183, 73814287, 147628573]) empty (by decide +kernel)
  have b22 := check (via4194271x3 [16777183]) (add b18 (add b20 (add b21 empty))) (by decide +kernel)
  have b23 := check (via4194271x3 [14237791]) empty (by decide +kernel)
  have b24 := check (via4194271x3 [11721607]) empty (by decide +kernel)
  exact check (via4194271x3 []) (add b17 (add b22 (add b23 (add b24 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : Covers (walk (via1048447x8 [])) := by
  have b14 := check (via1048447x8 [8580497]) empty (by decide +kernel)
  have b15 := check (via1048447x8 [14211083]) empty (by decide +kernel)
  have b16 := check (via1048447x8 [14915203]) empty (by decide +kernel)
  have b26 := check (via1048447x8 [3145721, 255721471]) empty (by decide +kernel)
  have b27 := check (via1048447x8 [3145721, 201326143, 1272971263]) empty (by decide +kernel)
  have b28 := check (via1048447x8 [3145721, 201326143]) (add b27 empty) (by decide +kernel)
  have b29 := check (via1048447x8 [3145721]) (add b26 (add b28 empty)) (by decide +kernel)
  have b30 := check (via1048447x8 [6290681]) empty (by decide +kernel)
  have b31 := check (via1048447x8 [8386571]) empty (by decide +kernel)
  have b32 := check (via1048447x8 [11721607]) empty (by decide +kernel)
  have b33 := check (via1048447x8 [9228287]) empty (by decide +kernel)
  have b34 := check (via1048447x8 [14237791]) empty (by decide +kernel)
  have b35 := check (via16777183x1 [67108351, 4261412863]) empty (by decide +kernel)
  have b36 := check (via16777183x1 [67108351, 2885156863, 137422045183]) empty (by decide +kernel)
  have b37 := check (via16777183x1 [67108351]) (add b35 (add b36 empty)) (by decide +kernel)
  have b38 := check (via16777183x1 [100646911, 384303103]) empty (by decide +kernel)
  have b39 := check (via16777183x1 [100646911]) (add b38 empty) (by decide +kernel)
  have b40 := check (via16777183x1 []) (add b37 (add b39 empty)) (by decide +kernel)
  have b41 := check (via1048447x8 [3995647, 25161727]) empty (by decide +kernel)
  have b42 := check (via1048447x8 [3995647]) (add b40 (add b41 empty)) (by decide +kernel)
  have b43 := check (via1048447x8 [3120643, 384303103, 1574961151]) empty (by decide +kernel)
  have b44 := check (via1048447x8 [3120643, 384303103]) (add b43 empty) (by decide +kernel)
  have b45 := check (via1048447x8 [3120643, 255721471]) empty (by decide +kernel)
  have b46 := check (via1048447x8 [3120643]) (add b44 (add b45 empty)) (by decide +kernel)
  have b47 := check (via1048447x8 [4468367]) empty (by decide +kernel)
  have b48 := check (via1048447x8 [3559447]) empty (by decide +kernel)
  have b49 := check (via1048447x8 [7928863]) empty (by decide +kernel)
  have b50 := check (via1048447x8 [9361931]) empty (by decide +kernel)
  have b51 := check (via1048447x8 [16777183]) empty (by decide +kernel)
  exact check (via1048447x8 []) (add b13 (add b14 (add b15 (add b16 (add b25 (add b29 (add b30 (add b31 (add b32 (add b33 (add b34 (add b42 (add b46 (add b47 (add b48 (add b49 (add b50 (add b51 empty)))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : Covers (walk (via6152191x6 [])) := by
  have b53 := check (via6152191x6 [14237791, 25161727, 28475581, 67108351, 536866807]) empty (by decide +kernel)
  have b54 := check (via6152191x6 [14237791, 25161727]) (add b53 empty) (by decide +kernel)
  have b55 := check (via6152191x6 [14237791, 28475581, 49217527, 67108351]) empty (by decide +kernel)
  have b56 := check (via6152191x6 [14237791, 28475581, 49217527]) (add b55 empty) (by decide +kernel)
  have b57 := check (via6152191x6 [14237791]) (add b54 (add b56 empty)) (by decide +kernel)
  have b58 := check (via6152191x6 [6291437, 402651967, 2147483647]) empty (by decide +kernel)
  have b59 := check (via6152191x6 [6291437, 402651967]) (add b58 empty) (by decide +kernel)
  have b60 := check (via6152191x6 [6291437, 384303103, 2147483647]) empty (by decide +kernel)
  have b61 := check (via6152191x6 [6291437, 384303103, 2885156863]) empty (by decide +kernel)
  have b62 := check (via6152191x6 [6291437]) (add b59 (add b60 (add b61 empty))) (by decide +kernel)
  have b63 := check (via6152191x6 [9943873, 25161727, 67108351, 196870111]) empty (by decide +kernel)
  have b64 := check (via6152191x6 [9943873, 25161727, 67108351]) (add b63 empty) (by decide +kernel)
  have b65 := check (via6152191x6 [9943873, 25161727]) (add b64 empty) (by decide +kernel)
  have b66 := check (via6152191x6 [9943873, 33810431]) empty (by decide +kernel)
  have b67 := check (via6152191x6 [9943873, 49217527, 67108351, 98435053, 100646911, 255721471]) empty (by decide +kernel)
  have b68 := check (via6152191x6 [9943873, 49217527, 67108351]) (add b67 empty) (by decide +kernel)
  have b69 := check (via6152191x6 [9943873]) (add b65 (add b66 (add b68 empty))) (by decide +kernel)
  have b70 := check (via6152191x6 [7928863]) empty (by decide +kernel)
  have b71 := check (via6152191x6 [8386571]) empty (by decide +kernel)
  exact check (via6152191x6 []) (add b57 (add b62 (add b69 (add b70 (add b71 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b101 : Covers (walk (via1048573x9 [])) := by
  have b73 := check (via1048573x9 [14211083]) empty (by decide +kernel)
  have b74 := check (via1048573x9 [14915203]) empty (by decide +kernel)
  have b75 := check (via4194271x5 [25161727]) empty (by decide +kernel)
  have b76 := check (via4194271x5 [11721607]) empty (by decide +kernel)
  have b77 := check (via4194271x5 [33554167]) empty (by decide +kernel)
  have b78 := check (via4194271x5 [14237791]) empty (by decide +kernel)
  have b79 := check (via4194271x5 [24966167, 33554167, 100646911]) empty (by decide +kernel)
  have b80 := check (via4194271x5 [24966167]) (add b79 empty) (by decide +kernel)
  have b81 := check (via4194271x5 []) (add b75 (add b76 (add b77 (add b78 (add b80 empty))))) (by decide +kernel)
  have b82 := check (via1048573x9 [6291437]) empty (by decide +kernel)
  have b83 := check (via1048573x9 [4468367]) empty (by decide +kernel)
  have b84 := check (via1048573x9 [9361931]) empty (by decide +kernel)
  have b85 := check (via1048573x9 [9228287]) empty (by decide +kernel)
  have b86 := check (via1048573x9 [14237791]) empty (by decide +kernel)
  have b87 := check (via1048573x9 [8580497]) empty (by decide +kernel)
  have b88 := check (via1048573x9 [3120643, 384303103, 1574961151]) empty (by decide +kernel)
  have b89 := check (via1048573x9 [3120643, 384303103]) (add b88 empty) (by decide +kernel)
  have b90 := check (via1048573x9 [3120643, 255721471]) empty (by decide +kernel)
  have b91 := check (via1048573x9 [3120643]) (add b89 (add b90 empty)) (by decide +kernel)
  have b92 := check (via1048573x9 [3995647, 25161727]) empty (by decide +kernel)
  have b93 := check (via1048573x9 [3995647, 14237791]) empty (by decide +kernel)
  have b94 := check (via1048573x9 [3995647]) (add b92 (add b93 empty)) (by decide +kernel)
  have b95 := check (via1048573x9 [3559447, 25161727]) empty (by decide +kernel)
  have b96 := check (via1048573x9 [3559447]) (add b95 empty) (by decide +kernel)
  have b97 := check (via1048573x9 [7928863]) empty (by decide +kernel)
  have b98 := check (via1048573x9 [8386571]) empty (by decide +kernel)
  have b99 := check (via1048573x9 [11721607]) empty (by decide +kernel)
  have b100 := check (via1048573x9 [9943873]) empty (by decide +kernel)
  exact check (via1048573x9 []) (add b72 (add b73 (add b74 (add b81 (add b82 (add b83 (add b84 (add b85 (add b86 (add b87 (add b91 (add b94 (add b96 (add b97 (add b98 (add b99 (add b100 empty))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b126 : Covers (walk [1397761]) := by
  have b102 := check [1397761, 3995647, 4194271] empty (by decide +kernel)
  have b103 := check [1397761, 3995647, 6152191, 14237791] empty (by decide +kernel)
  have b104 := check [1397761, 3995647] (add b102 (add b103 empty)) (by decide +kernel)
  have b105 := check [1397761, 3559447] empty (by decide +kernel)
  have b106 := check (via2795521x7 [6152191, 25161727, 384303103]) empty (by decide +kernel)
  have b107 := check (via2795521x7 [6152191, 25161727]) (add b106 empty) (by decide +kernel)
  have b108 := check (via49217527x0 [67108351]) empty (by decide +kernel)
  have b109 := check (via49217527x0 [89456671, 98435053]) empty (by decide +kernel)
  have b110 := check (via49217527x0 [89456671]) (add b109 empty) (by decide +kernel)
  have b111 := check (via49217527x0 [98435053, 100646911]) empty (by decide +kernel)
  have b112 := check (via49217527x0 []) (add b108 (add b110 (add b111 empty))) (by decide +kernel)
  have b113 := check (via2795521x7 [6152191, 67108351, 89456671, 100646911]) empty (by decide +kernel)
  have b114 := check (via2795521x7 [6152191]) (add b107 (add b112 (add b113 empty))) (by decide +kernel)
  have b115 := check (via2795521x7 [14237791]) empty (by decide +kernel)
  have b116 := check (via2795521x7 [5591041, 67108351, 100646911, 536866807]) empty (by decide +kernel)
  have b117 := check (via2795521x7 [5591041, 67108351, 100646911]) (add b116 empty) (by decide +kernel)
  have b118 := check (via2795521x7 [5591041, 67108351]) (add b117 empty) (by decide +kernel)
  have b119 := check (via2795521x7 [5591041]) (add b118 empty) (by decide +kernel)
  have b120 := check (via2795521x7 [9943873]) empty (by decide +kernel)
  have b121 := check (via2795521x7 []) (add b114 (add b115 (add b119 (add b120 empty)))) (by decide +kernel)
  have b122 := check (via6152191x2 [16777183]) empty (by decide +kernel)
  have b123 := check (via6152191x2 [9943873]) empty (by decide +kernel)
  have b124 := check (via6152191x2 [14237791]) empty (by decide +kernel)
  have b125 := check (via6152191x2 []) (add b122 (add b123 (add b124 empty))) (by decide +kernel)
  exact check [1397761] (add b104 (add b105 (add b121 (add b125 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
  have b127 := check [3145721] empty (by decide +kernel)
  have b128 := check [2930401] empty (by decide +kernel)
  have b129 := check [3995647] empty (by decide +kernel)
  have b130 := check [4194271] empty (by decide +kernel)
  have b131 := check [1572607, 3995647, 4194271] empty (by decide +kernel)
  have b132 := check [1572607, 3995647] (add b131 empty) (by decide +kernel)
  have b133 := check [1572607, 2930401] empty (by decide +kernel)
  have b134 := check [1572607, 4194271, 6152191, 9435641] empty (by decide +kernel)
  have b135 := check [1572607, 4194271, 6152191] (add b134 empty) (by decide +kernel)
  have b136 := check [1572607] (add b132 (add b133 (add b135 empty))) (by decide +kernel)
  have b137 := check [786431, 255721471, 511442941] empty (by decide +kernel)
  have b138 := check [786431] (add b137 empty) (by decide +kernel)
  have b139 := check [1864703] empty (by decide +kernel)
  have b140 := check [3120643] empty (by decide +kernel)
  have b141 := check [1144523] empty (by decide +kernel)
  have b142 := check [2358911] empty (by decide +kernel)
  have b143 := check [3559447] empty (by decide +kernel)
  have b144 := check [] (add b52 (add b101 (add b126 (add b127 (add b128 (add b129 (add b130 (add b136 (add b138 (add b139 (add b140 (add b141 (add b142 (add b143 empty)))))))))))))) (by decide +kernel)
  exact b144

end Via733Part1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := Via733Part1.solved
