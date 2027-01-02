import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/- H2 under the exact window through 383, with 1 initial state.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

namespace Window383CH2

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window383.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (931466774186343530496, 581751711594067949843, [751, 607, 487, 383, 127, 43, 23], 751, 5)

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
private theorem b22 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447]) := by
  have b0 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 2096893, 6681511]) := check empty (by decide +kernel)
  have b1 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 2096893, 7147663]) := check empty (by decide +kernel)
  have b2 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 2096893, 12058531]) := check empty (by decide +kernel)
  have b3 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 2096893, 16777183]) := check empty (by decide +kernel)
  have b4 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 2096893, 11184127]) := check empty (by decide +kernel)
  have b5 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 2096893, 8454143]) := check empty (by decide +kernel)
  have b6 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 2096893]) := check (add b0 (add b1 (add b2 (add b3 (add b4 (add b5 empty)))))) (by decide +kernel)
  have b7 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 8454143]) := check empty (by decide +kernel)
  have b8 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 12058531]) := check empty (by decide +kernel)
  have b9 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 6681511, 33292033]) := check empty (by decide +kernel)
  have b10 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 6681511]) := check (add b9 empty) (by decide +kernel)
  have b11 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 7147663, 25100287]) := check empty (by decide +kernel)
  have b12 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 7147663]) := check (add b11 empty) (by decide +kernel)
  have b13 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 16777183, 25100287]) := check empty (by decide +kernel)
  have b14 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 16777183]) := check (add b13 empty) (by decide +kernel)
  have b15 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 11184127]) := check empty (by decide +kernel)
  have b16 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623, 6290681]) := check empty (by decide +kernel)
  have b17 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1994623]) := check (add b7 (add b8 (add b10 (add b12 (add b14 (add b15 (add b16 empty))))))) (by decide +kernel)
  have b18 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1568767, 50200543]) := check empty (by decide +kernel)
  have b19 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 1568767]) := check (add b18 empty) (by decide +kernel)
  have b20 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 4194271]) := check empty (by decide +kernel)
  have b21 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048447, 2991103, 4194271]) := check empty (by decide +kernel)
  exact check (add b6 (add b17 (add b19 (add b20 (add b21 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573]) := by
  have b28 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 6681511, 49209343]) := check empty (by decide +kernel)
  have b29 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 6681511]) := check (add b28 empty) (by decide +kernel)
  have b30 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 8454143]) := check empty (by decide +kernel)
  have b31 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 7147663, 49209343]) := check empty (by decide +kernel)
  have b32 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 7147663, 57181303]) := check empty (by decide +kernel)
  have b33 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 7147663]) := check (add b31 (add b32 empty)) (by decide +kernel)
  have b34 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 11184127]) := check empty (by decide +kernel)
  have b35 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 12058531]) := check empty (by decide +kernel)
  have b36 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 6291437, 49209343]) := check empty (by decide +kernel)
  have b37 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 6291437, 67108351]) := check empty (by decide +kernel)
  have b38 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623, 6291437]) := check (add b36 (add b37 empty)) (by decide +kernel)
  have b39 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1994623]) := check (add b29 (add b30 (add b33 (add b34 (add b35 (add b38 empty)))))) (by decide +kernel)
  have b40 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1568767, 50200543]) := check empty (by decide +kernel)
  have b41 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1568767, 49209343]) := check empty (by decide +kernel)
  have b42 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1568767, 45083263]) := check empty (by decide +kernel)
  have b43 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 1568767]) := check (add b40 (add b41 (add b42 empty))) (by decide +kernel)
  have b44 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1048573, 2991103, 4194271]) := check empty (by decide +kernel)
  exact check (add b39 (add b43 (add b44 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : Covers (walk [6007, 8191, 15583, 19423, 131071]) := by
  have b23 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 2334767]) := check empty (by decide +kernel)
  have b24 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 3038207]) := check empty (by decide +kernel)
  have b25 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 3145721]) := check empty (by decide +kernel)
  have b26 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 3315863]) := check empty (by decide +kernel)
  have b27 : Covers (walk [6007, 8191, 15583, 19423, 131071, 1153343]) := check empty (by decide +kernel)
  have b46 : Covers (walk [6007, 8191, 15583, 19423, 131071, 753617]) := check empty (by decide +kernel)
  have b47 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 753617]) := check empty (by decide +kernel)
  have b48 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 2991103]) := check empty (by decide +kernel)
  have b49 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 2009647]) := check empty (by decide +kernel)
  have b50 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 2097023]) := check empty (by decide +kernel)
  have b51 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 2150453]) := check empty (by decide +kernel)
  have b52 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1568767, 1994623, 2991103]) := check empty (by decide +kernel)
  have b53 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1568767, 1994623, 4194271, 6681511]) := check empty (by decide +kernel)
  have b54 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1568767, 1994623, 4194271, 7147663]) := check empty (by decide +kernel)
  have b55 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1568767]) := check (add b52 (add b53 (add b54 empty))) (by decide +kernel)
  have b56 : Covers (walk [6007, 8191, 15583, 19423, 131071, 786431]) := check empty (by decide +kernel)
  have b57 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 786431]) := check empty (by decide +kernel)
  have b58 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 780287]) := check empty (by decide +kernel)
  have b59 : Covers (walk [6007, 8191, 15583, 19423, 131071, 1048447]) := check empty (by decide +kernel)
  have b60 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1994623]) := check empty (by decide +kernel)
  have b61 : Covers (walk [6007, 8191, 15583, 19423, 131071, 932303]) := check empty (by decide +kernel)
  have b62 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 1153343]) := check empty (by decide +kernel)
  have b63 : Covers (walk [6007, 8191, 15583, 19423, 131071, 699007]) := check empty (by decide +kernel)
  have b64 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 699007]) := check empty (by decide +kernel)
  have b65 : Covers (walk [6007, 8191, 15583, 19423, 131071, 524287, 932303]) := check empty (by decide +kernel)
  have b66 : Covers (walk [6007, 8191, 15583, 19423, 131071, 565247]) := check empty (by decide +kernel)
  have b67 : Covers (walk [6007, 8191, 15583, 19423, 131071, 528383]) := check empty (by decide +kernel)
  have b68 : Covers (walk [6007, 8191, 15583, 19423, 131071, 780287]) := check empty (by decide +kernel)
  have b69 : Covers (walk [6007, 8191, 15583, 19423, 131071, 576671]) := check empty (by decide +kernel)
  exact check (add b22 (add b23 (add b24 (add b25 (add b26 (add b27 (add b45 (add b46 (add b47 (add b48 (add b49 (add b50 (add b51 (add b55 (add b56 (add b57 (add b58 (add b59 (add b60 (add b61 (add b62 (add b63 (add b64 (add b65 (add b66 (add b67 (add b68 (add b69 empty)))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : Covers (walk [6007, 8191, 15583, 93497]) := by
  exact check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : Covers (walk [6007, 8191, 15583, 19423, 155383]) := by
  have b77 : Covers (walk [6007, 8191, 15583, 19423, 155383, 524287, 1048447]) := check empty (by decide +kernel)
  exact check (add b77 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : Covers (walk [6007, 8191, 15583, 33023]) := by
  have b88 : Covers (walk [6007, 8191, 15583, 33023, 94207]) := check empty (by decide +kernel)
  exact check (add b88 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : Covers (walk [6007, 8191, 15583]) := by
  have b72 : Covers (walk [6007, 8191, 15583, 19423, 528383]) := check empty (by decide +kernel)
  have b73 : Covers (walk [6007, 8191, 15583, 19423, 565247]) := check empty (by decide +kernel)
  have b74 : Covers (walk [6007, 8191, 15583, 66047]) := check empty (by decide +kernel)
  have b75 : Covers (walk [6007, 8191, 15583, 131063]) := check empty (by decide +kernel)
  have b76 : Covers (walk [6007, 8191, 15583, 131071]) := check empty (by decide +kernel)
  have b79 : Covers (walk [6007, 8191, 15583, 16381]) := check empty (by decide +kernel)
  have b80 : Covers (walk [6007, 8191, 15583, 19423, 94207]) := check empty (by decide +kernel)
  have b81 : Covers (walk [6007, 8191, 15583, 19423, 195071]) := check empty (by decide +kernel)
  have b82 : Covers (walk [6007, 8191, 15583, 19423, 196583]) := check empty (by decide +kernel)
  have b83 : Covers (walk [6007, 8191, 15583, 19423, 189887]) := check empty (by decide +kernel)
  have b84 : Covers (walk [6007, 8191, 15583, 35051]) := check empty (by decide +kernel)
  have b85 : Covers (walk [6007, 8191, 15583, 94207]) := check empty (by decide +kernel)
  have b86 : Covers (walk [6007, 8191, 15583, 58271]) := check empty (by decide +kernel)
  have b87 : Covers (walk [6007, 8191, 15583, 98047]) := check empty (by decide +kernel)
  have b90 : Covers (walk [6007, 8191, 15583, 19423, 116537]) := check empty (by decide +kernel)
  have b91 : Covers (walk [6007, 8191, 15583, 35327]) := check empty (by decide +kernel)
  have b92 : Covers (walk [6007, 8191, 15583, 48767]) := check empty (by decide +kernel)
  have b93 : Covers (walk [6007, 8191, 15583, 19423, 140207]) := check empty (by decide +kernel)
  have b94 : Covers (walk [6007, 8191, 15583, 19423, 131063]) := check empty (by decide +kernel)
  have b95 : Covers (walk [6007, 8191, 15583, 19423, 281887]) := check empty (by decide +kernel)
  have b96 : Covers (walk [6007, 8191, 15583, 19423, 262127]) := check empty (by decide +kernel)
  have b97 : Covers (walk [6007, 8191, 15583, 19423, 263503]) := check empty (by decide +kernel)
  have b98 : Covers (walk [6007, 8191, 15583, 19423, 262111]) := check empty (by decide +kernel)
  have b99 : Covers (walk [6007, 8191, 15583, 19423, 98047]) := check empty (by decide +kernel)
  have b100 : Covers (walk [6007, 8191, 15583, 19423, 144167]) := check empty (by decide +kernel)
  have b101 : Covers (walk [6007, 8191, 15583, 19423, 141311]) := check empty (by decide +kernel)
  have b102 : Covers (walk [6007, 8191, 15583, 52201]) := check empty (by decide +kernel)
  have b103 : Covers (walk [6007, 8191, 15583, 36767]) := check empty (by decide +kernel)
  have b104 : Covers (walk [6007, 8191, 15583, 19423, 93497]) := check empty (by decide +kernel)
  have b105 : Covers (walk [6007, 8191, 15583, 55843]) := check empty (by decide +kernel)
  have b106 : Covers (walk [6007, 8191, 15583, 19423, 524287]) := check empty (by decide +kernel)
  exact check (add b70 (add b71 (add b72 (add b73 (add b74 (add b75 (add b76 (add b78 (add b79 (add b80 (add b81 (add b82 (add b83 (add b84 (add b85 (add b86 (add b87 (add b89 (add b90 (add b91 (add b92 (add b93 (add b94 (add b95 (add b96 (add b97 (add b98 (add b99 (add b100 (add b101 (add b102 (add b103 (add b104 (add b105 (add b106 empty))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b146 : Covers (walk [6143, 8191, 15583, 19423, 131071]) := by
  have b117 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524221, 1572607]) := check empty (by decide +kernel)
  have b118 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524221, 1150531]) := check empty (by decide +kernel)
  have b119 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524221, 1568767, 1994623]) := check empty (by decide +kernel)
  have b120 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524221]) := check (add b117 (add b118 (add b119 empty))) (by decide +kernel)
  have b121 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1568767, 1994623, 6152191]) := check empty (by decide +kernel)
  have b122 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1568767, 1994623]) := check (add b121 empty) (by decide +kernel)
  have b123 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1568767]) := check (add b122 empty) (by decide +kernel)
  have b124 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1994623]) := check empty (by decide +kernel)
  have b125 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1048573, 1994623, 25100287]) := check empty (by decide +kernel)
  have b126 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1048573, 1994623, 25161727]) := check empty (by decide +kernel)
  have b127 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1048573, 1994623]) := check (add b125 (add b126 empty)) (by decide +kernel)
  have b128 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1048573, 4194271]) := check empty (by decide +kernel)
  have b129 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1048573, 2991103]) := check empty (by decide +kernel)
  have b130 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1048573]) := check (add b127 (add b128 (add b129 empty))) (by decide +kernel)
  have b131 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1572607, 1994623, 4194271]) := check empty (by decide +kernel)
  have b132 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1572607, 1994623]) := check (add b131 empty) (by decide +kernel)
  have b133 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111, 524287, 1150531, 1994623]) := check empty (by decide +kernel)
  have b134 : Covers (walk [6143, 8191, 15583, 19423, 131071, 262111]) := check (add b120 (add b123 (add b124 (add b130 (add b132 (add b133 empty)))))) (by decide +kernel)
  have b135 : Covers (walk [6143, 8191, 15583, 19423, 131071, 282577, 524287, 1048447, 1994623, 4194271]) := check empty (by decide +kernel)
  have b136 : Covers (walk [6143, 8191, 15583, 19423, 131071, 282577, 524287, 1048447]) := check (add b135 empty) (by decide +kernel)
  have b137 : Covers (walk [6143, 8191, 15583, 19423, 131071, 282577]) := check (add b136 empty) (by decide +kernel)
  have b138 : Covers (walk [6143, 8191, 15583, 19423, 131071, 155383, 1994623, 4194271]) := check empty (by decide +kernel)
  have b139 : Covers (walk [6143, 8191, 15583, 19423, 131071, 155383, 1994623]) := check (add b138 empty) (by decide +kernel)
  have b140 : Covers (walk [6143, 8191, 15583, 19423, 131071, 155383]) := check (add b139 empty) (by decide +kernel)
  have b141 : Covers (walk [6143, 8191, 15583, 19423, 131071, 281887, 524287, 1048447]) := check empty (by decide +kernel)
  have b142 : Covers (walk [6143, 8191, 15583, 19423, 131071, 281887]) := check (add b141 empty) (by decide +kernel)
  have b143 : Covers (walk [6143, 8191, 15583, 19423, 131071, 524287]) := check empty (by decide +kernel)
  have b144 : Covers (walk [6143, 8191, 15583, 19423, 131071, 263503]) := check empty (by decide +kernel)
  have b145 : Covers (walk [6143, 8191, 15583, 19423, 131071, 190753]) := check empty (by decide +kernel)
  exact check (add b134 (add b137 (add b140 (add b142 (add b143 (add b144 (add b145 empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b151 : Covers (walk [6007, 8191, 15823]) := by
  have b147 : Covers (walk [6007, 8191, 15823, 19423, 131071, 524287, 1048447, 1048573]) := check empty (by decide +kernel)
  have b148 : Covers (walk [6007, 8191, 15823, 19423, 131071, 524287]) := check (add b147 empty) (by decide +kernel)
  have b149 : Covers (walk [6007, 8191, 15823, 19423, 131071]) := check (add b148 empty) (by decide +kernel)
  have b150 : Covers (walk [6007, 8191, 15823, 19423]) := check (add b149 empty) (by decide +kernel)
  exact check (add b150 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b154 : Covers (walk [6007, 8191, 8831]) := by
  have b152 : Covers (walk [6007, 8191, 8831, 131071, 524287]) := check empty (by decide +kernel)
  have b153 : Covers (walk [6007, 8191, 8831, 131071, 262111, 524287]) := check empty (by decide +kernel)
  exact check (add b152 (add b153 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b156 : Covers (walk [6143, 8191, 19423]) := by
  have b155 : Covers (walk [6143, 8191, 19423, 24571, 94207, 98047]) := check empty (by decide +kernel)
  exact check (add b155 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b182 : Covers (walk [5503]) := by
  have b164 : Covers (walk [5503, 6143, 19423, 94207]) := check empty (by decide +kernel)
  have b165 : Covers (walk [5503, 6143]) := check (add b164 empty) (by decide +kernel)
  have b166 : Covers (walk [5503, 6007, 19423, 131071, 155383]) := check empty (by decide +kernel)
  have b167 : Covers (walk [5503, 6007, 19423]) := check (add b166 empty) (by decide +kernel)
  have b168 : Covers (walk [5503, 6007]) := check (add b167 empty) (by decide +kernel)
  have b169 : Covers (walk [5503, 8191, 15583, 58271]) := check empty (by decide +kernel)
  have b170 : Covers (walk [5503, 8191, 15583, 35327, 131071, 141307, 524287, 1048447, 1397761]) := check empty (by decide +kernel)
  have b171 : Covers (walk [5503, 8191, 15583, 35327, 131071, 141307, 524287, 1048447]) := check (add b170 empty) (by decide +kernel)
  have b172 : Covers (walk [5503, 8191, 15583, 35327, 131071, 141307, 524287, 1048573]) := check empty (by decide +kernel)
  have b173 : Covers (walk [5503, 8191, 15583, 35327]) := check (add b171 (add b172 empty)) (by decide +kernel)
  have b174 : Covers (walk [5503, 8191, 15583, 55843]) := check empty (by decide +kernel)
  have b175 : Covers (walk [5503, 8191, 15583]) := check (add b169 (add b173 (add b174 empty))) (by decide +kernel)
  have b176 : Covers (walk [5503, 8191, 19423, 35327]) := check empty (by decide +kernel)
  have b177 : Covers (walk [5503, 8191, 19423, 46751, 94207, 98047, 131071]) := check empty (by decide +kernel)
  have b178 : Covers (walk [5503, 8191, 19423]) := check (add b176 (add b177 empty)) (by decide +kernel)
  have b179 : Covers (walk [5503, 8191]) := check (add b175 (add b178 empty)) (by decide +kernel)
  have b180 : Covers (walk [5503, 5843, 19423, 131071, 524287, 1397761]) := check empty (by decide +kernel)
  have b181 : Covers (walk [5503, 5843, 19423]) := check (add b180 empty) (by decide +kernel)
  exact check (add b165 (add b168 (add b179 (add b181 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b192 : Covers (walk [5843]) := by
  have b183 : Covers (walk [5843, 8191, 16381, 23371, 98047]) := check empty (by decide +kernel)
  have b184 : Covers (walk [5843, 8191, 16381, 19423, 131071, 524287, 16777183]) := check empty (by decide +kernel)
  have b185 : Covers (walk [5843, 8191, 16381, 19423, 131071]) := check (add b184 empty) (by decide +kernel)
  have b186 : Covers (walk [5843, 8191, 16381]) := check (add b183 (add b185 empty)) (by decide +kernel)
  have b187 : Covers (walk [5843, 8191, 15823]) := check empty (by decide +kernel)
  have b188 : Covers (walk [5843, 8191, 19423, 23371, 94207, 131071, 155383, 524287, 1048447]) := check empty (by decide +kernel)
  have b189 : Covers (walk [5843, 8191, 19423, 23371, 94207, 131071, 155383]) := check (add b188 empty) (by decide +kernel)
  have b190 : Covers (walk [5843, 8191, 19423, 23371, 94207, 131071, 262111, 524221, 524287, 1048573]) := check empty (by decide +kernel)
  have b191 : Covers (walk [5843, 8191, 19423, 23371, 94207]) := check (add b189 (add b190 empty)) (by decide +kernel)
  exact check (add b186 (add b187 (add b191 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b196 : Covers (walk [6143, 8191, 15823]) := by
  have b193 : Covers (walk [6143, 8191, 15823, 19423, 131071, 262111]) := check empty (by decide +kernel)
  have b194 : Covers (walk [6143, 8191, 15823, 19423, 131071]) := check (add b193 empty) (by decide +kernel)
  have b195 : Covers (walk [6143, 8191, 15823, 24571, 126583, 131071, 262111, 524221, 524287, 786271]) := check empty (by decide +kernel)
  exact check (add b194 (add b195 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b201 : Covers (walk [6143, 8191, 15583, 19423, 94207]) := by
  have b197 : Covers (walk [6143, 8191, 15583, 19423, 94207, 524287, 1048573]) := check empty (by decide +kernel)
  have b198 : Covers (walk [6143, 8191, 15583, 19423, 94207, 524287, 1048447, 1572607]) := check empty (by decide +kernel)
  have b199 : Covers (walk [6143, 8191, 15583, 19423, 94207, 524287, 1048447, 1568767]) := check empty (by decide +kernel)
  have b200 : Covers (walk [6143, 8191, 15583, 19423, 94207, 524287]) := check (add b197 (add b198 (add b199 empty))) (by decide +kernel)
  exact check (add b200 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b203 : Covers (walk [6143, 8191, 15583, 19423, 98047]) := by
  have b202 : Covers (walk [6143, 8191, 15583, 19423, 98047, 524287, 1048447, 1048573]) := check empty (by decide +kernel)
  exact check (add b202 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b222 : Covers (walk [6143, 8191, 15583, 24571]) := by
  have b210 : Covers (walk [6143, 8191, 15583, 24571, 98047, 131071, 262111, 524221]) := check empty (by decide +kernel)
  have b211 : Covers (walk [6143, 8191, 15583, 24571, 98047, 131071, 262111, 524287, 786271]) := check empty (by decide +kernel)
  have b212 : Covers (walk [6143, 8191, 15583, 24571, 98047]) := check (add b210 (add b211 empty)) (by decide +kernel)
  have b213 : Covers (walk [6143, 8191, 15583, 24571, 94207, 131071, 263503]) := check empty (by decide +kernel)
  have b214 : Covers (walk [6143, 8191, 15583, 24571, 94207, 131071, 262111, 524287, 786271]) := check empty (by decide +kernel)
  have b215 : Covers (walk [6143, 8191, 15583, 24571, 94207, 131071, 262111, 524287, 1568767]) := check empty (by decide +kernel)
  have b216 : Covers (walk [6143, 8191, 15583, 24571, 94207, 131071, 262111, 524287, 1048573, 1994623, 6152191]) := check empty (by decide +kernel)
  have b217 : Covers (walk [6143, 8191, 15583, 24571, 94207, 131071, 262111, 524287]) := check (add b214 (add b215 (add b216 empty))) (by decide +kernel)
  have b218 : Covers (walk [6143, 8191, 15583, 24571, 94207, 131071, 262111]) := check (add b217 empty) (by decide +kernel)
  have b219 : Covers (walk [6143, 8191, 15583, 24571, 94207, 98047, 524287]) := check empty (by decide +kernel)
  have b220 : Covers (walk [6143, 8191, 15583, 24571, 94207]) := check (add b213 (add b218 (add b219 empty))) (by decide +kernel)
  have b221 : Covers (walk [6143, 8191, 15583, 24571, 52201]) := check empty (by decide +kernel)
  exact check (add b212 (add b220 (add b221 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b234 : Covers (walk [6143, 8191, 16381]) := by
  have b223 : Covers (walk [6143, 8191, 16381, 24571, 55843]) := check empty (by decide +kernel)
  have b224 : Covers (walk [6143, 8191, 16381, 24571]) := check (add b223 empty) (by decide +kernel)
  have b225 : Covers (walk [6143, 8191, 16381, 19423, 131071, 155383, 524287, 699007]) := check empty (by decide +kernel)
  have b226 : Covers (walk [6143, 8191, 16381, 19423, 131071, 155383, 524287, 1048573, 1572607, 4194271]) := check empty (by decide +kernel)
  have b227 : Covers (walk [6143, 8191, 16381, 19423, 131071, 155383, 524287, 1048573, 1572607]) := check (add b226 empty) (by decide +kernel)
  have b228 : Covers (walk [6143, 8191, 16381, 19423, 131071, 155383, 524287, 1048573, 1568767, 4194271, 6152191]) := check empty (by decide +kernel)
  have b229 : Covers (walk [6143, 8191, 16381, 19423, 131071, 155383, 524287, 1048573, 1568767]) := check (add b228 empty) (by decide +kernel)
  have b230 : Covers (walk [6143, 8191, 16381, 19423, 131071, 155383, 524287, 1048573, 1926571]) := check empty (by decide +kernel)
  have b231 : Covers (walk [6143, 8191, 16381, 19423, 131071, 155383, 524287, 1048573]) := check (add b227 (add b229 (add b230 empty))) (by decide +kernel)
  have b232 : Covers (walk [6143, 8191, 16381, 19423, 131071]) := check (add b225 (add b231 empty)) (by decide +kernel)
  have b233 : Covers (walk [6143, 8191, 16381, 19423, 98047]) := check empty (by decide +kernel)
  exact check (add b224 (add b232 (add b233 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b242 : Covers (walk [6007, 8191, 16381]) := by
  have b235 : Covers (walk [6007, 8191, 16381, 19423, 94207]) := check empty (by decide +kernel)
  have b236 : Covers (walk [6007, 8191, 16381, 19423, 131071, 281887]) := check empty (by decide +kernel)
  have b237 : Covers (walk [6007, 8191, 16381, 19423, 131071, 155383]) := check empty (by decide +kernel)
  have b238 : Covers (walk [6007, 8191, 16381, 19423, 131071, 268823]) := check empty (by decide +kernel)
  have b239 : Covers (walk [6007, 8191, 16381, 19423, 131071, 263503, 524287, 1048573]) := check empty (by decide +kernel)
  have b240 : Covers (walk [6007, 8191, 16381, 19423, 131071]) := check (add b236 (add b237 (add b238 (add b239 empty)))) (by decide +kernel)
  have b241 : Covers (walk [6007, 8191, 16381, 19423]) := check (add b235 (add b240 empty)) (by decide +kernel)
  exact check (add b241 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b246 : Covers (walk [6007, 6143]) := by
  have b243 : Covers (walk [6007, 6143, 15583, 94207, 131071, 524287, 1568767]) := check empty (by decide +kernel)
  have b244 : Covers (walk [6007, 6143, 15583, 94207, 131071, 524287, 1048573, 1994623]) := check empty (by decide +kernel)
  have b245 : Covers (walk [6007, 6143, 15583, 94207]) := check (add b243 (add b244 empty)) (by decide +kernel)
  exact check (add b245 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b255 : Covers (walk []) := by
  have b108 : Covers (walk [6007, 8191, 36767]) := check empty (by decide +kernel)
  have b109 : Covers (walk [6007, 8191, 46751]) := check empty (by decide +kernel)
  have b110 : Covers (walk [6007, 8191, 48767]) := check empty (by decide +kernel)
  have b111 : Covers (walk [6007, 15823]) := check empty (by decide +kernel)
  have b112 : Covers (walk [6143, 8191, 15583, 19423, 263503]) := check empty (by decide +kernel)
  have b113 : Covers (walk [6143, 8191, 15583, 19423, 281887]) := check empty (by decide +kernel)
  have b114 : Covers (walk [6143, 8191, 15583, 55843]) := check empty (by decide +kernel)
  have b115 : Covers (walk [8831]) := check empty (by decide +kernel)
  have b116 : Covers (walk [9011]) := check empty (by decide +kernel)
  have b157 : Covers (walk [8191]) := check empty (by decide +kernel)
  have b158 : Covers (walk [6007, 7283]) := check empty (by decide +kernel)
  have b159 : Covers (walk [6143, 8191, 15583, 19423, 190753]) := check empty (by decide +kernel)
  have b160 : Covers (walk [6143, 15583]) := check empty (by decide +kernel)
  have b161 : Covers (walk [4127]) := check empty (by decide +kernel)
  have b162 : Covers (walk [6007, 8191, 19423]) := check empty (by decide +kernel)
  have b163 : Covers (walk [6007, 8191, 11867]) := check empty (by decide +kernel)
  have b204 : Covers (walk [6143, 8191, 15583, 15823]) := check empty (by decide +kernel)
  have b205 : Covers (walk [6007, 8831]) := check empty (by decide +kernel)
  have b206 : Covers (walk [6143, 8191, 15583, 19423, 262111]) := check empty (by decide +kernel)
  have b207 : Covers (walk [6007, 8191, 33023]) := check empty (by decide +kernel)
  have b208 : Covers (walk [6007, 8191, 35051]) := check empty (by decide +kernel)
  have b209 : Covers (walk [6007, 8191, 35327]) := check empty (by decide +kernel)
  have b247 : Covers (walk [6143, 8191, 15583, 19423, 155383, 262111]) := check empty (by decide +kernel)
  have b248 : Covers (walk [6143, 8191, 15583, 19423, 155383]) := check (add b247 empty) (by decide +kernel)
  have b249 : Covers (walk [6143, 8191, 15583, 16381]) := check empty (by decide +kernel)
  have b250 : Covers (walk [7283]) := check empty (by decide +kernel)
  have b251 : Covers (walk [6007, 15583]) := check empty (by decide +kernel)
  have b252 : Covers (walk [6143, 8191, 15583, 52201]) := check empty (by decide +kernel)
  have b253 : Covers (walk [6007, 11867]) := check empty (by decide +kernel)
  have b254 : Covers (walk [6007, 19423]) := check empty (by decide +kernel)
  exact check (add b107 (add b108 (add b109 (add b110 (add b111 (add b112 (add b113 (add b114 (add b115 (add b116 (add b146 (add b151 (add b154 (add b156 (add b157 (add b158 (add b159 (add b160 (add b161 (add b162 (add b163 (add b182 (add b192 (add b196 (add b201 (add b203 (add b204 (add b205 (add b206 (add b207 (add b208 (add b209 (add b222 (add b234 (add b242 (add b246 (add b248 (add b249 (add b250 (add b251 (add b252 (add b253 (add b254 empty))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have allRoots := (add b255 empty)
  exact allRoots st member p hp high residue far T allowed balance inv

end Window383CH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := Window383CH2.solved
