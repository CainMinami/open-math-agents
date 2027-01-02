import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/- Continuations of the original 367, 383 prefix, with nine frontier states. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Window367GH4

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1536292621910016, 961714457074859, [383, 367, 127, 61, 47, 43, 19], 383, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private def via524287x0 (tail : List ℕ) := 1531 :: 1951 :: 3061 :: 3571 :: 5503 :: 6121 :: 6143 :: 8191 :: 11743 :: 12241 :: 16381 :: 24481 :: 24571 :: 131071 :: 524287 :: tail
private def via524287x1 (tail : List ℕ) := 487 :: 5503 :: 6143 :: 8191 :: 11743 :: 15583 :: 24571 :: 131071 :: 524287 :: tail
private def via144103x2 (tail : List ℕ) := 563 :: 1951 :: 8191 :: 9007 :: 15607 :: 16381 :: 18013 :: 131071 :: 144103 :: tail
private def via131071x3 (tail : List ℕ) := 911 :: 1531 :: 3061 :: 5503 :: 6121 :: 8191 :: 11743 :: 12241 :: 131071 :: tail
private def via16381x4 (tail : List ℕ) := 911 :: 1531 :: 1951 :: 5503 :: 8191 :: 11743 :: 16381 :: tail
private def via12241x5 (tail : List ℕ) := 911 :: 1531 :: 3061 :: 3643 :: 6121 :: 8191 :: 12241 :: tail
private def via8191x6 (tail : List ℕ) := 1531 :: 1823 :: 1951 :: 3061 :: 5503 :: 6121 :: 8191 :: tail
private def via131071x7 (tail : List ℕ) := 911 :: 1531 :: 1951 :: 3061 :: 8191 :: 131071 :: tail
private def via15583x8 (tail : List ℕ) := 487 :: 3571 :: 5503 :: 8191 :: 15583 :: tail
private def via3061x9 (tail : List ℕ) := 1523 :: 1531 :: 1951 :: 3061 :: tail
private def via8191x10 (tail : List ℕ) := 563 :: 1531 :: 8191 :: tail

private theorem check (path : List ℕ) {xs : List State} (below : ∀ t ∈ xs, Covers t) :
    type_of% (@No37Window367.of_check (walk path) xs below) :=
  @No37Window367.of_check (walk path) xs below

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : Covers (walk [487]) := by
  have b0 := check [487, 3571, 5843] empty (by decide +kernel)
  have b1 := check (via15583x8 [93497, 131071, 524287]) empty (by decide +kernel)
  have b2 := check (via15583x8 [93497]) (add b1 empty) (by decide +kernel)
  have b3 := check (via15583x8 [98047, 131071, 524287, 1048447]) empty (by decide +kernel)
  have b4 := check (via15583x8 [98047, 131071]) (add b3 empty) (by decide +kernel)
  have b5 := check (via15583x8 []) (add b2 (add b4 empty)) (by decide +kernel)
  have b6 := check [487, 3571, 5503] (add b5 empty) (by decide +kernel)
  have b7 := check [487, 3571] (add b0 (add b6 empty)) (by decide +kernel)
  have b8 := check [487, 2297] empty (by decide +kernel)
  have b9 := check [487, 1531, 131071, 195967, 372871] empty (by decide +kernel)
  have b10 := check [487, 1531, 131071, 195967] (add b9 empty) (by decide +kernel)
  have b11 := check [487, 1531, 131071, 232711] empty (by decide +kernel)
  have b12 := check [487, 1531, 131071] (add b10 (add b11 empty)) (by decide +kernel)
  have b13 := check [487, 1531] (add b12 empty) (by decide +kernel)
  have b14 := check (via524287x1 [786271]) empty (by decide +kernel)
  have b15 := check (via524287x1 [770047, 786271, 1048573]) empty (by decide +kernel)
  have b16 := check (via524287x1 [770047, 786271, 1048447, 1568767]) empty (by decide +kernel)
  have b17 := check (via524287x1 []) (add b14 (add b15 (add b16 empty))) (by decide +kernel)
  have b18 := check [487, 5503, 6143] (add b17 empty) (by decide +kernel)
  exact check [487] (add b7 (add b8 (add b13 (add b18 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : Covers (walk [911]) := by
  have b20 := check (via12241x5 [524287]) empty (by decide +kernel)
  have b21 := check (via12241x5 [391711]) empty (by decide +kernel)
  have b22 := check (via12241x5 []) (add b20 (add b21 empty)) (by decide +kernel)
  have b23 := check [911, 1531, 3061, 3643] (add b22 empty) (by decide +kernel)
  have b24 := check (via131071x3 [391711]) empty (by decide +kernel)
  have b25 := check (via131071x3 [524287, 1048447]) empty (by decide +kernel)
  have b26 := check (via131071x3 [524287]) (add b25 empty) (by decide +kernel)
  have b27 := check (via131071x3 []) (add b24 (add b26 empty)) (by decide +kernel)
  have b28 := check [911, 1531, 3061, 5503, 6121, 8191, 11743] (add b27 empty) (by decide +kernel)
  have b29 := check [911, 1531, 3061] (add b23 (add b28 empty)) (by decide +kernel)
  have b30 := check [911, 1531, 1951, 3643] empty (by decide +kernel)
  have b31 := check (via131071x7 [524287, 770047, 4194271, 33554167]) empty (by decide +kernel)
  have b32 := check (via131071x7 [524287, 770047]) (add b31 empty) (by decide +kernel)
  have b33 := check (via131071x7 []) (add b32 empty) (by decide +kernel)
  have b34 := check [911, 1531, 1951, 5503, 8191, 15607] empty (by decide +kernel)
  have b35 := check (via16381x4 [131071, 524287, 3135487]) empty (by decide +kernel)
  have b36 := check (via16381x4 [131071, 524287, 4194271, 16777183]) empty (by decide +kernel)
  have b37 := check (via16381x4 []) (add b35 (add b36 empty)) (by decide +kernel)
  exact check [911] (add b29 (add b30 (add b33 (add b34 (add b37 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : Covers (walk [563]) := by
  have b39 := check [563, 1951, 5503, 8191, 9007, 131071, 249727] empty (by decide +kernel)
  have b40 := check [563, 1951, 5503, 8191, 9007] (add b39 empty) (by decide +kernel)
  have b41 := check [563, 1951, 5503] (add b40 empty) (by decide +kernel)
  have b42 := check (via144103x2 [372871]) empty (by decide +kernel)
  have b43 := check (via144103x2 []) (add b42 empty) (by decide +kernel)
  have b44 := check [563, 1951] (add b41 (add b43 empty)) (by decide +kernel)
  have b45 := check (via8191x10 [9007, 20983]) empty (by decide +kernel)
  have b46 := check (via8191x10 [9007, 18013, 262111]) empty (by decide +kernel)
  have b47 := check (via8191x10 [9007, 18013]) (add b46 empty) (by decide +kernel)
  have b48 := check (via8191x10 [9007]) (add b45 (add b47 empty)) (by decide +kernel)
  have b49 := check (via8191x10 [11743, 20983]) empty (by decide +kernel)
  have b50 := check (via8191x10 []) (add b48 (add b49 empty)) (by decide +kernel)
  exact check [563] (add b44 (add b50 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
  have b52 := check (via524287x0 [1048573, 4194271, 7313407, 14626813, 33554167]) empty (by decide +kernel)
  have b53 := check (via524287x0 [1048573]) (add b52 empty) (by decide +kernel)
  have b54 := check (via524287x0 [786271, 12534271, 16777183, 67108351]) empty (by decide +kernel)
  have b55 := check [1531, 1951, 3061] (add b53 (add b54 empty)) (by decide +kernel)
  have b56 := check [1531, 1951, 2063, 3061, 3571, 6121, 8191, 11743, 12241, 131071, 262111] empty (by decide +kernel)
  have b57 := check [1531, 1951] (add b55 (add b56 empty)) (by decide +kernel)
  have b58 := check (via8191x6 [12241]) empty (by decide +kernel)
  have b59 := check (via8191x6 [11743, 12241, 29167, 131071, 391711]) empty (by decide +kernel)
  have b60 := check (via8191x6 [11743, 12241, 29167]) (add b59 empty) (by decide +kernel)
  have b61 := check [1531] (add b57 (add b58 (add b60 empty))) (by decide +kernel)
  have b62 := check (via3061x9 [6121]) empty (by decide +kernel)
  have b63 := check (via3061x9 [3571]) empty (by decide +kernel)
  have b64 := check (via3061x9 [5503, 6091]) empty (by decide +kernel)
  have b65 := check (via3061x9 [5503, 6121, 8191, 12241, 97927, 131071, 249727]) empty (by decide +kernel)
  have b66 := check (via3061x9 [6091, 6121, 11743]) empty (by decide +kernel)
  have b67 := check [1523, 1531, 1951] (add b62 (add b63 (add b64 (add b65 (add b66 empty))))) (by decide +kernel)
  have b68 := check [1523] (add b67 empty) (by decide +kernel)
  have b69 := check [761, 1531, 1951, 8191, 11743, 48991, 131071, 262111] empty (by decide +kernel)
  have b70 := check [761, 1531, 1951] (add b69 empty) (by decide +kernel)
  have b71 := check [761, 1531, 3061, 6121, 8191, 12241, 24481] empty (by decide +kernel)
  have b72 := check [761, 1531, 3061, 6121, 8191] (add b71 empty) (by decide +kernel)
  have b73 := check [761] (add b70 (add b72 empty)) (by decide +kernel)
  have b74 := check [1031, 1531, 3061] empty (by decide +kernel)
  have b75 := check [1031, 1531, 1951, 3061, 6121, 12241, 131071, 249727] empty (by decide +kernel)
  have b76 := check [1031, 1531, 1951, 3061, 6121, 12241] (add b75 empty) (by decide +kernel)
  have b77 := check [1031, 1531, 1951, 3061] (add b76 empty) (by decide +kernel)
  have b78 := check [1031] (add b74 (add b77 empty)) (by decide +kernel)
  have b79 := check [1951] empty (by decide +kernel)
  have b80 := check [1823] empty (by decide +kernel)
  have allRoots := (add b19 (add b38 (add b51 (add b61 (add b68 (add b73 (add b78 (add b79 (add b80 empty)))))))))
  intro p hp high residue far T allowed balance st member inv
  exact allRoots st member p hp high residue far T allowed balance inv

end Window367GH4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := Window367GH4.solved
