import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! H3 under the exact window through 367 and 487, with 1 initial state.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Window367AH3

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 1.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1101137736754003968, 688469534086793513, [563, 487, 367, 127, 43, 19], 563, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem add {s : State} {xs : List State} (h : Covers s)
    (hs : ∀ t ∈ xs, Covers t) : ∀ t ∈ s :: xs, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

private theorem check : type_of% @No37Window367.of_check := @No37Window367.of_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  have b0 : Covers (walk [911]) := check empty (by decide +kernel)
  have b1 : Covers (walk [761]) := check empty (by decide +kernel)
  have b2 : Covers (walk [733, 8191, 131071, 195071]) := check empty (by decide +kernel)
  have b3 : Covers (walk [733, 8191, 131071, 262111, 524221, 524287, 699007]) := check empty (by decide +kernel)
  have b4 : Covers (walk [733, 8191, 131071, 262111, 524221]) := check (add b3 empty) (by decide +kernel)
  have b5 : Covers (walk [733, 8191, 131071, 262111]) := check (add b4 empty) (by decide +kernel)
  have b6 : Covers (walk [733, 8191, 131071, 252151, 262111, 524287]) := check empty (by decide +kernel)
  have b7 : Covers (walk [733, 8191, 131071]) := check (add b2 (add b5 (add b6 empty))) (by decide +kernel)
  have b8 : Covers (walk [733, 8191]) := check (add b7 empty) (by decide +kernel)
  have b9 : Covers (walk []) := check (add b0 (add b1 (add b8 empty))) (by decide +kernel)
  have allRoots := (add b9 empty)
  intro p hp high residue far T allowed balance st member inv
  exact allRoots st member p hp high residue far T allowed balance inv

end Window367AH3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := Window367AH3.solved
