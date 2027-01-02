import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! H4 under the exact window through 367 and 487, with 8 initial states.
Paths are closed numeric expressions. Each frontier is certified by its children. -/
open private No37Window367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace Window367AH4

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := No37Window367.Covers s

-- For these paths the 3-adic valuation of r+1 is at most 2.
private def advance (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 9 = 0 then 2 else if (r+1) % 3 = 0 then 1 else 0))

private def walk (path : List ℕ) : State :=
  path.foldl advance (1952371873677312, 1222858852729651, [487, 367, 127, 47, 43, 19], 487, 4)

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
theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
  have b0 : Covers (walk [751, 761, 5503, 6007, 8191, 11743, 15583]) := check empty (by decide +kernel)
  have b1 : Covers (walk [751, 761]) := check (add b0 empty) (by decide +kernel)
  have b2 : Covers (walk [751, 911, 3643, 5503, 6143]) := check empty (by decide +kernel)
  have b3 : Covers (walk [751, 911, 3643, 5503, 6007]) := check empty (by decide +kernel)
  have b4 : Covers (walk [751, 911, 3643, 5503]) := check (add b2 (add b3 empty)) (by decide +kernel)
  have b5 : Covers (walk [751, 911, 3643]) := check (add b4 empty) (by decide +kernel)
  have b6 : Covers (walk [751, 911]) := check (add b5 empty) (by decide +kernel)
  have b7 : Covers (walk [751]) := check (add b1 (add b6 empty)) (by decide +kernel)
  have b8 : Covers (walk [683]) := check empty (by decide +kernel)
  have b9 : Covers (walk [761]) := check empty (by decide +kernel)
  have b10 : Covers (walk [911]) := check empty (by decide +kernel)
  have b11 : Covers (walk [1031]) := check empty (by decide +kernel)
  have b12 : Covers (walk [1151]) := check empty (by decide +kernel)
  have b13 : Covers (walk [1367]) := check empty (by decide +kernel)
  have b14 : Covers (walk [773]) := check empty (by decide +kernel)
  have allRoots := (add b7 (add b8 (add b9 (add b10 (add b11 (add b12 (add b13 (add b14 empty))))))))
  intro p hp high residue far T allowed balance st member inv
  exact allRoots st member p hp high residue far T allowed balance inv

end Window367AH4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := Window367AH4.solved
