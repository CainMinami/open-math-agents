import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/- The frontier is inferred from the proofs of its entries. -/
namespace FrontierG2H4

open private No43Via4773367.Covers No43Via4773367.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

private theorem noCases :
    ∀ s ∈ ([] : List (ℕ × ℕ × List ℕ × ℕ × ℕ)), No43Via4773367.Covers s := by
  simp

private theorem addCase {s : ℕ × ℕ × List ℕ × ℕ × ℕ} {rest : List (ℕ × ℕ × List ℕ × ℕ × ℕ)}
    (hs : No43Via4773367.Covers s) (hr : ∀ z ∈ rest, No43Via4773367.Covers z) :
    ∀ z ∈ s :: rest, No43Via4773367.Covers z := by
  intro z hz
  rcases List.mem_cons.mp hz with h | h
  · subst z
    exact hs
  · exact hr z h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b0 : No43Via4773367.Covers (6986319064242768706535424, 4362375561714534990803771, [8191, 761, 751, 743, 367, 73, 11], 8191, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : No43Via4773367.Covers (1488283477475328, 931883306635171, [743, 367, 127, 73, 47, 11], 743, 5) := by
  refine No43Via4773367.of_check (addCase b0 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : No43Via4773367.Covers (68888441563321990426581270528, 43017865694533337641216462499, [4817, 3967, 3061, 367, 127, 47], 4817, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : No43Via4773367.Covers (117130368054531703108043538432, 73149125576899017774383235277, [8191, 3967, 3061, 367, 127, 73, 47, 11], 8191, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No43Via4773367.Covers (4669542988784030711808, 2917486690055192718727, [3967, 1531, 367, 127, 73, 47, 11], 3967, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No43Via4773367.Covers (1071581641865202522466400342114304, 669131523514776045113304156427867, [12241, 3967, 367, 127, 73, 47, 11], 12241, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No43Via4773367.Covers (29518741949226739694567424, 18439406497831867349226931, [8191, 3061, 367, 127, 73, 47, 31, 11], 8191, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : No43Via4773367.Covers (22355258185180992805797888, 13964062813582111240050623, [6203, 3061, 367, 127, 73, 31], 6203, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : No43Via4773367.Covers (1524290335801344, 954459214467517, [761, 367, 73, 47, 31, 11], 761, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : No43Via4773367.Covers (1765200222574608384, 1103398749523012547, [2297, 367, 127, 73, 47, 31, 11], 2297, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : No43Via4773367.Covers (1467406848899547058211626804051968, 916318252485760219282274125823081, [16763, 6121, 3967, 367, 73, 47], 16763, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : No43Via4773367.Covers (30441202635140075310022656, 19015708300230226284815027, [8447, 3061, 367, 127, 73, 47, 31], 8447, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

theorem doneCases : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  exact (addCase b1 (addCase b2 (addCase b3 (addCase b4 (addCase b5 (addCase b6 (addCase b7 (addCase b8 (addCase b9 (addCase b10 (addCase b11 noCases))))))))))) st member p hp high residue far T allowed balance inv

end FrontierG2H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := FrontierG2H4.doneCases
