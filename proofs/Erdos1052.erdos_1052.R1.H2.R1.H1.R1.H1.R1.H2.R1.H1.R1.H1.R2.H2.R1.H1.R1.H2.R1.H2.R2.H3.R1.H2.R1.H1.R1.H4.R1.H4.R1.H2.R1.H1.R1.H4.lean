import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/- The frontier is inferred from the proofs of its entries. -/
namespace FrontierG1H4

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
private theorem b0 : No43Via4773367.Covers (8684460363326629619722756629561606144, 5422229036445111625834658215895411063, [11743, 8191, 6121, 4091, 127, 73, 47], 11743, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : No43Via4773367.Covers (14744957526395973978292224, 9209572943795650021448831, [4091, 3061, 367, 127, 73, 47], 4091, 6) := by
  refine No43Via4773367.of_check (addCase b0 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : No43Via4773367.Covers (1027990099825595362183091457097728, 641909278705499150213669692748341, [11743, 6121, 3967, 127, 73, 47, 11], 11743, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : No43Via4773367.Covers (22139056461920054770925568, 13828992078644995864522163, [6143, 3061, 367, 127, 73, 47, 31, 11], 6143, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No43Via4773367.Covers (1984377969967104, 1242929147880827, [991, 367, 127, 73, 47, 11], 991, 4) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No43Via4773367.Covers (2068393972727808, 1295606266156301, [1033, 367, 127, 73, 31], 1033, 4) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No43Via4773367.Covers (120790692056235818830169899008, 75435314827013307671861212109, [8447, 3967, 3061, 367, 127, 73, 47], 8447, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : No43Via4773367.Covers (125938022683632231564410093568, 78650268459986527840189617029, [8807, 3967, 3061, 127, 73, 47, 11], 8807, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : No43Via4773367.Covers (133601826062200223857612161024, 83436977202413322313034131021, [9343, 3967, 3061, 367, 127, 47, 11], 9343, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : No43Via4773367.Covers (5669823114909642129408, 3542609877992403157577, [4817, 1531, 367, 127, 47, 31], 4817, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : No43Via4773367.Covers (7230260111665595940864, 4517802051174451442183, [6143, 1531, 367, 127, 73, 47, 31, 11], 6143, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : No43Via4773367.Covers (7300868120568580276224, 4561928393852372179043, [6203, 1531, 367, 127, 73, 31], 6203, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

theorem doneCases : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro p hp high residue far T allowed balance st member inv
  exact (addCase b1 (addCase b2 (addCase b3 (addCase b4 (addCase b5 (addCase b6 (addCase b7 (addCase b8 (addCase b9 (addCase b10 (addCase b11 noCases))))))))))) st member p hp high residue far T allowed balance inv

end FrontierG1H4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := FrontierG1H4.doneCases
