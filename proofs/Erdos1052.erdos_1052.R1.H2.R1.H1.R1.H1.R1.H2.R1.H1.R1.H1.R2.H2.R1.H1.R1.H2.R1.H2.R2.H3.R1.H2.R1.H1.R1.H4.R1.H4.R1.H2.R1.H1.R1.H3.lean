import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/- The frontier is inferred from the proofs of its entries. -/
namespace FrontierG1H3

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
private theorem b0 : No43Via4773367.Covers (174721734235306622047674698349860470238177155816726233544435704004608, 109078140579948808410286016955952955685940301228206120442385349570697, [783421, 524287, 131071, 70457, 9343, 3967, 127, 47, 11], 783421, 6) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : No43Via4773367.Covers (77355436650711129496224445886123060568446202422130039495783899725824, 48292650648042680866760469284568094911878229215677551459577894071997, [770047, 524287, 131071, 126943, 97927, 11743, 9343, 127, 11], 770047, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : No43Via4773367.Covers (191603362824587333452591706934551105439341434907054309376, 119617499810285078133994088864387669895530260838859779773, [131071, 126943, 97927, 11743, 9343, 127, 47, 11], 131071, 5) := by
  refine No43Via4773367.of_check (addCase b1 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : No43Via4773367.Covers (14927473740942489940376841659439250321793089536, 9319350757220954463045435752377014845713607269, [126943, 12241, 11743, 9343, 127, 47, 11], 126943, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No43Via4773367.Covers (8285227697562121535630447359786761872738353152, 5172506528926500780687334211458901514730576931, [70457, 12241, 9343, 3967, 127, 47, 11], 70457, 6) := by
  refine No43Via4773367.of_check (addCase b0 noCases) ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No43Via4773367.Covers (10012858861588452369926044796716056576, 6251695824198552589493600733505561381, [12241, 9343, 3967, 367, 127, 47, 11], 12241, 5) := by
  refine No43Via4773367.of_check noCases ?_
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No43Via4773367.Covers (817910379152789770456301649788928, 510717737455971945878081915979541, [9343, 6121, 3967, 367, 127, 47, 11], 9343, 5) := by
  refine No43Via4773367.of_check (addCase b5 (addCase b3 (addCase b4 (addCase b2 noCases)))) ?_
  decide +kernel

theorem doneCases : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro p hp high residue far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  exact b6 p hp high residue far T allowed balance inv

end FrontierG1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := FrontierG1H3.doneCases
