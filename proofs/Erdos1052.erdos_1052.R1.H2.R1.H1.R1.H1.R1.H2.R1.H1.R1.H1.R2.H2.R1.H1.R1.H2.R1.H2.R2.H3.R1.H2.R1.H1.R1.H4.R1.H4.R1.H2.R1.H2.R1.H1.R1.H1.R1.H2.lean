import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Group 2 of the four-way split. Each node checks its exact frontier in the kernel.
All paths start at the original 131071 state, except the independent singleton roots. -/
namespace A2Forest2

open private No43Via4773367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

private abbrev State := Nat × Nat × List Nat × Nat × Nat

private def step (s : State) (r : Nat) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (xs : List Nat) : State := xs.foldl step
  (13512670201579565949667450922066096102282625024,8435951808951680512673739146634015501506025541,[131071,12241,11743,8191,3967,127,73,47,11],131071,5)

private theorem nilClosed :
    ∀ t ∈ ([] : List (Nat × Nat × List Nat × Nat × Nat)), No43Via4773367.Covers t := by
  intro t h
  exact (List.not_mem_nil h).elim

private theorem extend {s : Nat × Nat × List Nat × Nat × Nat}
    {ss : List (Nat × Nat × List Nat × Nat × Nat)}
    (hs : No43Via4773367.Covers s) (ht : ∀ t ∈ ss, No43Via4773367.Covers t) :
    ∀ t ∈ s :: ss, No43Via4773367.Covers t := by
  intro t h
  rcases List.mem_cons.mp h with rfl | h'
  · exact hs
  · exact ht t h'

section Computation

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,16121887,738197503]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,16121887,1203334463]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,16121887]) :=
  No43Via4773367.of_check (extend b7 (extend b8 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,24966167]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,37067647,67108351,74135293,200555743,536866807]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,37067647,67108351,74135293]) :=
  No43Via4773367.of_check (extend b13 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,37067647,67108351]) :=
  No43Via4773367.of_check (extend b12 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,37067647]) :=
  No43Via4773367.of_check (extend b11 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,24373247]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,38273023,67108351,93168961]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,38273023,67108351,98554111,197108221]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,38273023,67108351]) :=
  No43Via4773367.of_check (extend b17 (extend b18 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,38273023,46137211]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,38273023]) :=
  No43Via4773367.of_check (extend b16 (extend b19 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,33292033,38273023]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,33292033]) :=
  No43Via4773367.of_check (extend b21 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,37604201]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,41147471]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,46137211,67108351]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,46137211]) :=
  No43Via4773367.of_check (extend b25 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367,49938431]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6267367]) :=
  No43Via4773367.of_check (extend b6 (extend b9 (extend b10 (extend b14 (extend b15 (extend b20 (extend b22 (extend b23 (extend b24 (extend b26 nilClosed)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,6291437]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : No43Via4773367.Covers (walk [391711,524287,783421,1048573,5722111]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No43Via4773367.Covers (walk [391711,524287,783421,1048573]) :=
  No43Via4773367.of_check (extend b5 (extend b27 (extend b28 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : No43Via4773367.Covers (walk [391711,524287,783421,4324847]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : No43Via4773367.Covers (walk [391711,524287,783421,4194271]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : No43Via4773367.Covers (walk [391711,524287,783421,3289087]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : No43Via4773367.Covers (walk [391711,524287,783421,905783]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : No43Via4773367.Covers (walk [391711,524287,783421,1155071]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : No43Via4773367.Covers (walk [391711,524287,783421,3145721]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b79 : No43Via4773367.Covers (walk [391711,524287,3022853]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b100 : No43Via4773367.Covers (walk [391711,524287,787907]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b120 : No43Via4773367.Covers (walk [391711,524287,1155071]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : No43Via4773367.Covers (walk [391711,524287,786431]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b128 : No43Via4773367.Covers (walk [391711,524287,794111]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b132 : No43Via4773367.Covers (walk [391711,770047,786431]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b135 : No43Via4773367.Covers (walk [391711,770047,783421,1048447,2031103,5722111]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b136 : No43Via4773367.Covers (walk [391711,770047,783421,1048447,2031103,4194271,16248823,33554167]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b134 : No43Via4773367.Covers (walk [391711,770047,783421,1048447,2031103]) :=
  No43Via4773367.of_check (extend b135 (extend b136 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b138 : No43Via4773367.Covers (walk [391711,770047,783421,1048447,2096893,4194271]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b137 : No43Via4773367.Covers (walk [391711,770047,783421,1048447,2096893]) :=
  No43Via4773367.of_check (extend b138 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b139 : No43Via4773367.Covers (walk [391711,770047,783421,1048447,1714477]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b133 : No43Via4773367.Covers (walk [391711,770047,783421,1048447]) :=
  No43Via4773367.of_check (extend b134 (extend b137 (extend b139 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b131 : No43Via4773367.Covers (walk [391711,770047]) :=
  No43Via4773367.of_check (extend b132 (extend b133 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b141 : No43Via4773367.Covers (walk [391711,786431]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b145 : No43Via4773367.Covers (walk [391711,905783]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b151 : No43Via4773367.Covers (walk [391711,616703]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b187 : No43Via4773367.Covers (walk [794111]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b210 : No43Via4773367.Covers (walk [616703]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b214 : No43Via4773367.Covers (walk [786431]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b217 : No43Via4773367.Covers (walk [288767,524287,1048447,2096893]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b216 : No43Via4773367.Covers (walk [288767,524287,1048447]) :=
  No43Via4773367.of_check (extend b217 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b215 : No43Via4773367.Covers (walk [288767]) :=
  No43Via4773367.of_check (extend b216 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b221 : No43Via4773367.Covers (walk [195071]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b225 : No43Via4773367.Covers (13295951123507750508537639618968813568,8301654834343583578644172979022915697,[18541,8191,6121,3967,367,47,11],18541,5) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b229 : No43Via4773367.Covers (324590390539696108666757751786494591238144,202654426515035326239100692695605924972133,[38543,11743,8191,6121,3967,127,47],38543,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (extend b4 (extend b30 (extend b56 (extend b59 (extend b65 (extend b71 (extend b75 (extend b79 (extend b100 (extend b120 (extend b124 (extend b128 (extend b131 (extend b141 (extend b145 (extend b151 (extend b187 (extend b210 (extend b214 (extend b215 (extend b221 (extend b225 (extend b229 nilClosed)))))))))))))))))))))))

end Computation

end A2Forest2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := A2Forest2.closed
