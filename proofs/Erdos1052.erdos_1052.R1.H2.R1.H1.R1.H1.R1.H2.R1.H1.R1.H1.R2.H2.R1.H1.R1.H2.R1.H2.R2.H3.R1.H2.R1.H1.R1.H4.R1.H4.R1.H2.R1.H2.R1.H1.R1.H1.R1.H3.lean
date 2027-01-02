import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Group 3 of the four-way split. Each node checks its exact frontier in the kernel.
All paths start at the original 131071 state, except the independent singleton roots. -/
namespace A2Forest3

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
private theorem b36 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,519962623,738197503]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,519962623,738196051]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,519962623,763576831]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,519962623]) :=
  No43Via4773367.of_check (extend b36 (extend b37 (extend b38 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,275764147]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,438906367]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,372675847]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,303792127]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,421000051]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183,738197503]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16777183]) :=
  No43Via4773367.of_check (extend b35 (extend b39 (extend b40 (extend b41 (extend b42 (extend b43 (extend b44 nilClosed))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16121887,738197503]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16121887,805304831]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,16121887]) :=
  No43Via4773367.of_check (extend b46 (extend b47 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,33292033]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,24373247]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,38273023,67108351]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,38273023]) :=
  No43Via4773367.of_check (extend b51 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367,37067647,67108351]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6267367]) :=
  No43Via4773367.of_check (extend b34 (extend b45 (extend b48 (extend b49 (extend b50 (extend b52 nilClosed)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6290681]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,6971791]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : No43Via4773367.Covers (walk [391711,524287,783421,1048447,16121887]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : No43Via4773367.Covers (walk [391711,524287,783421,1048447]) :=
  No43Via4773367.of_check (extend b33 (extend b53 (extend b54 (extend b55 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : No43Via4773367.Covers (walk [391711,524287,783421,2792767]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : No43Via4773367.Covers (walk [391711,524287,783421,2066767]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : No43Via4773367.Covers (walk [391711,524287,1811567]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b80 : No43Via4773367.Covers (walk [391711,524287,3100151]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b101 : No43Via4773367.Covers (walk [391711,524287,1742947]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b106 : No43Via4773367.Covers (walk [391711,524287,770047,1048573,6291437,37067647]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b105 : No43Via4773367.Covers (walk [391711,524287,770047,1048573,6291437]) :=
  No43Via4773367.of_check (extend b106 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b109 : No43Via4773367.Covers (walk [391711,524287,770047,1048573,5766463,67108351,112426861]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b108 : No43Via4773367.Covers (walk [391711,524287,770047,1048573,5766463,67108351]) :=
  No43Via4773367.of_check (extend b109 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b110 : No43Via4773367.Covers (walk [391711,524287,770047,1048573,5766463,38273023]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : No43Via4773367.Covers (walk [391711,524287,770047,1048573,5766463]) :=
  No43Via4773367.of_check (extend b108 (extend b110 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b112 : No43Via4773367.Covers (walk [391711,524287,770047,1048573,5722111,38273023,2147483647]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b111 : No43Via4773367.Covers (walk [391711,524287,770047,1048573,5722111,38273023]) :=
  No43Via4773367.of_check (extend b112 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b104 : No43Via4773367.Covers (walk [391711,524287,770047,1048573]) :=
  No43Via4773367.of_check (extend b105 (extend b107 (extend b111 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b113 : No43Via4773367.Covers (walk [391711,524287,770047,1714477]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b116 : No43Via4773367.Covers (walk [391711,524287,770047,1048447,5722111,67108351]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b117 : No43Via4773367.Covers (walk [391711,524287,770047,1048447,5722111,38273023,2929720831,51342344191]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b115 : No43Via4773367.Covers (walk [391711,524287,770047,1048447,5722111]) :=
  No43Via4773367.of_check (extend b116 (extend b117 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b118 : No43Via4773367.Covers (walk [391711,524287,770047,1048447,6290681]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b114 : No43Via4773367.Covers (walk [391711,524287,770047,1048447]) :=
  No43Via4773367.of_check (extend b115 (extend b118 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b103 : No43Via4773367.Covers (walk [391711,524287,770047]) :=
  No43Via4773367.of_check (extend b104 (extend b113 (extend b114 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : No43Via4773367.Covers (walk [391711,524287,905783]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b125 : No43Via4773367.Covers (walk [391711,524287,1048573]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b129 : No43Via4773367.Covers (walk [391711,524287,616703]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b142 : No43Via4773367.Covers (walk [391711,1048447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b148 : No43Via4773367.Covers (walk [391711,563663]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b152 : No43Via4773367.Covers (walk [391711,536447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b188 : No43Via4773367.Covers (walk [905783]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b211 : No43Via4773367.Covers (walk [658751]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b218 : No43Via4773367.Covers (walk [301927]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b222 : No43Via4773367.Covers (walk [149503]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b226 : No43Via4773367.Covers (42054309687111990817658578872168656817837047808,26254615969688156569885098106464339979254316033,[407923,12241,11743,8191,3967,47],407923,5) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b230 : No43Via4773367.Covers (12020996906185089500869646778793721856,7505562806110861956141107364616856471,[16763,8191,6121,3967,367,73,47],16763,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 :=
  (extend b32 (extend b66 (extend b72 (extend b76 (extend b80 (extend b101 (extend b103 (extend b121 (extend b125 (extend b129 (extend b142 (extend b148 (extend b152 (extend b188 (extend b211 (extend b218 (extend b222 (extend b226 (extend b230 nilClosed)))))))))))))))))))

end Computation

end A2Forest3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := A2Forest3.closed
