import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Group 1 of the four-way split. Each node checks its exact frontier in the kernel.
All paths start at the original 131071 state, except the independent singleton roots. -/
namespace A2Forest1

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
private theorem b29 : No43Via4773367.Covers (walk [391711,524287,783421,4291583]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : No43Via4773367.Covers (walk [391711,524287,783421,4933631]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : No43Via4773367.Covers (walk [391711,524287,783421,3176447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : No43Via4773367.Covers (walk [391711,524287,783421,2031103,4194271]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : No43Via4773367.Covers (walk [391711,524287,783421,2031103,3145721]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : No43Via4773367.Covers (walk [391711,524287,783421,2031103]) :=
  No43Via4773367.of_check (extend b62 (extend b63 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : No43Via4773367.Covers (walk [391711,524287,783421,1742947]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : No43Via4773367.Covers (walk [391711,524287,783421,3587657]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : No43Via4773367.Covers (walk [391711,524287,783421,1714477,4194271]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : No43Via4773367.Covers (walk [391711,524287,783421,1714477]) :=
  No43Via4773367.of_check (extend b70 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : No43Via4773367.Covers (walk [391711,524287,783421,3022853]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : No43Via4773367.Covers (walk [391711,524287,2792767]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b99 : No43Via4773367.Covers (walk [391711,524287,2031103]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b119 : No43Via4773367.Covers (walk [391711,524287,536447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : No43Via4773367.Covers (walk [391711,524287,658751]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b127 : No43Via4773367.Covers (walk [391711,524287,780287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b140 : No43Via4773367.Covers (walk [391711,775037]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b144 : No43Via4773367.Covers (walk [391711,787907]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b150 : No43Via4773367.Covers (walk [391711,780287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b159 : No43Via4773367.Covers (walk [524287,770047,780287,1048447,1048573,2096893,67108351]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b158 : No43Via4773367.Covers (walk [524287,770047,780287,1048447,1048573,2096893]) :=
  No43Via4773367.of_check (extend b159 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b157 : No43Via4773367.Covers (walk [524287,770047,780287,1048447,1048573]) :=
  No43Via4773367.of_check (extend b158 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b156 : No43Via4773367.Covers (walk [524287,770047,780287]) :=
  No43Via4773367.of_check (extend b157 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b162 : No43Via4773367.Covers (walk [524287,770047,1048447,1048573,1566847,1714477]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b163 : No43Via4773367.Covers (walk [524287,770047,1048447,1048573,1566847,2031103,2096893]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b161 : No43Via4773367.Covers (walk [524287,770047,1048447,1048573,1566847]) :=
  No43Via4773367.of_check (extend b162 (extend b163 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b164 : No43Via4773367.Covers (walk [524287,770047,1048447,1048573,1714477]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b165 : No43Via4773367.Covers (walk [524287,770047,1048447,1048573,2031103,2066767]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b160 : No43Via4773367.Covers (walk [524287,770047,1048447]) :=
  No43Via4773367.of_check (extend b161 (extend b164 (extend b165 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b169 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2096893,46137211]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b170 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2096893,33882067]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b171 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2096893,38273023]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b172 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2096893,37067647]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b173 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2096893,67108351,92263291]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b168 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2096893]) :=
  No43Via4773367.of_check (extend b169 (extend b170 (extend b171 (extend b172 (extend b173 nilClosed))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b176 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2031103,38273023,100278271,2147483647,137422045183]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b175 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2031103,38273023,100278271,2147483647]) :=
  No43Via4773367.of_check (extend b176 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b174 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2031103,38273023]) :=
  No43Via4773367.of_check (extend b175 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b177 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573,2031103,67108351]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b167 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1048573]) :=
  No43Via4773367.of_check (extend b168 (extend b174 (extend b177 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b178 : No43Via4773367.Covers (walk [524287,770047,786431,1048447,1566847,2096893]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b166 : No43Via4773367.Covers (walk [524287,770047,786431,1048447]) :=
  No43Via4773367.of_check (extend b167 (extend b178 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b155 : No43Via4773367.Covers (walk [524287,770047]) :=
  No43Via4773367.of_check (extend b156 (extend b160 (extend b166 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b180 : No43Via4773367.Covers (walk [524287,563663,1048447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b182 : No43Via4773367.Covers (walk [524287,563663,770047,1048447,1048573]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b183 : No43Via4773367.Covers (walk [524287,563663,770047,1048447,1566847]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b181 : No43Via4773367.Covers (walk [524287,563663,770047,1048447]) :=
  No43Via4773367.of_check (extend b182 (extend b183 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b179 : No43Via4773367.Covers (walk [524287,563663]) :=
  No43Via4773367.of_check (extend b180 (extend b181 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b184 : No43Via4773367.Covers (walk [524287,536447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b185 : No43Via4773367.Covers (walk [524287,786431]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b154 : No43Via4773367.Covers (walk [524287]) :=
  No43Via4773367.of_check (extend b155 (extend b179 (extend b184 (extend b185 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b186 : No43Via4773367.Covers (walk [787907]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b209 : No43Via4773367.Covers (walk [563663]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b213 : No43Via4773367.Covers (walk [780287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b220 : No43Via4773367.Covers (walk [407923]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b224 : No43Via4773367.Covers (walk [770047]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b228 : No43Via4773367.Covers (284572397185486999379075289237474710126592,177668985973317040939871092205516431277621,[33791,11743,8191,6121,3967,127,73,47],33791,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (extend b29 (extend b31 (extend b58 (extend b61 (extend b64 (extend b68 (extend b69 (extend b74 (extend b78 (extend b99 (extend b119 (extend b123 (extend b127 (extend b140 (extend b144 (extend b150 (extend b154 (extend b186 (extend b209 (extend b213 (extend b220 (extend b224 (extend b228 nilClosed)))))))))))))))))))))))

end Computation

end A2Forest1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := A2Forest1.closed
