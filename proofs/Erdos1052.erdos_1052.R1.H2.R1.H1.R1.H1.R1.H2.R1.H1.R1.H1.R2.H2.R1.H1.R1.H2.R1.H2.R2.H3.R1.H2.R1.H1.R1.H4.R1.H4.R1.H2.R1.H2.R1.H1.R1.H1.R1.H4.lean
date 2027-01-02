import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Group 4 of the four-way split. Each node checks its exact frontier in the kernel.
All paths start at the original 131071 state, except the independent singleton roots. -/
namespace A2Forest4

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
private theorem b57 : No43Via4773367.Covers (walk [391711,524287,783421,3100151]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : No43Via4773367.Covers (walk [391711,524287,783421,4235263]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : No43Via4773367.Covers (walk [391711,524287,783421,1811567]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b73 : No43Via4773367.Covers (walk [391711,524287,783421,2635007]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b77 : No43Via4773367.Covers (walk [391711,524287,2635007]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b83 : No43Via4773367.Covers (walk [391711,524287,1048447,2031103,2096893,4194271,4235263]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b82 : No43Via4773367.Covers (walk [391711,524287,1048447,2031103]) :=
  No43Via4773367.of_check (extend b83 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b87 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,2096893,38273023,46137211]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b86 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,2096893,38273023]) :=
  No43Via4773367.of_check (extend b87 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,2096893,24373247]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,2096893,16121887]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b90 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,2096893,37067647]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b85 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,2096893]) :=
  No43Via4773367.of_check (extend b86 (extend b88 (extend b89 (extend b90 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,4194271,4235263,33554167,33882103]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,4194271,4235263,33554167]) :=
  No43Via4773367.of_check (extend b93 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b91 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,4194271]) :=
  No43Via4773367.of_check (extend b92 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b94 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,2031103]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b96 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,3289087,4194271,519962623]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b95 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573,3289087]) :=
  No43Via4773367.of_check (extend b96 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b84 : No43Via4773367.Covers (walk [391711,524287,1048447,1048573]) :=
  No43Via4773367.of_check (extend b85 (extend b91 (extend b94 (extend b95 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : No43Via4773367.Covers (walk [391711,524287,1048447,1155071]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b81 : No43Via4773367.Covers (walk [391711,524287,1048447]) :=
  No43Via4773367.of_check (extend b82 (extend b84 (extend b97 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b98 : No43Via4773367.Covers (walk [391711,524287,1714477]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b102 : No43Via4773367.Covers (walk [391711,524287,2066767]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : No43Via4773367.Covers (walk [391711,524287,775037]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b126 : No43Via4773367.Covers (walk [391711,524287,563663]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b130 : No43Via4773367.Covers (walk [391711,1155071]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b143 : No43Via4773367.Covers (walk [391711,794111]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b147 : No43Via4773367.Covers (walk [391711,783421,1048447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b146 : No43Via4773367.Covers (walk [391711,783421]) :=
  No43Via4773367.of_check (extend b147 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b149 : No43Via4773367.Covers (walk [391711,407923]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b153 : No43Via4773367.Covers (walk [391711,658751]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b193 : No43Via4773367.Covers (walk [262111,524287,1048573,4235263,1604452351]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b192 : No43Via4773367.Covers (walk [262111,524287,1048573,4235263]) :=
  No43Via4773367.of_check (extend b193 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b194 : No43Via4773367.Covers (walk [262111,524287,1048573,5722111]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b191 : No43Via4773367.Covers (walk [262111,524287,1048573]) :=
  No43Via4773367.of_check (extend b192 (extend b194 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b196 : No43Via4773367.Covers (walk [262111,524287,1566847,4194271]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b198 : No43Via4773367.Covers (walk [262111,524287,1566847,2031103,16777183,2147483647]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b199 : No43Via4773367.Covers (walk [262111,524287,1566847,2031103,16777183,1577046271]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b197 : No43Via4773367.Covers (walk [262111,524287,1566847,2031103,16777183]) :=
  No43Via4773367.of_check (extend b198 (extend b199 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b195 : No43Via4773367.Covers (walk [262111,524287,1566847]) :=
  No43Via4773367.of_check (extend b196 (extend b197 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b200 : No43Via4773367.Covers (walk [262111,524287,2031103]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b201 : No43Via4773367.Covers (walk [262111,524287,1714477]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b190 : No43Via4773367.Covers (walk [262111,524287]) :=
  No43Via4773367.of_check (extend b191 (extend b195 (extend b200 (extend b201 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b203 : No43Via4773367.Covers (walk [262111,524221,1566847]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b202 : No43Via4773367.Covers (walk [262111,524221]) :=
  No43Via4773367.of_check (extend b203 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b205 : No43Via4773367.Covers (walk [262111,391711,4194271]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b204 : No43Via4773367.Covers (walk [262111,391711]) :=
  No43Via4773367.of_check (extend b205 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b207 : No43Via4773367.Covers (walk [262111,770047,786431]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b206 : No43Via4773367.Covers (walk [262111,770047]) :=
  No43Via4773367.of_check (extend b207 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b189 : No43Via4773367.Covers (walk [262111]) :=
  No43Via4773367.of_check (extend b190 (extend b202 (extend b204 (extend b206 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b208 : No43Via4773367.Covers (walk [536447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b212 : No43Via4773367.Covers (walk [775037]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b219 : No43Via4773367.Covers (walk [196583]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b223 : No43Via4773367.Covers (walk [146891]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b227 : No43Via4773367.Covers (236065738574324442666732910390177884536832,147383603498506998152926121914498863163061,[28031,11743,8191,6121,3967,127,47,11],28031,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b231 : No43Via4773367.Covers (17067750439096725143145987391365316608,10656797730015189728456391838289435117,[23801,8191,6121,367,127,73,47,11],23801,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 :=
  (extend b57 (extend b60 (extend b67 (extend b73 (extend b77 (extend b81 (extend b98 (extend b102 (extend b122 (extend b126 (extend b130 (extend b143 (extend b146 (extend b149 (extend b153 (extend b189 (extend b208 (extend b212 (extend b219 (extend b223 (extend b227 (extend b231 nilClosed))))))))))))))))))))))

end Computation

end A2Forest4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := A2Forest4.closed
