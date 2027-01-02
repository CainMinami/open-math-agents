import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Group 4 of the four-way split. Each node checks its exact frontier in the kernel.
All paths start at the original state through 751. -/
namespace Retry383Forest4

open private No37Window383.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1

private abbrev State := Nat × Nat × List Nat × Nat × Nat

private def step (s : State) (r : Nat) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (xs : List Nat) : State := xs.foldl step
  (1532017720701222912,958404796695334349,[751,487,383,127,43,23,19],751,5)

private theorem nilClosed :
    ∀ t ∈ ([] : List (Nat × Nat × List Nat × Nat × Nat)), No37Window383.Covers t := by
  intro t h
  exact (List.not_mem_nil h).elim

private theorem extend {s : Nat × Nat × List Nat × Nat × Nat}
    {ss : List (Nat × Nat × List Nat × Nat × Nat)}
    (hs : No37Window383.Covers s) (ht : ∀ t ∈ ss, No37Window383.Covers t) :
    ∀ t ∈ s :: ss, No37Window383.Covers t := by
  intro t h
  rcases List.mem_cons.mp h with rfl | h'
  · exact hs
  · exact ht t h'

section Computation

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : No37Window383.Covers (walk [1471,1531,3061,9803]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b65 : No37Window383.Covers (walk [1471,1531,6143]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b67 : No37Window383.Covers (walk [1471,2063]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b69 : No37Window383.Covers (walk [1823]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b71 : No37Window383.Covers (walk [2207]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b137 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,16381,28537]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b136 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,16381]) :=
  No37Window383.of_check (extend b137 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b139 : No37Window383.Covers (walk [1471,1531,3061,5843]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b143 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,46751]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b184 : No37Window383.Covers (walk [1471,1531,3061,5503,8191,15583,55897,131071,262111]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b183 : No37Window383.Covers (walk [1471,1531,3061,5503,8191,15583,55897]) :=
  No37Window383.of_check (extend b184 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b185 : No37Window383.Covers (walk [1471,1531,3061,5503,8191,15583,58367]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b182 : No37Window383.Covers (walk [1471,1531,3061,5503,8191,15583]) :=
  No37Window383.of_check (extend b183 (extend b185 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b187 : No37Window383.Covers (walk [1471,1531,3061,5503,8191,16381,46751,131071,187003,524287,1048573]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b186 : No37Window383.Covers (walk [1471,1531,3061,5503,8191,16381,46751]) :=
  No37Window383.of_check (extend b187 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b181 : No37Window383.Covers (walk [1471,1531,3061,5503,8191]) :=
  No37Window383.of_check (extend b182 (extend b186 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b180 : No37Window383.Covers (walk [1471,1531,3061,5503]) :=
  No37Window383.of_check (extend b181 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b198 : No37Window383.Covers (walk [1103,1531,5503]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b197 : No37Window383.Covers (walk [1103]) :=
  No37Window383.of_check (extend b198 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b200 : No37Window383.Covers (walk [1471,1531,1823]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b204 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,14591]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b211 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048573,1994623,4194271]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b212 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048573,1994623,7446631]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b210 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048573,1994623]) :=
  No37Window383.of_check (extend b211 (extend b212 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b209 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048573]) :=
  No37Window383.of_check (extend b210 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b216 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1397761,1994623,2795521,12050431]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b215 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1397761,1994623,2795521]) :=
  No37Window383.of_check (extend b216 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b214 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1397761,1994623]) :=
  No37Window383.of_check (extend b215 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b213 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1397761]) :=
  No37Window383.of_check (extend b214 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b220 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048447,1994623,4194271,25083391]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b219 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048447,1994623,4194271]) :=
  No37Window383.of_check (extend b220 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b221 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048447,1994623,7446631]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b218 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048447,1994623]) :=
  No37Window383.of_check (extend b219 (extend b221 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b222 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048447,1572607]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b223 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048447,1397761]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b225 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048447,2096893,4194271,12050431]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b224 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048447,2096893,4194271]) :=
  No37Window383.of_check (extend b225 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b217 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287,1048447]) :=
  No37Window383.of_check (extend b218 (extend b222 (extend b223 (extend b224 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b208 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991,131071,524287]) :=
  No37Window383.of_check (extend b209 (extend b213 (extend b217 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b207 : No37Window383.Covers (walk [1471,1531,5503,6007,6143,8191,15583,48991]) :=
  No37Window383.of_check (extend b208 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b206 : No37Window383.Covers (walk [1471,1531,5503,6007]) :=
  No37Window383.of_check (extend b207 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b205 : No37Window383.Covers (walk [1471,1531,5503]) :=
  No37Window383.of_check (extend b206 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b229 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,1048573,1554733]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b230 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,1048573,1572607,1994623,5978143]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b233 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,1048573,1572607,1994623,4194271,12050431,33554167,255311743,1073733343]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b232 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,1048573,1572607,1994623,4194271,12050431,33554167]) :=
  No37Window383.of_check (extend b233 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b231 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,1048573,1572607,1994623,4194271]) :=
  No37Window383.of_check (extend b232 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b234 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,1048573,1572607,1994623,6152191,12050431]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b228 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,1048573]) :=
  No37Window383.of_check (extend b229 (extend b230 (extend b231 (extend b234 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b237 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,699007,1994623,4194271,6152191]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b236 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,699007,1994623]) :=
  No37Window383.of_check (extend b237 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b235 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,699007]) :=
  No37Window383.of_check (extend b236 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b238 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,783487,1994623]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b239 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287,783487,1572607]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b227 : No37Window383.Covers (walk [1471,1531,3061,6121,6143,15583,131071,524287]) :=
  No37Window383.of_check (extend b228 (extend b235 (extend b238 (extend b239 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b226 : No37Window383.Covers (walk [1471,1531,3061,6121,6143]) :=
  No37Window383.of_check (extend b227 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b251 : No37Window383.Covers (walk [1031,1531,6007,8191,15583,16381,65983,131071,524287,3135487]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b252 : No37Window383.Covers (walk [1031,1531,6007,8191,15583,16381,65983,131071,524287,1994623,16777183]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b250 : No37Window383.Covers (walk [1031,1531,6007,8191,15583,16381,65983]) :=
  No37Window383.of_check (extend b251 (extend b252 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b249 : No37Window383.Covers (walk [1031]) :=
  No37Window383.of_check (extend b250 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b255 : No37Window383.Covers (walk [911,1531,6007,8191,131071]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b254 : No37Window383.Covers (walk [911,1531,6007]) :=
  No37Window383.of_check (extend b255 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b256 : No37Window383.Covers (walk [911,1471,3643,131071]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b253 : No37Window383.Covers (walk [911]) :=
  No37Window383.of_check (extend b254 (extend b256 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b260 : No37Window383.Covers (walk [1471,1531,3061,6121,9803]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 :=
  (extend b63 (extend b65 (extend b67 (extend b69 (extend b71 (extend b136 (extend b139 (extend b143 (extend b180 (extend b197 (extend b200 (extend b204 (extend b205 (extend b226 (extend b249 (extend b253 (extend b260 nilClosed)))))))))))))))))

end Computation

end Retry383Forest4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := Retry383Forest4.closed
