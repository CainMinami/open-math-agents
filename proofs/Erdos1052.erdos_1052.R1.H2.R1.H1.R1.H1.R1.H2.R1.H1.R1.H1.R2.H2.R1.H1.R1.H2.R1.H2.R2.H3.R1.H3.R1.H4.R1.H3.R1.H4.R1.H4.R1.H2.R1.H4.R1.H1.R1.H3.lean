import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Group 3 of the four-way split. Each node checks its exact frontier in the kernel.
All paths start at the original state through 751. -/
namespace Retry383Forest3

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
private theorem b61 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,55897]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : No37Window383.Covers (walk [1471,1531,3061,9011]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : No37Window383.Covers (walk [1471,1531,5843]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b66 : No37Window383.Covers (walk [1471,1823]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b68 : No37Window383.Covers (walk [1471,2297]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b70 : No37Window383.Covers (walk [2063]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b135 : No37Window383.Covers (walk [1471,1523,1531]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b134 : No37Window383.Covers (walk [1471,1523]) :=
  No37Window383.of_check (extend b135 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b138 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,9803]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b142 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,33023]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b149 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,262111]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b150 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,456607]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b156 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048447,1994623,6152191,12050431]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b155 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048447,1994623,6152191]) :=
  No37Window383.of_check (extend b156 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b157 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048447,1994623,4194271,16777183]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b154 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048447,1994623]) :=
  No37Window383.of_check (extend b155 (extend b157 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b158 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048447,2096893,6152191]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b153 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048447]) :=
  No37Window383.of_check (extend b154 (extend b158 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b161 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048573,1994623,6152191,12050431,24100861]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b162 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048573,1994623,6152191,12050431,49217527]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b160 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048573,1994623,6152191,12050431]) :=
  No37Window383.of_check (extend b161 (extend b162 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b159 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048573,1994623,6152191]) :=
  No37Window383.of_check (extend b160 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b163 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271,1048573,1994623,4194271]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b152 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,786271]) :=
  No37Window383.of_check (extend b153 (extend b159 (extend b163 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b165 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,699007,1048447]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b166 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,699007,1048573]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b164 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,699007]) :=
  No37Window383.of_check (extend b165 (extend b166 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b168 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,1048447,1048573,1994623,4194271]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b167 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287,1048447,1048573,1994623]) :=
  No37Window383.of_check (extend b168 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b151 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071,524287]) :=
  No37Window383.of_check (extend b152 (extend b164 (extend b167 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b148 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583,24571,131071]) :=
  No37Window383.of_check (extend b149 (extend b150 (extend b151 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b147 : No37Window383.Covers (walk [1471,1531,3061,6143,8191,15583]) :=
  No37Window383.of_check (extend b148 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b146 : No37Window383.Covers (walk [1471,1531,3061,6143]) :=
  No37Window383.of_check (extend b147 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b170 : No37Window383.Covers (walk [1523,1531,5503]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b171 : No37Window383.Covers (walk [1523,1531,3061,5503]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b173 : No37Window383.Covers (walk [1523,1531,3061,6121,8191,12241]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b174 : No37Window383.Covers (walk [1523,1531,3061,6121,8191,15583,15823]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b172 : No37Window383.Covers (walk [1523,1531,3061,6121]) :=
  No37Window383.of_check (extend b173 (extend b174 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b176 : No37Window383.Covers (walk [1523,1531,3061,6091,6121]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b178 : No37Window383.Covers (walk [1523,1531,3061,6091,8191,15583,16381]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b177 : No37Window383.Covers (walk [1523,1531,3061,6091,8191,15583]) :=
  No37Window383.of_check (extend b178 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b175 : No37Window383.Covers (walk [1523,1531,3061,6091]) :=
  No37Window383.of_check (extend b176 (extend b177 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b179 : No37Window383.Covers (walk [1523,1531,3061,6007,8191]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b169 : No37Window383.Covers (walk [1523]) :=
  No37Window383.of_check (extend b170 (extend b171 (extend b172 (extend b175 (extend b179 nilClosed))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b193 : No37Window383.Covers (walk [1471,1531,3061,6007,6121,15583,131071,1994623,12050431,24100861]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b192 : No37Window383.Covers (walk [1471,1531,3061,6007,6121,15583,131071,1994623,12050431]) :=
  No37Window383.of_check (extend b193 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b194 : No37Window383.Covers (walk [1471,1531,3061,6007,6121,15583,131071,1994623,8096383]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b191 : No37Window383.Covers (walk [1471,1531,3061,6007,6121,15583,131071,1994623]) :=
  No37Window383.of_check (extend b192 (extend b194 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b190 : No37Window383.Covers (walk [1471,1531,3061,6007,6121,15583,131071]) :=
  No37Window383.of_check (extend b191 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b189 : No37Window383.Covers (walk [1471,1531,3061,6007,6121]) :=
  No37Window383.of_check (extend b190 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b188 : No37Window383.Covers (walk [1471,1531,3061,6007]) :=
  No37Window383.of_check (extend b189 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b196 : No37Window383.Covers (walk [761,1531]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b195 : No37Window383.Covers (walk [761]) :=
  No37Window383.of_check (extend b196 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b199 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,9011]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b203 : No37Window383.Covers (walk [1471,1531,6007]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b245 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,15583,28537,131071,262111,524221,524287,913183]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b246 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,15583,28537,131071,262111,524221,524287,783487]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b244 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,15583,28537,131071,262111,524221]) :=
  No37Window383.of_check (extend b245 (extend b246 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b247 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,15583,28537,131071,262111,524287,699007]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b243 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,15583,28537,131071,262111]) :=
  No37Window383.of_check (extend b244 (extend b247 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b248 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,15583,28537,131071,196583]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b242 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,15583,28537,131071]) :=
  No37Window383.of_check (extend b243 (extend b248 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b241 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,15583,28537]) :=
  No37Window383.of_check (extend b242 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b240 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,15583]) :=
  No37Window383.of_check (extend b241 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b259 : No37Window383.Covers (walk [1471,1531,3061,8191]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b263 : No37Window383.Covers (walk [1471,1531,3061,6121,15583]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 :=
  (extend b61 (extend b62 (extend b64 (extend b66 (extend b68 (extend b70 (extend b134 (extend b138 (extend b142 (extend b146 (extend b169 (extend b188 (extend b195 (extend b199 (extend b203 (extend b240 (extend b259 (extend b263 nilClosed))))))))))))))))))

end Computation

end Retry383Forest3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := Retry383Forest3.closed
