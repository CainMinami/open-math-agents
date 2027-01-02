import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Group 1 of the four-way split. Each node checks its exact frontier in the kernel.
All paths start at the original state through 751. -/
namespace Retry383Forest1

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
private theorem b77 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,262111,524221]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b78 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,262111,524287,6152191]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b80 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,262111,524287,4194271,12050431]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b79 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,262111,524287,4194271]) :=
  No37Window383.of_check (extend b80 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b76 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,262111]) :=
  No37Window383.of_check (extend b77 (extend b78 (extend b79 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b81 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,187003]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b82 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,524287]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b85 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,391711,524287,783421,4194271]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b86 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,391711,524287,783421,6267367]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b87 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,391711,524287,783421,6152191,6267367]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b84 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,391711,524287,783421]) :=
  No37Window383.of_check (extend b85 (extend b86 (extend b87 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b88 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,391711,524287,1048447,2096893]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b83 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071,391711,524287]) :=
  No37Window383.of_check (extend b84 (extend b88 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b75 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,131071]) :=
  No37Window383.of_check (extend b76 (extend b81 (extend b82 (extend b83 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b90 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,187003,391711]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b89 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751,187003]) :=
  No37Window383.of_check (extend b90 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b74 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,46751]) :=
  No37Window383.of_check (extend b75 (extend b89 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b91 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,131071]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b92 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,115823]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b93 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,131063]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b94 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,146891]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b95 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,190753]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b96 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,193757]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b97 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,195071]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b98 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,196583]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b101 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,196583]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b104 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,262111,391711,524287,1048573]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b105 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,262111,391711,524287,783421,16777183]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b103 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,262111,391711]) :=
  No37Window383.of_check (extend b104 (extend b105 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b107 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,262111,524221,524287,1048573]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b106 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,262111,524221]) :=
  No37Window383.of_check (extend b107 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b102 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,262111]) :=
  No37Window383.of_check (extend b103 (extend b106 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b108 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,190753]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b110 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,391711,524287,699007]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b109 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,391711]) :=
  No37Window383.of_check (extend b110 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b111 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071,335381]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b100 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897,131071]) :=
  No37Window383.of_check (extend b101 (extend b102 (extend b108 (extend b109 (extend b111 nilClosed))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b99 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,55897]) :=
  No37Window383.of_check (extend b100 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b114 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,58367,131071,262111,391711,524287]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b113 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,58367,131071]) :=
  No37Window383.of_check (extend b114 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b112 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,58367]) :=
  No37Window383.of_check (extend b113 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b115 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,93503]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b116 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,97927]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b117 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,28537]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b121 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,70607,131071,262111,282427,391711,524287,783421]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b120 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,70607,131071,262111,282427,391711]) :=
  No37Window383.of_check (extend b121 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b119 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,70607,131071,262111]) :=
  No37Window383.of_check (extend b120 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b122 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,70607,131071,282427]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b124 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,70607,97927,131071,524287,1048447]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b123 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,70607,97927,131071]) :=
  No37Window383.of_check (extend b124 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b118 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,70607]) :=
  No37Window383.of_check (extend b119 (extend b122 (extend b123 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b128 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,48767,131071,262111,524287,1048573]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b127 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,48767,131071,262111]) :=
  No37Window383.of_check (extend b128 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b130 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,48767,131071,391711,524287,783421,1048573]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b129 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,48767,131071,391711,524287,783421]) :=
  No37Window383.of_check (extend b130 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b126 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,48767,131071]) :=
  No37Window383.of_check (extend b127 (extend b129 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b125 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,48767]) :=
  No37Window383.of_check (extend b126 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b131 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,66047]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b132 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,33023]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b133 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241,207517]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b73 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,12241]) :=
  No37Window383.of_check (extend b74 (extend b91 (extend b92 (extend b93 (extend b94 (extend b95 (extend b96 (extend b97 (extend b98 (extend b99 (extend b112 (extend b115 (extend b116 (extend b117 (extend b118 (extend b125 (extend b131 (extend b132 (extend b133 nilClosed))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b140 : No37Window383.Covers (walk [1471,1531,3061,6121,9011]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b144 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,48767]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b201 : No37Window383.Covers (walk [1471,1531,3061,4127]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b257 : No37Window383.Covers (walk [1471,1531,2063]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b261 : No37Window383.Covers (walk [1471,1531,4127]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 :=
  (extend b73 (extend b140 (extend b144 (extend b201 (extend b257 (extend b261 nilClosed))))))

end Computation

end Retry383Forest1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := Retry383Forest1.closed
