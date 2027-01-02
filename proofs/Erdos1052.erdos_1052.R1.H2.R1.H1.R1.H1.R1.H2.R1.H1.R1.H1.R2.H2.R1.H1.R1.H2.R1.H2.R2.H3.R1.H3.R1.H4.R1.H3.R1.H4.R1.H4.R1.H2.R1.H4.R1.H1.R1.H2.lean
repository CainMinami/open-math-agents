import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Group 2 of the four-way split. Each node checks its exact frontier in the kernel.
All paths start at the original state through 751. -/
namespace Retry383Forest2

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
private theorem b8 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,15583,131071,262111,524287]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,15583,131071,262111,524221]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,15583,131071,262111]) :=
  No37Window383.of_check (extend b8 (extend b9 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,15583,131071,391711,524287,783421,1048447,1994623]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,15583,131071,391711,524287,783421,1048447,1048573]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,15583,131071,391711,524287,783421,1048447]) :=
  No37Window383.of_check (extend b13 (extend b14 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,15583,131071,391711,524287,783421]) :=
  No37Window383.of_check (extend b12 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,15583,131071,391711,524287]) :=
  No37Window383.of_check (extend b11 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,15583]) :=
  No37Window383.of_check (extend b7 (extend b10 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,24481,35311,131071,524287,1397761]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,24481,35311,131071,524287,1048447]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,24481,35311,131071,524287]) :=
  No37Window383.of_check (extend b17 (extend b18 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,24481]) :=
  No37Window383.of_check (extend b16 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241,28537,35311,131071]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,12241]) :=
  No37Window383.of_check (extend b6 (extend b15 (extend b19 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,15583,28537,35311,57073]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,15583,28537]) :=
  No37Window383.of_check (extend b21 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : No37Window383.Covers (walk [1531,2207,3061,5503,6121,8191,15583,16381,35311,282487]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No37Window383.Covers (walk [1531,2207,3061,5503,6121]) :=
  No37Window383.of_check (extend b5 (extend b20 (extend b22 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : No37Window383.Covers (walk [1531,2207,3061,5503]) :=
  No37Window383.of_check (extend b4 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : No37Window383.Covers (walk [1531,2207,3061,6007,6121,8191,15583]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : No37Window383.Covers (walk [1531,2207,3061,6007,6121,8191,12241,24481,35311,70621,131071,524287,1048447,1048573,2096893]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : No37Window383.Covers (walk [1531,2207,3061,6007,6121,8191,12241,24481,35311,70621,131071,524287]) :=
  No37Window383.of_check (extend b26 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : No37Window383.Covers (walk [1531,2207,3061,6007,6121,8191,12241,24481]) :=
  No37Window383.of_check (extend b25 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : No37Window383.Covers (walk [1531,2207]) :=
  No37Window383.of_check (extend b3 (extend b23 (extend b24 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : No37Window383.Covers (walk [1531,3061,5503,6007,6121,6143,6991,8191,15583]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : No37Window383.Covers (walk [1531,3061,5503,6007,6121,6143,6991,8191,12241,24571,131071,223711,391711]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : No37Window383.Covers (walk [1531,3061,5503,6007,6121,6143,6991,8191,12241,24571,131071]) :=
  No37Window383.of_check (extend b31 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : No37Window383.Covers (walk [1531,3061,5503,6007]) :=
  No37Window383.of_check (extend b29 (extend b30 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : No37Window383.Covers (walk [1531,3061,5503,5843,6007,6121,6991,8191]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : No37Window383.Covers (walk [1531,3061]) :=
  No37Window383.of_check (extend b28 (extend b32 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : No37Window383.Covers (walk [1531,1747,3061,5503,6121,12241,15583]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : No37Window383.Covers (walk [1531,1747,3061,5503,6121]) :=
  No37Window383.of_check (extend b36 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : No37Window383.Covers (walk [1531,1747,3061,5503]) :=
  No37Window383.of_check (extend b35 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : No37Window383.Covers (walk [1531,1747,3061,5843]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : No37Window383.Covers (walk [1531,1747,3061,6121,8191,12241,15583,24481,55903]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : No37Window383.Covers (walk [1531,1747,3061,6121,8191,12241,15583,24481]) :=
  No37Window383.of_check (extend b41 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : No37Window383.Covers (walk [1531,1747,3061,6121,8191,12241,15583,16381,131071,391711]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : No37Window383.Covers (walk [1531,1747,3061,6121,8191,12241,15583,16381,131071,146891]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : No37Window383.Covers (walk [1531,1747,3061,6121,8191,12241,15583,16381,131071]) :=
  No37Window383.of_check (extend b43 (extend b44 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : No37Window383.Covers (walk [1531,1747,3061,6121,8191,12241]) :=
  No37Window383.of_check (extend b40 (extend b42 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : No37Window383.Covers (walk [1531,1747,3061,6121]) :=
  No37Window383.of_check (extend b39 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : No37Window383.Covers (walk [1531,1747,3061,6007,6121,12241]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : No37Window383.Covers (walk [1531,1747]) :=
  No37Window383.of_check (extend b34 (extend b37 (extend b38 (extend b45 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : No37Window383.Covers (walk [1531,1823,3061,6121]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : No37Window383.Covers (walk [1531,1823,3061,5503,6121]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : No37Window383.Covers (walk [1531,1823,3061,6007,6121,8191,16381]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : No37Window383.Covers (walk [1531,1823,3061,6007,6121,8191,15583,131071,262111,524221]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : No37Window383.Covers (walk [1531,1823,3061,6007,6121,8191]) :=
  No37Window383.of_check (extend b50 (extend b51 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : No37Window383.Covers (walk [1531,1823]) :=
  No37Window383.of_check (extend b47 (extend b48 (extend b49 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : No37Window383.Covers (walk [1531,2063,3061,6121,6991,8191,12241,15583,131071]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : No37Window383.Covers (walk [1531,2063,3061,6121,6991,8191,12241,15583]) :=
  No37Window383.of_check (extend b55 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : No37Window383.Covers (walk [1531,2063,3061,6121]) :=
  No37Window383.of_check (extend b54 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : No37Window383.Covers (walk [1531,2063,3061,6007,6121,8191,15583]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : No37Window383.Covers (walk [1531,2063,3061,6007,6121,8191,12241,24481]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : No37Window383.Covers (walk [1531,2063]) :=
  No37Window383.of_check (extend b53 (extend b56 (extend b57 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : No37Window383.Covers (walk [1531,2621]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : No37Window383.Covers (walk [1531,4127]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : No37Window383.Covers (walk [1531,5503]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : No37Window383.Covers (walk [1531]) :=
  No37Window383.of_check (extend b2 (extend b27 (extend b33 (extend b46 (extend b52 (extend b58 (extend b59 (extend b60 nilClosed)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b72 : No37Window383.Covers (walk [2297]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b141 : No37Window383.Covers (walk [1471,1531,8191]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b145 : No37Window383.Covers (walk [1471,1531,3061,6121,14591]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b202 : No37Window383.Covers (walk [1471,1531,3061,6121,8191,28537]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b258 : No37Window383.Covers (walk [1471,1531,3061,6121,12241]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b262 : No37Window383.Covers (walk [1747]) :=
  No37Window383.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 :=
  (extend b1 (extend b72 (extend b141 (extend b145 (extend b202 (extend b258 (extend b262 nilClosed)))))))

end Computation

end Retry383Forest2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := Retry383Forest2.closed
