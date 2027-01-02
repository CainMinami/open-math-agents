import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Прямая проверка всех 65 состояний гипотезы H1 опубликованной редукции.
Первая компонента дерева задаётся путями, остальные корни перечислены явно. -/
namespace DirectA3Case1

open private No43Via4773367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

private abbrev State := Nat × Nat × List Nat × Nat × Nat

private def step (s : State) (r : Nat) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (xs : List Nat) : State :=
  xs.foldl step (43158146261808566664953856,26946275248581524495059279,[9343,8191,733,383,127,47,31,11],9343,5)

private theorem nilClosed :
    ∀ s ∈ ([] : List State), No43Via4773367.Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem extend {s : State} {ss : List State}
    (a : No43Via4773367.Covers s) (b : ∀ t ∈ ss, No43Via4773367.Covers t) :
    ∀ t ∈ s :: ss, No43Via4773367.Covers t := by
  intro t h
  rcases List.mem_cons.mp h with rfl | h'
  · exact a
  · exact b t h'

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,3145721]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,4194271,8126431,16777183,25100287,50200573]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,4194271,8126431,16777183,25100287]) :=
  No43Via4773367.of_check (extend b10 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,4194271,8126431,16777183]) :=
  No43Via4773367.of_check (extend b9 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,4194271,8126431,16512511,16777183]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,4194271,8126431,16512511]) :=
  No43Via4773367.of_check (extend b12 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,4194271,8126431,16252861]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,4194271,8126431]) :=
  No43Via4773367.of_check (extend b8 (extend b11 (extend b13 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,4194271]) :=
  No43Via4773367.of_check (extend b7 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287,3587711]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No43Via4773367.Covers (walk [16381,32251,131071,253951,524287]) :=
  No43Via4773367.of_check (extend b5 (extend b6 (extend b14 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : No43Via4773367.Covers (walk [16381,32251,131071,253951,507901]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : No43Via4773367.Covers (walk [16381,32251,131071,253951,770047,1568767,4194271]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b3 : No43Via4773367.Covers (walk [16381,32251,131071,253951]) :=
  No43Via4773367.of_check (extend b4 (extend b15 (extend b16 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : No43Via4773367.Covers (walk [16381,32251,131071,524287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : No43Via4773367.Covers (walk [16381,32251,131071]) :=
  No43Via4773367.of_check (extend b3 (extend b17 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : No43Via4773367.Covers (walk [16381,32251]) :=
  No43Via4773367.of_check (extend b2 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : No43Via4773367.Covers (walk [33791]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : No43Via4773367.Covers (walk [36767]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : No43Via4773367.Covers (walk [47491]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,744727]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,896927]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,770047,4313983]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,770047,4194271,4313983]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,770047]) :=
  No43Via4773367.of_check (extend b27 (extend b28 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,1048573,1756483]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,1048573,3079627]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,1048573,2204863,4313983]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,1048573,2204863]) :=
  No43Via4773367.of_check (extend b33 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287,1048573]) :=
  No43Via4773367.of_check (extend b30 (extend b31 (extend b32 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : No43Via4773367.Covers (walk [16381,33703,131071,253951,524287]) :=
  No43Via4773367.of_check (extend b24 (extend b25 (extend b26 (extend b29 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : No43Via4773367.Covers (walk [16381,33703,131071,253951,507901]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : No43Via4773367.Covers (walk [16381,33703,131071,253951]) :=
  No43Via4773367.of_check (extend b23 (extend b34 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : No43Via4773367.Covers (walk [16381,33703,131071,269623]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : No43Via4773367.Covers (walk [16381,33703]) :=
  No43Via4773367.of_check (extend b22 (extend b35 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : No43Via4773367.Covers (walk [16381,98047]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : No43Via4773367.Covers (walk [16381,95231]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : No43Via4773367.Covers (walk [16381,131071]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : No43Via4773367.Covers (walk [32251]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : No43Via4773367.Covers (walk [16381,71237]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : No43Via4773367.Covers (walk [33703]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : No43Via4773367.Covers (walk [16381,101111]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : No43Via4773367.Covers (walk [16381,131317]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : No43Via4773367.Covers (walk [16381,136337]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : No43Via4773367.Covers (walk [16381,137803]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : No43Via4773367.Covers (walk [16381,33791,131071,253951,524287,1048573]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : No43Via4773367.Covers (walk [16381,33791,131071,253951,524287]) :=
  No43Via4773367.of_check (extend b48 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : No43Via4773367.Covers (walk [16381,33791]) :=
  No43Via4773367.of_check (extend b47 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : No43Via4773367.Covers (walk [11903,98047,131071,524287,770047]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : No43Via4773367.Covers (walk [11903]) :=
  No43Via4773367.of_check (extend b50 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : No43Via4773367.Covers (walk [18047,32251,131071]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : No43Via4773367.Covers (walk [18047]) :=
  No43Via4773367.of_check (extend b52 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : No43Via4773367.Covers (walk [16381,48767,98047,131071]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : No43Via4773367.Covers (walk [16381,48767]) :=
  No43Via4773367.of_check (extend b54 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : No43Via4773367.Covers (walk [16381,23311]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : No43Via4773367.Covers (walk [16381,36767]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : No43Via4773367.Covers (walk [16381,63487]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : No43Via4773367.Covers (walk [23311]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : No43Via4773367.Covers (walk [16381,47491]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : No43Via4773367.Covers (walk [17483]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : No43Via4773367.Covers (walk [16763]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b0 : No43Via4773367.Covers (walk []) :=
  No43Via4773367.of_check (extend b1 (extend b18 (extend b19 (extend b20 (extend b21 (extend b36 (extend b37 (extend b38 (extend b39 (extend b40 (extend b41 (extend b42 (extend b43 (extend b44 (extend b45 (extend b46 (extend b49 (extend b51 (extend b53 (extend b55 (extend b56 (extend b57 (extend b58 (extend b59 (extend b60 (extend b61 nilClosed)))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : No43Via4773367.Covers (7655539707847970390016,4780565631139224645191,[13577,733,383,127,47,11],13577,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : No43Via4773367.Covers (7737857339115152867328,4831973348760667290709,[13723,733,383,127,31,11],13723,5) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b64 : No43Via4773367.Covers (9451868291527719518208,5902380619782486759029,[16763,733,383,73,47,31],16763,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro p hp high residue far T allowed balance st member inv
  have covered := (extend b0 (extend b62 (extend b63 (extend b64 nilClosed))))
  exact covered st member p hp high residue far T allowed balance inv

end DirectA3Case1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := DirectA3Case1.closed
