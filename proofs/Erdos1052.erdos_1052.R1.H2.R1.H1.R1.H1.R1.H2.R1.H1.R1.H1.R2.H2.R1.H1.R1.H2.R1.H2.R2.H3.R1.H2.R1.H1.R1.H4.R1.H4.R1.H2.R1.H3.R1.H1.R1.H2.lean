import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Прямая проверка всех 64 состояний гипотезы H2 опубликованной редукции.
Первая компонента дерева задаётся путями, остальные корни перечислены явно. -/
namespace DirectA3Case2

open private No43Via4773367.Covers from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

private abbrev State := Nat × Nat × List Nat × Nat × Nat

private def step (s : State) (r : Nat) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t ↦ (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (xs : List Nat) : State :=
  xs.foldl step (697303213114625819238079660032,435327136429774595900165662709,[24571,8191,733,383,127,73,47,31,11],24571,6)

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
private theorem b3 : No43Via4773367.Covers (walk [131071,524287,38273023]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b4 : No43Via4773367.Covers (walk [131071,524287,25100287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b5 : No43Via4773367.Covers (walk [131071,524287,32505793]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b2 : No43Via4773367.Covers (walk [131071,524287]) :=
  No43Via4773367.of_check (extend b3 (extend b4 (extend b5 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b8 : No43Via4773367.Covers (walk [131071,786271,1568767,50200543]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b10 : No43Via4773367.Covers (walk [131071,786271,1568767,38273023,50200543]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b9 : No43Via4773367.Covers (walk [131071,786271,1568767,38273023]) :=
  No43Via4773367.of_check (extend b10 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b7 : No43Via4773367.Covers (walk [131071,786271,1568767]) :=
  No43Via4773367.of_check (extend b8 (extend b9 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b11 : No43Via4773367.Covers (walk [131071,786271,1712287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b6 : No43Via4773367.Covers (walk [131071,786271]) :=
  No43Via4773367.of_check (extend b7 (extend b11 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b13 : No43Via4773367.Covers (walk [131071,1048447,1568767]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b15 : No43Via4773367.Covers (walk [131071,1048447,2096893,2204863]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b14 : No43Via4773367.Covers (walk [131071,1048447,2096893]) :=
  No43Via4773367.of_check (extend b15 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b16 : No43Via4773367.Covers (walk [131071,1048447,1081123]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b12 : No43Via4773367.Covers (walk [131071,1048447]) :=
  No43Via4773367.of_check (extend b13 (extend b14 (extend b16 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b19 : No43Via4773367.Covers (walk [131071,770047,1568767,50200543]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b18 : No43Via4773367.Covers (walk [131071,770047,1568767]) :=
  No43Via4773367.of_check (extend b19 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b17 : No43Via4773367.Covers (walk [131071,770047]) :=
  No43Via4773367.of_check (extend b18 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b1 : No43Via4773367.Covers (walk [131071]) :=
  No43Via4773367.of_check (extend b2 (extend b6 (extend b12 (extend b17 nilClosed)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b21 : No43Via4773367.Covers (walk [149503,524287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b20 : No43Via4773367.Covers (walk [149503]) :=
  No43Via4773367.of_check (extend b21 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b22 : No43Via4773367.Covers (walk [189967]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b23 : No43Via4773367.Covers (walk [137803]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b24 : No43Via4773367.Covers (walk [301927]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b25 : No43Via4773367.Covers (walk [398287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b26 : No43Via4773367.Covers (walk [574801]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b27 : No43Via4773367.Covers (walk [576031]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b31 : No43Via4773367.Covers (walk [253951,524287,744727,770047]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b30 : No43Via4773367.Covers (walk [253951,524287,744727]) :=
  No43Via4773367.of_check (extend b31 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b34 : No43Via4773367.Covers (walk [253951,524287,770047,1048447,1048573]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b33 : No43Via4773367.Covers (walk [253951,524287,770047,1048447]) :=
  No43Via4773367.of_check (extend b34 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b36 : No43Via4773367.Covers (walk [253951,524287,770047,786271,1048573,8126431,25100287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b35 : No43Via4773367.Covers (walk [253951,524287,770047,786271,1048573]) :=
  No43Via4773367.of_check (extend b36 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b38 : No43Via4773367.Covers (walk [253951,524287,770047,786271,1048447,8126431,16777183]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b37 : No43Via4773367.Covers (walk [253951,524287,770047,786271,1048447,8126431]) :=
  No43Via4773367.of_check (extend b38 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b32 : No43Via4773367.Covers (walk [253951,524287,770047]) :=
  No43Via4773367.of_check (extend b33 (extend b35 (extend b37 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b39 : No43Via4773367.Covers (walk [253951,524287,786271,1048447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b29 : No43Via4773367.Covers (walk [253951,524287]) :=
  No43Via4773367.of_check (extend b30 (extend b32 (extend b39 nilClosed))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b42 : No43Via4773367.Covers (walk [253951,507901,524287,1048447]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b41 : No43Via4773367.Covers (walk [253951,507901,524287]) :=
  No43Via4773367.of_check (extend b42 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b40 : No43Via4773367.Covers (walk [253951,507901]) :=
  No43Via4773367.of_check (extend b41 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b28 : No43Via4773367.Covers (walk [253951]) :=
  No43Via4773367.of_check (extend b29 (extend b40 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b45 : No43Via4773367.Covers (walk [262111,524221,524287,770047]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b46 : No43Via4773367.Covers (walk [262111,524221,524287,786271]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b44 : No43Via4773367.Covers (walk [262111,524221]) :=
  No43Via4773367.of_check (extend b45 (extend b46 nilClosed)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b43 : No43Via4773367.Covers (walk [262111]) :=
  No43Via4773367.of_check (extend b44 nilClosed) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b47 : No43Via4773367.Covers (walk [524287]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b48 : No43Via4773367.Covers (walk [349183]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b49 : No43Via4773367.Covers (walk [131317]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b50 : No43Via4773367.Covers (walk [407923]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b51 : No43Via4773367.Covers (walk [425443]) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b0 : No43Via4773367.Covers (walk []) :=
  No43Via4773367.of_check (extend b1 (extend b20 (extend b22 (extend b23 (extend b24 (extend b25 (extend b26 (extend b27 (extend b28 (extend b43 (extend b47 (extend b48 (extend b49 (extend b50 (extend b51 nilClosed))))))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b52 : No43Via4773367.Covers (75665320212002133893971968,47244668184417633817142893,[16381,733,383,127,73,47,31,11],16381,5) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b53 : No43Via4773367.Covers (27276373367841448035090432,17029277934252842846346737,[7873,6143,733,383,73,47,11],7873,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b54 : No43Via4773367.Covers (54982295922578036984119296,34329606580741291455066959,[11903,8191,733,383,127,73,47,11],11903,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b55 : No43Via4773367.Covers (47541395491523499216863232,29682812281436779166825387,[13723,6143,733,383,127,31,11],13723,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b56 : No43Via4773367.Covers (3497935509463014309888,2184123783601429658549,[6203,733,383,127,73,31],6203,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b57 : No43Via4773367.Covers (80755247136286491820425216,50421630626872605054132959,[23311,6143,733,383,127,73,11],23311,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b58 : No43Via4773367.Covers (80755247136286491820425216,50422961593808283500708699,[17483,8191,733,383,127,73,11],17483,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b59 : No43Via4773367.Covers (107673662848381989093900288,67231576829678252970601183,[23311,8191,733,383,127,73,11],23311,5) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b60 : No43Via4773367.Covers (85120021132156472074960896,53147007255496837492389899,[24571,733,383,127,73,47,31,11],24571,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b61 : No43Via4773367.Covers (2825650152053130476687858860032,1764110467683410780528891587709,[99571,8191,6143,733,383,127,47],99571,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b62 : No43Via4773367.Covers (3726536844367020728093201399808,2326557876136449904758538697243,[131317,8191,6143,733,383,73,31],131317,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b63 : No43Via4773367.Covers (129474438785425699994861568,80844593973347823303115343,[28031,8191,733,383,127,47,31,11],28031,6) :=
  No43Via4773367.of_check nilClosed (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem closed : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro p hp high residue far T allowed balance st member inv
  have covered := (extend b0 (extend b52 (extend b53 (extend b54 (extend b55 (extend b56 (extend b57 (extend b58 (extend b59 (extend b60 (extend b61 (extend b62 (extend b63 nilClosed)))))))))))))
  exact covered st member p hp high residue far T allowed balance inv

end DirectA3Case2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := DirectA3Case2.closed
