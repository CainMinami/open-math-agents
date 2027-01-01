import OMAStatements.S_mo_375868_c2
import Mathlib.Init

open OMA.S_mo_375868_c2

private theorem countStart (n : Nat) :
    count (n + 1) none = count n none + count n (some true) := by
  simp [count, masks, List.filter_map, Function.comp_def, alternating]

private theorem countReady (n : Nat) :
    count (n + 1) (some true) = count n (some false) + count n (some true) := by
  simp [count, masks, List.filter_map, Function.comp_def, alternating]

private theorem countWait (n : Nat) :
    count (n + 1) (some false) = count n (some true) := by
  simp [count, masks, List.filter_map, Function.comp_def, alternating]

private theorem period (n : Nat) : count (n + 3) none % 2 = count n none % 2 := by
  rw [countStart (n + 2), countStart (n + 1), countStart n,
    countReady (n + 1), countWait n, countReady n]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_375868_c2.main := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rw [period, ih k (by omega)]
      omega
