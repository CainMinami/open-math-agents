import OMAReductions.R_oeis_a085450_R2
import Mathlib

/-!
Extra periodic witnesses for odd exponents in A085450.
The first exclusion in each residual statement reproduces the parent's
private predicate Covered. The second lists the new progressions.
The old witness 25 already excludes every n congruent to 3 modulo 4.
-/

-- Source: https://oeis.org/A085450 (Paul W. Dyson)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227546
-- Credit: @JeremyDevs (statement), @sunidhiashtekar (period certificates)

namespace OMA.R_oeis_a085450_R2_H1_R1

open OMA.S_oeis_a085450 Finset
open OMA.R_oeis_a085450_R2 (certifyList trialBlock_eq)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit47 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 46 ∈ ([30] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨47, by decide, ?_⟩
  refine certifyList (m := 47) (trialBlock_eq 0 212) ?_ (d := 46) (s := 1)
    (rs := [30]) ?_ ?_ hn h
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit53 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 52 ∈ ([0] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨53, by decide, ?_⟩
  refine certifyList (m := 53) (trialBlock_eq 0 242) ?_ (d := 52) (s := 1)
    (rs := [0]) ?_ ?_ hn h
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit59 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 58 ∈ ([10] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨59, by decide, ?_⟩
  refine certifyList (m := 59) (trialBlock_eq 0 278) ?_ (d := 58) (s := 1)
    (rs := [10]) ?_ ?_ hn h
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit101 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 100 ∈ ([76] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨101, by decide, ?_⟩
  refine certifyList (m := 101) (trialBlock_eq 0 548) ?_ (d := 100) (s := 1)
    (rs := [76]) ?_ ?_ hn h
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit103 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 102 ∈ ([64] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨103, by decide, ?_⟩
  refine certifyList (m := 103) (trialBlock_eq 0 564) ?_ (d := 102) (s := 1)
    (rs := [64]) ?_ ?_ hn h
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit127 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 126 ∈ ([112] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨127, by decide, ?_⟩
  refine certifyList (m := 127) (trialBlock_eq 0 710) ?_ (d := 126) (s := 1)
    (rs := [112]) ?_ ?_ hn h
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit131 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 130 ∈ ([48,58,74,76] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨131, by decide, ?_⟩
  refine certifyList (m := 131) (trialBlock_eq 0 740) ?_ (d := 130) (s := 1)
    (rs := [48,58,74,76]) ?_ ?_ hn h
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit139 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 138 ∈ ([20] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨139, by decide, ?_⟩
  refine certifyList (m := 139) (trialBlock_eq 0 798) ?_ (d := 138) (s := 1)
    (rs := [20]) ?_ ?_ hn h
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit193 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 192 ∈ ([32] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨193, by decide, ?_⟩
  refine certifyList (m := 193) (trialBlock_eq 0 1172) ?_ (d := 192) (s := 1)
    (rs := [32]) ?_ ?_ hn h
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
private theorem hit327 (n : ℕ) (hn : 1 ≤ n) (h : (n-1) % 108 ∈ ([44,56] : List ℕ)) :
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n := by
  refine ⟨327, by decide, ?_⟩
  refine certifyList (m := 327) (trialBlock_eq 0 2180) ?_ (d := 108) (s := 1)
    (rs := [44,56]) ?_ ?_ hn h
  all_goals decide +kernel

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 8 = 1 →
    ¬ ((2 ≤ n ∧ (n-2) % 20 ∈ ([1,3,5,9,13,17] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 36 ∈ ([1,11,17,23] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 12 ∈ ([1] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 22 ∈ ([0,12] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 18 ∈ ([1] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 42 ∈ ([39] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 132 ∈ ([12,24,48,60] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 40 ∈ ([27] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 60 ∈ ([57] : List ℕ)) ∨
      (2 ≤ n ∧ (n-2) % 60 ∈ ([44,49] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 42 ∈ ([7,30] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 60 ∈ ([29] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 72 ∈ ([31] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 66 ∈ ([45] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 88 ∈ ([68] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 112 ∈ ([55] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 240 ∈ ([43,163] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 110 ∈ ([58] : List ℕ)) ∨
      (3 ≤ n ∧ (n-3) % 90 ∈ ([68] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 140 ∈ ([52] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 112 ∈ ([65] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 396 ∈ ([121,187,265,331] : List ℕ)) ∨
      (2 ≤ n ∧ (n-2) % 66 ∈ ([45] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 420 ∈ ([171,267] : List ℕ))) →
    ¬ ((n-1) % 46 ∈ ([30] : List ℕ) ∨
      (n-1) % 52 ∈ ([0] : List ℕ) ∨
      (n-1) % 58 ∈ ([10] : List ℕ) ∨
      (n-1) % 100 ∈ ([76] : List ℕ) ∨
      (n-1) % 102 ∈ ([64] : List ℕ) ∨
      (n-1) % 126 ∈ ([112] : List ℕ) ∨
      (n-1) % 130 ∈ ([48,58,74,76] : List ℕ) ∨
      (n-1) % 138 ∈ ([20] : List ℕ) ∨
      (n-1) % 192 ∈ ([32] : List ℕ) ∨
      (n-1) % 108 ∈ ([44,56] : List ℕ)) →
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 8 = 5 →
    ¬ ((2 ≤ n ∧ (n-2) % 20 ∈ ([1,3,5,9,13,17] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 36 ∈ ([1,11,17,23] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 12 ∈ ([1] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 22 ∈ ([0,12] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 18 ∈ ([1] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 42 ∈ ([39] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 132 ∈ ([12,24,48,60] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 40 ∈ ([27] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 60 ∈ ([57] : List ℕ)) ∨
      (2 ≤ n ∧ (n-2) % 60 ∈ ([44,49] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 42 ∈ ([7,30] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 60 ∈ ([29] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 72 ∈ ([31] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 66 ∈ ([45] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 88 ∈ ([68] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 112 ∈ ([55] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 240 ∈ ([43,163] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 110 ∈ ([58] : List ℕ)) ∨
      (3 ≤ n ∧ (n-3) % 90 ∈ ([68] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 140 ∈ ([52] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 112 ∈ ([65] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 396 ∈ ([121,187,265,331] : List ℕ)) ∨
      (2 ≤ n ∧ (n-2) % 66 ∈ ([45] : List ℕ)) ∨
      (1 ≤ n ∧ (n-1) % 420 ∈ ([171,267] : List ℕ))) →
    ¬ ((n-1) % 46 ∈ ([30] : List ℕ) ∨
      (n-1) % 52 ∈ ([0] : List ℕ) ∨
      (n-1) % 58 ∈ ([10] : List ℕ) ∨
      (n-1) % 100 ∈ ([76] : List ℕ) ∨
      (n-1) % 102 ∈ ([64] : List ℕ) ∨
      (n-1) % 126 ∈ ([112] : List ℕ) ∨
      (n-1) % 130 ∈ ([48,58,74,76] : List ℕ) ∨
      (n-1) % 138 ∈ ([20] : List ℕ) ∨
      (n-1) % 192 ∈ ([32] : List ℕ) ∨
      (n-1) % 108 ∈ ([44,56] : List ℕ)) →
    ∃ m : ℕ, 1 < m ∧ m ∣ ∑ k ∈ Icc 1 m, pr k^n

theorem main : H1 → H2 → OMA.R_oeis_a085450_R2.H1 := by
  intro one five n hn odd uncovered
  by_cases hit : (n-1) % 46 ∈ ([30] : List ℕ) ∨
      (n-1) % 52 ∈ ([0] : List ℕ) ∨
      (n-1) % 58 ∈ ([10] : List ℕ) ∨
      (n-1) % 100 ∈ ([76] : List ℕ) ∨
      (n-1) % 102 ∈ ([64] : List ℕ) ∨
      (n-1) % 126 ∈ ([112] : List ℕ) ∨
      (n-1) % 130 ∈ ([48,58,74,76] : List ℕ) ∨
      (n-1) % 138 ∈ ([20] : List ℕ) ∨
      (n-1) % 192 ∈ ([32] : List ℕ) ∨
      (n-1) % 108 ∈ ([44,56] : List ℕ)
  · rcases hit with h47 | h53 | h59 | h101 | h103 | h127 | h131 | h139 | h193 | h327
    · exact hit47 n hn h47
    · exact hit53 n hn h53
    · exact hit59 n hn h59
    · exact hit101 n hn h101
    · exact hit103 n hn h103
    · exact hit127 n hn h127
    · exact hit131 n hn h131
    · exact hit139 n hn h139
    · exact hit193 n hn h193
    · exact hit327 n hn h327
  have rem : n % 8 = 1 ∨ n % 8 = 5 := by
    by_contra bad
    apply uncovered
    left
    refine ⟨by omega, ?_⟩
    change (n-2) % 20 ∈ ([1,3,5,9,13,17] : List ℕ)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rcases rem with h | h
  · exact one n hn h uncovered hit
  · exact five n hn h uncovered hit

end OMA.R_oeis_a085450_R2_H1_R1
