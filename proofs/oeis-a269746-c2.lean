import OMAStatements.S_oeis_a269746_c2

open OMA.S_oeis_a269746_c2

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4000000 in
private theorem bound (T : Finset ℕ) (h : admissible 6 T) :
    score (fun m => (m+1)/2) 6 T ≤ 10 := by
  have check : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Bool,
      ¬ (x1 = true ∧ x2 = true ∧ x3 = true) →
      ¬ (x1 = true ∧ x3 = true ∧ x5 = true) →
      ¬ (x1 = true ∧ x4 = true ∧ x7 = true) →
      ¬ (x1 = true ∧ x5 = true ∧ x9 = true) →
      ¬ (x1 = true ∧ x6 = true ∧ x11 = true) →
      ¬ (x2 = true ∧ x3 = true ∧ x4 = true) →
      ¬ (x2 = true ∧ x4 = true ∧ x6 = true) →
      ¬ (x2 = true ∧ x5 = true ∧ x8 = true) →
      ¬ (x2 = true ∧ x6 = true ∧ x10 = true) →
      ¬ (x3 = true ∧ x4 = true ∧ x5 = true) →
      ¬ (x3 = true ∧ x5 = true ∧ x7 = true) →
      ¬ (x3 = true ∧ x6 = true ∧ x9 = true) →
      ¬ (x3 = true ∧ x7 = true ∧ x11 = true) →
      ¬ (x4 = true ∧ x5 = true ∧ x6 = true) →
      ¬ (x4 = true ∧ x6 = true ∧ x8 = true) →
      ¬ (x4 = true ∧ x7 = true ∧ x10 = true) →
      ¬ (x5 = true ∧ x6 = true ∧ x7 = true) →
      ¬ (x5 = true ∧ x7 = true ∧ x9 = true) →
      ¬ (x5 = true ∧ x8 = true ∧ x11 = true) →
      ¬ (x6 = true ∧ x7 = true ∧ x8 = true) →
      ¬ (x6 = true ∧ x8 = true ∧ x10 = true) →
      ¬ (x7 = true ∧ x8 = true ∧ x9 = true) →
      ¬ (x7 = true ∧ x9 = true ∧ x11 = true) →
      ¬ (x8 = true ∧ x9 = true ∧ x10 = true) →
      ¬ (x9 = true ∧ x10 = true ∧ x11 = true) →
      (if x1 then 1 else 0) +
      (if x2 then 1 else 0) +
      (if x3 then 2 else 0) +
      (if x4 then 2 else 0) +
      (if x5 then 3 else 0) +
      (if x6 then 3 else 0) +
      (if x7 then 3 else 0) +
      (if x8 then 2 else 0) +
      (if x9 then 2 else 0) +
      (if x10 then 1 else 0) +
      (if x11 then 1 else 0) ≤ 10 := by
    decide +kernel
  specialize check
    (decide (1 ∈ T))
    (decide (2 ∈ T))
    (decide (3 ∈ T))
    (decide (4 ∈ T))
    (decide (5 ∈ T))
    (decide (6 ∈ T))
    (decide (7 ∈ T))
    (decide (8 ∈ T))
    (decide (9 ∈ T))
    (decide (10 ∈ T))
    (decide (11 ∈ T))
  simp only [decide_eq_true_eq] at check
  specialize check (fun e => h.2 1 e.1 2 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 1 e.1 3 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 1 e.1 4 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 1 e.1 5 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 1 e.1 6 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 2 e.1 3 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 2 e.1 4 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 2 e.1 5 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 2 e.1 6 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 3 e.1 4 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 3 e.1 5 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 3 e.1 6 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 3 e.1 7 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 4 e.1 5 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 4 e.1 6 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 4 e.1 7 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 5 e.1 6 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 5 e.1 7 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 5 e.1 8 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 6 e.1 7 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 6 e.1 8 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 7 e.1 8 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 7 e.1 9 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 8 e.1 9 e.2.1 (by decide) e.2.2)
  specialize check (fun e => h.2 9 e.1 10 e.2.1 (by decide) e.2.2)
  simpa only [score, show 2*6-1 = (11 : ℕ) by decide, List.range_succ,
    List.range_zero, List.map_append, List.map_nil, List.map_cons,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add] using! check

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269746_c2.main) := by
  intro conjecture
  let S : Finset ℕ := {3, 5, 6, 10, 11}
  let U : Finset ℕ := {3, 4, 6, 7}
  have hs : admissible 6 S := by
    unfold admissible
    decide +revert
  have hu : admissible 6 U := by
    unfold admissible
    decide +revert
  have ht : optimal (fun m => (m+1)/2) 6 S := by
    refine ⟨hs, fun T h => ?_⟩
    rw [show score (fun m => (m+1)/2) 6 S = 10 by unfold S; decide]
    exact bound T h
  have better : score id 6 S < score id 6 U := by unfold S U; decide
  exact (Nat.not_le_of_lt better) (((conjecture 6 (by decide) S).mp ht).2 U hu)
