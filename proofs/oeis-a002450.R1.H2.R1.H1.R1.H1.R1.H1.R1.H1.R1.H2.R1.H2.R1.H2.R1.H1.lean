import OMAReductions.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a002450

/- The maximal first descent time for 2 ≤ n ≤ 2408 is 132, attained at 1407.
Check short trajectories only up to the first drop, without residue tables. -/
namespace Descent

private def drops (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | t+1, x => decide (x < n) || drops n t (collatz x)

private theorem spec (n t x : ℕ) :
    drops n t x ↔ ∃ j ≤ t, collatz^[j] x < n := by
  induction t generalizing x with
  | zero => simp [drops]
  | succ t ih =>
    rw [drops, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨0, Nat.zero_le _, h⟩
      · exact ⟨j+1, Nat.succ_le_succ hj, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨_ | j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, Nat.le_of_succ_le_succ hj, by rwa [Function.iterate_succ_apply] at h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bound (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 2408) :
    ∃ j ≤ 132, collatz^[j] n < n := by
  have h : (List.range 2409).all (fun x => decide (x < 2) || drops x 132 x) := by
    decide +kernel
  exact (spec n 132 n).mp (by
    simpa [Nat.not_lt.mpr lo] using List.all_eq_true.mp h n (List.mem_range.mpr (by omega : n < 2409)))

theorem sharp : ¬ ∃ j ≤ 131, collatz^[j] 1407 < 1407 := by
  rw [← spec]
  decide +kernel

end Descent

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  obtain ⟨j, _, hj⟩ := Descent.bound n (by omega) hi
  exact ⟨j, hj⟩

