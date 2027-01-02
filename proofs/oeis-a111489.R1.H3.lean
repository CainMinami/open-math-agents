import OMAReductions.R_oeis_a111489_R1

-- Credit: @sashaMSU
-- Credit: @thatoneguy006 for the threshold reduction.
open OMA.S_oeis_a111489

theorem OMA.solution : OMA.R_oeis_a111489_R1.H3 := by
  intro p c hp hc he
  let : DecidablePred IsComposite := fun n => inferInstanceAs (Decidable (1 < n ∧ ¬ n.Prime))
  have counts (x : ℕ) (hx : 2 ≤ x) :
      Nat.count Nat.Prime x + Nat.count IsComposite x + 2 = x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.count_succ, Nat.count_succ]
      by_cases h : n.Prime
      · rw [if_pos h, if_neg (show ¬ IsComposite n from fun t => t.2 h)]
        omega
      · rw [if_neg h, if_pos (show IsComposite n from ⟨hn, h⟩)]
        omega
  change Nat.count Nat.Prime (p+1) + Nat.count Nat.Prime (c+1) + 1 = c at he
  rw [Nat.count_succ_eq_succ_count hp, Nat.count_succ_eq_count hc.2] at he
  refine ⟨Nat.count Nat.Prime p, Nat.nth_count hp, ?_⟩
  have eq : Nat.count Nat.Prime p = Nat.count IsComposite c := by
    have := counts c hc.1
    omega
  rw [eq]
  exact Nat.nth_count hc
