import OMAReductions.R_oeis_a152127_c2_R1

-- Credit: @thatoneguy006 and @perturbedmuffin (note 3420190) for the summation identity.
open Finset OMA.S_oeis_a152127_c2

theorem OMA.solution : OMA.R_oeis_a152127_c2_R1.H1 := by
  intro n
  let P (p : ℕ) := p.Prime ∧ (p + 4).Prime
  have aux (x : ℕ) :
      ((∑ p ∈ (range x).filter P, (2 * p + 4)) : ℕ) +
        2 * (∑ i ∈ range x, (pairCount i : ℝ)) =
      (2 * (x : ℝ) + 2) * (pairCount x : ℝ) := by
    induction x with
    | zero => simp [pairCount]
    | succ x ih =>
      have hn : x ∉ (range x).filter P := by simp
      rw [sum_range_succ]
      simp only [pairCount, P, range_add_one, filter_insert] at ih hn ⊢
      push_cast at ih
      split
      · rw [sum_insert hn, card_insert_of_notMem hn]
        push_cast
        linarith
      · push_cast
        linarith
  have hp : ¬ P (10 ^ n) := by
    intro h
    by_cases hn : n = 1
    · subst n
      exact (by decide : ¬ Nat.Prime (10 ^ 1)) h.1
    exact Nat.Prime.not_prime_pow' hn h.1
  dsimp only [pairSum]
  rw [range_add_one, filter_insert, if_neg hp]
  exact aux _
