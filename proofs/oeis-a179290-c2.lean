import OMAStatements.S_oeis_a179290_c2
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a179290_c2

private theorem sq_le_sq {a b : Nat} (h : a ≤ b) : a^2 ≤ b^2 := by
  simpa only [pow_two] using Nat.mul_le_mul h h

private theorem lower_of_le {n a b : Nat} (h : a ≤ b) (hb : lower n b) :
    lower n a := by
  dsimp only [lower] at hb ⊢
  have hs := sq_le_sq h
  refine ⟨hs.trans hb.1, hb.2.trans ?_⟩
  exact Nat.mul_le_mul_left 5 (sq_le_sq (Nat.sub_le_sub_left hs _))

private theorem bounds (i : Fin 30) :
    lower i.val (prefixValue i.val) ∧ ¬ lower i.val (prefixValue i.val + 1) := by
  have hi := i.isLt
  generalize i.val = n at hi ⊢
  interval_cases n <;> unfold lower <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a179290_c2.main := by
  intro i q
  obtain ⟨hgood, hbad⟩ := bounds i
  constructor
  · intro h
    by_contra hn
    exact hbad (lower_of_le (Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)) h)
  · intro h
    exact lower_of_le h hgood
