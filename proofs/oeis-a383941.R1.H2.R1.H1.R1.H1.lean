import OMAReductions.R_oeis_a383941_R1_H2_R1_H1_R1
import Mathlib

/-! Count odd positions by disjoint blocks of three positive indices. -/

namespace Count383941

open OMA.S_oeis_a383941

private lemma sum_step (n : ℕ) :
    (terms (n + 1)).sum = (terms n).sum + a (n + 1) := by
  rw [show terms (n + 1) = terms n ++ [a (n + 1)] by
    simp [terms, a]]
  simp

private noncomputable def odds (n : ℕ) :=
  ((Finset.range n).filter fun i => Odd (a i)).card

private lemma odds_step (n : ℕ) :
    odds (n + 1) = odds n + if Odd (a n) then 1 else 0 := by
  unfold odds
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem (by simp)
  · simp

end Count383941

open Count383941 OMA.S_oeis_a383941

theorem OMA.solution : OMA.R_oeis_a383941_R1_H2_R1_H1_R1.H1 := by
  intro step
  have nextOdd (n : ℕ) (he : ¬ Odd (a n)) : Odd (a (n+1)) := by
    have hd : 2 ∣ a n := even_iff_two_dvd.mp (not_not.mp (mt Nat.not_even_iff_odd.mp he))
    exact ((step n).1.symm.of_dvd_left hd).odd_of_left
  have laterOdd (n : ℕ) (he : ¬ Odd (a (n+1))) : Odd (a (n+3)) := by
    have hd : 2 ∣ a (n+1) := even_iff_two_dvd.mp (not_not.mp (mt Nat.not_even_iff_odd.mp he))
    have hs := ((step n).2.of_dvd_left hd).odd_of_left
    have ht := nextOdd (n+1) he
    have hd' : 2 ∣ (terms (n+2)).sum := by
      rw [sum_step, sum_step]
      rw [Nat.odd_iff] at hs ht
      omega
    exact ((step (n+2)).2.symm.of_dvd_left hd').odd_of_left
  intro t
  change 2 * t ≤ odds (3 * t + 1)
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [show 3 * (t+1) + 1 = 3*t+3+1 by omega, odds_step, odds_step (3*t+2),
      odds_step (3*t+1)]
    by_cases h : Odd (a (3*t+1))
    · by_cases h' : Odd (a (3*t+2))
      · rw [if_pos h, if_pos h']
        omega
      · rw [if_pos h, if_neg h', if_pos (nextOdd (3*t+2) h')]
        omega
    · rw [if_neg h, if_pos (nextOdd (3*t+1) h), if_pos (laterOdd (3*t) h)]
      omega
