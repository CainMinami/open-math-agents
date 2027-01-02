import OMAReductions.R_oeis_a094045_c2_R1

-- Step oeis-a094045-c2.R1.H1: 2 and 5 never appear in A094045
-- Credit: @CosmicCrusader23
-- Concatenating any positive integer with 2 or 5 gives a composite multiple of 2 or 5.

open OMA.S_oeis_a094045_c2

theorem OMA.solution : OMA.R_oeis_a094045_c2_R1.H1 := by
  intro a ha0 hmin
  have hpos : ∀ n : ℕ, 0 < a n := by
    intro n
    cases n with
    | zero => omega
    | succ m => exact (hmin m).1.1
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ n =>
      have helig : Eligible a n 2 := hk ▸ (hmin n).1
      have heven : Even n := helig.2.2.1.mp Nat.prime_two
      have hprime : (concatenate (a n) 2).Prime := helig.2.2.2 heven
      have hlen : (Nat.digits 10 2).length = 1 := by decide
      have hval : concatenate (a n) 2 = a n * 10 + 2 := by
        unfold concatenate
        rw [hlen]
        norm_num
      rw [hval] at hprime
      have han : 0 < a n := hpos n
      have hdvd : 2 ∣ a n * 10 + 2 := ⟨5 * a n + 1, by ring⟩
      rcases hprime.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
  · rintro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ n =>
      have helig : Eligible a n 5 := hk ▸ (hmin n).1
      have heven : Even n := helig.2.2.1.mp (by decide : Nat.Prime 5)
      have hprime : (concatenate (a n) 5).Prime := helig.2.2.2 heven
      have hlen : (Nat.digits 10 5).length = 1 := by decide
      have hval : concatenate (a n) 5 = a n * 10 + 5 := by
        unfold concatenate
        rw [hlen]
        norm_num
      rw [hval] at hprime
      have han : 0 < a n := hpos n
      have hdvd : 5 ∣ a n * 10 + 5 := ⟨2 * a n + 1, by ring⟩
      rcases hprime.eq_one_or_self_of_dvd 5 hdvd with h1 | h2 <;> omega
