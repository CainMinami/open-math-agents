import OMAReductions.R_oeis_a335969_R1

-- Credit: @sashaMSU
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/426313
-- The only odd candidate between the second and third primes is divisible by three.

theorem OMA.solution : OMA.R_oeis_a335969_R1.H1 := by
  intro p lo h3 hp h2 h6
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have even_offset (k : ℕ) (hk : k % 2 = 1) : ¬ (p + k).Prime :=
    Nat.not_prime_of_dvd_of_lt (m := 2) (by omega) (by decide) (by omega)
  have n4 : ¬ (p + 4).Prime :=
    Nat.not_prime_of_dvd_of_lt (m := 3) (by omega) (by decide) (by omega)
  have c2 : Nat.count Nat.Prime (p + 2) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ Nat.Prime (p + 1), Nat.count_succ Nat.Prime p]
    simp [hp, even_offset 1 (by decide)]
  have c6 : Nat.count Nat.Prime (p + 6) = Nat.count Nat.Prime p + 2 := by
    rw [Nat.count_succ Nat.Prime (p + 5), Nat.count_succ Nat.Prime (p + 4),
      Nat.count_succ Nat.Prime (p + 3), Nat.count_succ Nat.Prime (p + 2), c2]
    simp [h2, even_offset 3 (by decide), n4, even_offset 5 (by decide), Nat.add_assoc]
  refine ⟨_, Nat.nth_count hp, ?_, ?_⟩
  · rw [← c2, Nat.nth_count h2]
  · rw [← c6, Nat.nth_count h6]
