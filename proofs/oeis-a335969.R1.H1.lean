import OMAReductions.R_oeis_a335969_R1

-- Credit: @sashaMSU
-- The only odd candidate between the second and third primes is divisible by three.

theorem OMA.solution : OMA.R_oeis_a335969_R1.H1 := by
  intro p lo h3 hp h2 h6
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have n1 : ¬ (p+1).Prime := Nat.not_prime_of_dvd_of_lt (m := 2) (by omega) (by decide) (by omega)
  have n3 : ¬ (p+3).Prime := Nat.not_prime_of_dvd_of_lt (m := 2) (by omega) (by decide) (by omega)
  have n4 : ¬ (p+4).Prime := Nat.not_prime_of_dvd_of_lt (m := 3) (by omega) (by decide) (by omega)
  have n5 : ¬ (p+5).Prime := Nat.not_prime_of_dvd_of_lt (m := 2) (by omega) (by decide) (by omega)
  have c2 : Nat.count Nat.Prime (p+2) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ Nat.Prime (p+1),Nat.count_succ Nat.Prime p]
    simp [hp,n1]
  have c6 : Nat.count Nat.Prime (p+6) = Nat.count Nat.Prime p + 2 := by
    rw [Nat.count_succ Nat.Prime (p+5),Nat.count_succ Nat.Prime (p+4),
      Nat.count_succ Nat.Prime (p+3),Nat.count_succ Nat.Prime (p+2),c2]
    simp [h2,n3,n4,n5,Nat.add_assoc]
  refine ⟨_,Nat.nth_count hp,?_,?_⟩
  · rw [← c2,Nat.nth_count h2]
  · rw [← c6,Nat.nth_count h6]
