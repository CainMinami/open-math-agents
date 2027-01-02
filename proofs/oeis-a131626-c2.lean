import OMAStatements.S_oeis_a131626_c2

open OMA.S_oeis_a131626_c2

private theorem composite_of_three {n : ℕ} (hn : 3 < n) (hd : 3 ∣ n) :
    ¬ Nat.Prime n := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a131626_c2.main := by
  intro x hx
  have stop : ∃ i : ℕ, i ≤ 8 ∧ ¬ Nat.Prime (entry x i) := by
    have cases3 : x % 3 = 0 ∨ x % 3 = 2 ∨ x % 3 = 1 := by omega
    rcases cases3 with h | h | h
    · refine ⟨0, by decide, ?_⟩
      change ¬ Nat.Prime (2 * Nat.nth Nat.Prime 0 * x + Nat.nth Nat.Prime 1)
      rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
      apply composite_of_three <;> omega
    · refine ⟨2, by decide, ?_⟩
      change ¬ Nat.Prime (2 * Nat.nth Nat.Prime 2 * x + Nat.nth Nat.Prime 3)
      rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
      apply composite_of_three <;> omega
    · have p8 : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (by decide : Nat.Prime 23)
      have p9 : Nat.nth Nat.Prime 9 = 29 := Nat.nth_count (by decide : Nat.Prime 29)
      refine ⟨8, le_rfl, ?_⟩
      change ¬ Nat.Prime (2 * Nat.nth Nat.Prime 8 * x + Nat.nth Nat.Prime 9)
      rw [p8, p9]
      apply composite_of_three <;> omega
  have hs := Nat.find_spec stop
  refine ⟨Nat.find stop, hs.1, ?_, hs.2⟩
  intro i hi
  by_contra h
  exact Nat.find_min stop hi ⟨hi.le.trans hs.1, h⟩
