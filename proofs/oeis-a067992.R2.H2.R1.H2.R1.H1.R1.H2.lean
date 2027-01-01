import OMAReductions.R_oeis_a067992_R2_H2_R1_H2_R1_H1_R1

-- Step oeis-a067992.R2.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a067992.R2.H2.R1.H2.R1.H1.R1
-- Credit: @huurou
-- H2 := ∀ (a : ℕ → ℕ) (n : ℕ), 1 < a 1 → a 0 = 1 →     (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧       ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →     (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →     a n < a (n+1) → ¬ a n ∣ a (n+1) →     ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →     Nat.gcd (a n) (a (n+1)) ∉ ({2, 3} : Finset ℕ)

theorem OMA.solution : OMA.R_oeis_a067992_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro a _ h _ hmin
  have hadm : OMA.S_oeis_a067992.Admissible a 1 1 := by
    intro k hk hk'
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt hk) hk').elim
  exact ((hmin 1 Nat.one_pos).2.2 1 Nat.one_pos h hadm).elim
