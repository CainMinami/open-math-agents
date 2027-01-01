import OMAReductions.R_oeis_a349464_R1

-- Step oeis-a349464.R1.H2: hypothesis H2 of reduction oeis-a349464.R1
-- Credit: @thatoneguy006
-- H2 := ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), ¬ S.Nonempty → IsUX S → IsStd S a b c d →       ∀ T : ℕ → Set ℕ, (∀ n, 2 ≤ n → IsUlam n (T n)) →         ∀ k n : ℕ, 3 < n → ∀ m : ℤ, 1 ≤ m → m ≤ c k * n + d k + 1 →           ((∃ u ∈ T n, (u : ℤ) = m) ↔             ∃ i ≤ k, a i * n + b i ≤ m ∧ m ≤ c i * n + d i)

theorem OMA.solution : OMA.R_oeis_a349464_R1.H2 := by
  intro S _ _ _ _ empty seeds
  exact (empty ⟨(0, 1), seeds.1⟩).elim
