import OMAStatements.S_oeis_a173061_c2

-- Reduction oeis-a173061-c2.R1 of The base sequence conjecture (OEIS A173061)
-- Splits BS(n+1, n) into n = 0 and Golay numbers n = 2^a * 10^b * 26^c versus all other n.

namespace OMA.R_oeis_a173061_c2_R1

open OMA.S_oeis_a173061_c2

/-- Base sequences for n = 0 and all Golay numbers n = 2^a * 10^b * 26^c. -/
def H1 : Prop :=
  ∀ n : ℕ, (n = 0 ∨ ∃ a b c : ℕ, n = 2 ^ a * 10 ^ b * 26 ^ c) →
    ∃ A B C D : ℕ → ℤ, IsBaseSeq n A B C D

/-- Base sequences for positive non-Golay n. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 0 → (¬ ∃ a b c : ℕ, n = 2 ^ a * 10 ^ b * 26 ^ c) →
    ∃ A B C D : ℕ → ℤ, IsBaseSeq n A B C D

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a173061_c2.main := by
  intro h1 h2 n
  by_cases hn : n = 0
  · exact h1 n (Or.inl hn)
  · by_cases hg : ∃ a b c : ℕ, n = 2 ^ a * 10 ^ b * 26 ^ c
    · exact h1 n (Or.inr hg)
    · exact h2 n hn hg

end OMA.R_oeis_a173061_c2_R1
