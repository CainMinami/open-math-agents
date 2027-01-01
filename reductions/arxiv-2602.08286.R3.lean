import OMAStatements.S_arxiv_2602_08286

namespace OMA.R_arxiv_2602_08286_R3

open OMA.S_arxiv_2602_08286

/-- Prime-pair partition conjecture for even integers n >= 6. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
    Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

/-- Prime-pair partition conjecture for odd integers n >= 6. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Odd n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
    Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2602_08286.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 5
  · interval_cases n
    · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rcases Nat.even_or_odd n with he | ho
    · exact h1 n (by omega) he
    · exact h2 n (by omega) ho

end OMA.R_arxiv_2602_08286_R3
