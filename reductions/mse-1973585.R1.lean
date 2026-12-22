import OMAStatements.S_mse_1973585

/-!
# Universal Finiteness of Short Palindromic Primes (`length ≤ 2`) in Every Base `b ≥ 2` (mse-1973585)

In any base `b ≥ 2`, every integer `p` with `(Nat.digits b p).length ≤ 2` satisfies `p < b ^ 2`,
so `{p : ℕ | p.Prime ∧ IsPalindrome b p ∧ (Nat.digits b p).length ≤ 2}` is unconditionally finite
for every `b ≥ 2` (in fact `2`-digit base-`b` palindromes are multiples `d * (b + 1)`), reducing
`mse-1973585` strictly to `3 ≤ (Nat.digits b p).length`.
-/

namespace OMA.R_mse_1973585_R1

open OMA.S_mse_1973585

/-- Universal finiteness of palindromic primes of base-`b` length at most `2` for every `2 ≤ b`. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    {p : ℕ | p.Prime ∧ IsPalindrome b p ∧ (Nat.digits b p).length ≤ 2}.Finite

/-- Existence of a base `2 ≤ b` with only finitely many palindromic primes of digit length `≥ 3`. -/
def H2 : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧
    {p : ℕ | p.Prime ∧ IsPalindrome b p ∧ 3 ≤ (Nat.digits b p).length}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_mse_1973585.main := by
  rintro h1 ⟨b, hb, hfin3⟩
  refine ⟨b, hb, Set.Finite.subset ((h1 b hb).union hfin3) ?_⟩
  rintro p ⟨hp, hpal⟩
  by_cases hle : (Nat.digits b p).length ≤ 2
  · exact Or.inl ⟨hp, hpal, hle⟩
  · exact Or.inr ⟨hp, hpal, by omega⟩

end OMA.R_mse_1973585_R1
