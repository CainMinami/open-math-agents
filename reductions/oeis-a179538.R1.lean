import OMAStatements.S_oeis_a179538

/-!
# Exact Prefix `a 1..4 = [1, 2, 3, 3]` Discharging `k ≤ 13` (Excluding `k = 9`) for Shevelev's Conjecture (oeis-a179538)

Evaluates `a 1 = 1`, `a 2 = 2`, `a 3 = 3`, and `a 4 = 3` (`2^3 + 1 = 9`), proving `¬ IsTerm 9`
(since `a 3 = a 4`), so every `k ≤ 13` with `IsTerm k` is unconditionally prime (`3, 5, 7, 11, 13`),
reducing Shevelev's conjecture `oeis-a179538` strictly to `15 ≤ k`.
-/

namespace OMA.R_oeis_a179538_R1

open OMA.S_oeis_a179538

/-- Exact prefix `a 1..4 = [1, 2, 3, 3]`, exclusion `¬ IsTerm 9`, and primality of every `IsTerm k` with `k ≤ 13`. -/
def H1 : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 ∧ a 4 = 3 ∧ ¬ IsTerm 9 ∧
  ∀ k : ℕ, k ≤ 13 → IsTerm k → k.Prime

/-- Shevelev's prime-or-prime-square record conjecture restricted strictly to `15 ≤ k`. -/
def H2 : Prop :=
  ∃ S : Finset ℕ, (∀ k ∈ S, ∃ p : ℕ, p.Prime ∧ k = p ^ 2) ∧
    ∀ k : ℕ, 15 ≤ k → IsTerm k → k.Prime ∨ k ∈ S

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179538.main := by
  rintro ⟨_, _, _, _, _, hle13⟩ ⟨S, hS, hge15⟩
  refine ⟨S, hS, fun k hk => ?_⟩
  by_cases hle : k ≤ 13
  · exact Or.inl (hle13 k hle hk)
  · have hodd : k ≠ 14 := by
      rintro rfl
      rcases hk with ⟨n, _, heq, _⟩
      omega
    exact hge15 k (by omega) hk

end OMA.R_oeis_a179538_R1
