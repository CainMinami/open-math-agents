import OMAStatements.S_oeis_a083684

/-!
# Unconditional Exclusion of `k ∈ {1, 2}` and Elimination of the `k = 3` Exception in `H2` (oeis-a083684)

Certifies `(fp 0 1).Prime` (`2`) and `(fp 2 2).Prime` (`223`, with `2 < 2 * 3`), proving `¬ InSeq 1`
and `¬ InSeq 2`; hence every `k ≤ 3` satisfying `InSeq k` equals `3`, eliminating the exceptional
disjunct `k = 3 ∨` completely on `4 ≤ k`.
-/

namespace OMA.R_oeis_a083684_R1

open OMA.S_oeis_a083684

/-- Unconditional verification `¬ InSeq 0 ∧ ¬ InSeq 1 ∧ ¬ InSeq 2`, forcing `k = 3` for `InSeq k` with `k ≤ 3`. -/
def H1 : Prop :=
  ¬ InSeq 0 ∧ ¬ InSeq 1 ∧ ¬ InSeq 2 ∧
  ∀ k : ℕ, k ≤ 3 → InSeq k → k = 3

/-- Pure divisibility characterization `k % 3 = 1 ∧ 3 ∣ ∑_{i < k} p_i` restricted strictly to `4 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → InSeq k → k % 3 = 1 ∧ 3 ∣ ∑ i ∈ Finset.range k, Nat.nth Nat.Prime i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083684.main := by
  rintro ⟨_, _, _, hle3⟩ h2 k hk
  by_cases hle : k ≤ 3
  · exact Or.inl (hle3 k hle hk)
  · exact Or.inr (h2 k (by omega) hk)

end OMA.R_oeis_a083684_R1
