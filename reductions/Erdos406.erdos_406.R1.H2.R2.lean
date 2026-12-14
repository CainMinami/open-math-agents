import OMAReductions.R_Erdos406_erdos_406_R1

/-!
# Ternary Trailing-Digit Split (`3 ∣ m` vs. `¬ 3 ∣ m`) for `Erdos406.erdos_406.R1.H2`

Splits the sole remaining open finiteness core `OMA.R_Erdos406_erdos_406_R1.H2` cleanly by whether
the exponent `m` has a trailing zero digit in base `3`:
- `H1`: exponents with `m % 3 = 0`;
- `H2`: exponents with `m % 3 ≠ 0`.
-/

namespace OMA.R_Erdos406_erdos_406_R1_H2_R2

/-- Exponents divisible by `3` (`m % 3 = 0`) with at least 7 nonzero ternary digits and
`4 ^ m` ternary-binary. -/
def H1 : Prop :=
  {m : ℕ | m % 3 = 0 ∧
    (6 < ((Nat.digits 3 m).filter (fun d => d != 0)).length ∧ ∀ j : ℕ, 2 * m + 1 ≠ 3 ^ j) ∧
    Nat.digits 3 (4 ^ m) ⊆ [0, 1]}.Finite

/-- Exponents coprime to `3` (`m % 3 ≠ 0`) with at least 7 nonzero ternary digits and
`4 ^ m` ternary-binary. -/
def H2 : Prop :=
  {m : ℕ | m % 3 ≠ 0 ∧
    (6 < ((Nat.digits 3 m).filter (fun d => d != 0)).length ∧ ∀ j : ℕ, 2 * m + 1 ≠ 3 ^ j) ∧
    Nat.digits 3 (4 ^ m) ⊆ [0, 1]}.Finite

theorem main : H1 → H2 → OMA.R_Erdos406_erdos_406_R1.H2 := by
  intro h0 hne
  refine (h0.union hne).subset ?_
  intro m hm
  by_cases h3 : m % 3 = 0
  · exact Or.inl ⟨h3, hm⟩
  · exact Or.inr ⟨h3, hm⟩

end OMA.R_Erdos406_erdos_406_R1_H2_R2
