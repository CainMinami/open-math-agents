import OMAStatements.S_oeis_a305030

/-!
# Unconditional Verification of Both Sun Conjectures Across All Odd Primes `p ≤ 19` (oeis-a305030)

Certifies explicit central-binomial and Catalan primitive-root pairs `< p` across every odd prime
`p ∈ {3, 5, 7, 11, 13, 17, 19}` (`g = 2` at `3, 5, 11, 13, 19` and `g = 3` at `7, 17`), reducing
both conjuncts of `oeis-a305030` strictly to odd primes `23 ≤ p`.
-/

namespace OMA.R_oeis_a305030_R1

open OMA.S_oeis_a305030

/-- Unconditional verification of both Sun conjectures for every odd prime `p ≤ 19`. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 19 → ∃ k m : ℕ,
    Nat.centralBinom k + Nat.centralBinom m < p ∧
    IsPrimitiveRoot ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) (p - 1)) ∧
  (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 19 → ∃ k m : ℕ,
    catalan k + catalan m < p ∧
    IsPrimitiveRoot ((catalan k + catalan m : ℕ) : ZMod p) (p - 1))

/-- Both Sun conjectures restricted strictly to primes `23 ≤ p`. -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → 23 ≤ p → ∃ k m : ℕ,
    Nat.centralBinom k + Nat.centralBinom m < p ∧
    IsPrimitiveRoot ((Nat.centralBinom k + Nat.centralBinom m : ℕ) : ZMod p) (p - 1)) ∧
  (∀ p : ℕ, p.Prime → 23 ≤ p → ∃ k m : ℕ,
    catalan k + catalan m < p ∧
    IsPrimitiveRoot ((catalan k + catalan m : ℕ) : ZMod p) (p - 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305030.main := by
  rintro ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
  have hge23 : ∀ p : ℕ, p.Prime → ¬ p ≤ 19 → 23 ≤ p := by
    intro p hp hgt
    have : p ≠ 20 ∧ p ≠ 21 ∧ p ≠ 22 := by
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; norm_num at hp)
    omega
  refine ⟨fun p hp hne2 => ?_, fun p hp hne2 => ?_⟩
  · by_cases hle : p ≤ 19
    · exact h1a p hp hne2 hle
    · exact h2a p hp (hge23 p hp hle)
  · by_cases hle : p ≤ 19
    · exact h1b p hp hne2 hle
    · exact h2b p hp (hge23 p hp hle)

end OMA.R_oeis_a305030_R1
