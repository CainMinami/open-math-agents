import OMAReductions.R_oeis_a375281_R2_H1_R1

namespace OMA.R_oeis_a375281_R2_H1_R1_H1_R1

open OMA.S_oeis_a375281 Nat Finset

/-- If all sufficiently large primorials are missed, then the largest
missing prime below the top of the current support escapes to infinity. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ B : ℕ,
    (∀ p : ℕ, B ≤ p → p.Prime → ∀ i, a i ≠ primorial p) →
    ∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ r ∈ (a n).primeFactors,
      (a n).primeFactors ⊆ primesLE r ∧
      ∃ q ∈ primesLE r \ (a n).primeFactors, L < q

/-- Under this escape condition, two complement steps take any late
bounded support to another late support of strictly smaller cardinality. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a →
    (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ r ∈ (a n).primeFactors,
      (a n).primeFactors ⊆ primesLE r ∧
      ∃ q ∈ primesLE r \ (a n).primeFactors, L < q) →
    ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, K < (a n).primeFactors.card

/-- Bounded factor counts along a subsequence suffice. Neither the primes
themselves nor the positions of the factors need to be prescribed. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsLexEarliest a →
    ∃ K : ℕ, ∀ N : ℕ, ∃ n ≥ N, (a n).primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_oeis_a375281_R2_H1_R1.H1 := by
  intro gaps grow thin a ha lex B
  obtain ⟨K, hits⟩ := thin a ha lex
  by_cases full : ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ ∃ n, a n = primorial p
  · obtain ⟨p, hB, hp, n, hn⟩ := full
    refine ⟨p, n, p, hB, ?_⟩
    rw [hn, primeFactors_primorial]
    have hmem : p ∈ primesLE p := mem_primesLE.mpr ⟨le_rfl, hp⟩
    have pos := card_pos.mpr (show (primesLE p).Nonempty from ⟨p, hmem⟩)
    exact ⟨hmem, Subset.rfl, by omega, Or.inl Subset.rfl⟩
  push Not at full
  obtain ⟨N, late⟩ := grow a lex (gaps a lex B full) K
  obtain ⟨n, hn, h⟩ := hits N
  exact False.elim ((late n hn).not_ge h)

end OMA.R_oeis_a375281_R2_H1_R1_H1_R1
