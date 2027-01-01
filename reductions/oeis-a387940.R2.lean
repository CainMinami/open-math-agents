import OMAStatements.S_oeis_a387940

/-!
# oeis-a387940: reduction using prime pairs

The finite range is separated from the remaining prime-gap condition.
For a pair `p`, `p + 2*n`, take `k = p*(p+2*n)`.
This is a conditional reduction and does not establish the prime-gap condition.
-/

-- Credit: @eamuratareq-sys
namespace OMA.R_oeis_a387940_R2

/-- The original statement on the finite initial range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 1 ≤ n →
  ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k)

/-- A sufficient prime-gap condition beyond the finite range. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ p : ℕ, p.Prime ∧ (p + 2*n).Prime

/-- When `2*n + 1` is a squarefree semiprime, it is a witness. -/
theorem fromNextSquare (n : ℕ) (hs : Squarefree (2*n + 1))
    (hp : (2*n + 1).IsSemiprime) :
    ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k) := by
  refine ⟨2*n + 1, hs, hp, ?_⟩
  exact ⟨n + 1, by ring⟩

/-- A prime pair at distance `2*n` supplies a squarefree semiprime witness. -/
theorem fromPrimeGap (n p : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hq : (p + 2*n).Prime) :
    ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k) := by
  refine ⟨p * (p + 2*n), ?_, Nat.Prime.mul_isAlmostPrime_two hp hq, ?_⟩
  · exact (Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 (by omega))).2
      ⟨hp.squarefree, hq.squarefree⟩
  · exact ⟨p + n, by ring⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387940.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · exact h1 n h hn
  · obtain ⟨p, hp, hq⟩ := h2 n (by omega)
    exact fromPrimeGap n p (by omega) hp hq

end OMA.R_oeis_a387940_R2
