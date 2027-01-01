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

/-- A factorization of `2*n + 1` into distinct primes gives a witness. -/
theorem fromFactorPair (n q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (hne : q ≠ r) (he : 2*n + 1 = q*r) :
    ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k) := by
  have hc : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 hne
  have hs : Squarefree (q*r) :=
    (Nat.squarefree_mul hc).2 ⟨hq.squarefree, hr.squarefree⟩
  have hp : (q*r).IsSemiprime := Nat.Prime.mul_isAlmostPrime_two hq hr
  apply fromNextSquare n
  · simpa only [he] using hs
  · simpa only [he] using hp

/-- A prime divisor with a distinct prime quotient gives the next-square witness. -/
theorem fromDivisorPair (n q : ℕ) (hq : q.Prime) (hd : q ∣ 2*n + 1)
    (hr : ((2*n + 1) / q).Prime) (hne : q ≠ (2*n + 1) / q) :
    ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n ^ 2 + k) := by
  have he : 2*n + 1 = q * ((2*n + 1) / q) :=
    (Nat.div_mul_cancel hd).symm.trans (Nat.mul_comm _ _)
  exact fromFactorPair n q _ hq hr hne he

/-- Two distinct odd primes give a family of inputs with a next-square witness. -/
theorem fromOddPrimeProduct (a b : ℕ) (ha : (2*a + 1).Prime)
    (hb : (2*b + 1).Prime) (hne : a ≠ b) :
    ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧
      IsSquare ((2*a*b + a + b)^2 + k) := by
  have hp : 2*a + 1 ≠ 2*b + 1 := by omega
  have he : 2*(2*a*b + a + b) + 1 = (2*a + 1)*(2*b + 1) := by ring
  exact fromFactorPair (2*a*b + a + b) (2*a + 1) (2*b + 1) ha hb hp he

/-- For `n = 3*t + 1`, the next-square witness factors as `3*(2*t + 1)`. -/
theorem fromThreeFamily (t : ℕ) (ht : 2 ≤ t)
    (hq : (2*t + 1).Prime) :
    ∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧
      IsSquare ((3*t + 1)^2 + k) := by
  have h3 : Nat.Prime 3 := by decide
  have hne : 3 ≠ 2*t + 1 := by omega
  have hc : Nat.Coprime 3 (2*t + 1) :=
    (Nat.coprime_primes h3 hq).2 hne
  have hs : Squarefree (3 * (2*t + 1)) :=
    (Nat.squarefree_mul hc).2 ⟨h3.squarefree, hq.squarefree⟩
  have hp : (3 * (2*t + 1)).IsSemiprime :=
    Nat.Prime.mul_isAlmostPrime_two h3 hq
  have he : 2*(3*t + 1) + 1 = 3*(2*t + 1) := by ring
  apply fromNextSquare (3*t + 1)
  · rw [he]
    exact hs
  · rw [he]
    exact hp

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
