import OMAStatements.S_oeis_a258141

namespace OMA.R_oeis_a258141_R2

/-- Even-`n` tail after eliminating all `n` covered by the first three admissible
primes `p ∈ {2, 5, 7}` (`2p + 3 ∈ {7, 13, 17}`): every even `n ≥ 49` whose three
shifted windows `[n - 4, n + 1]`, `[n - 25, n - 20]`, and `[n - 49, n - 44]` are
all prime-free admits a representation `n + r = p^2 + q` with `r ≤ 5` and
`p, q, 2p + 3` prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 49 ≤ n → Even n →
    (∀ q : ℕ, q.Prime → ¬ (n ≤ q + 4 ∧ q + 4 ≤ n + 5)) →
    (∀ q : ℕ, q.Prime → ¬ (n ≤ q + 25 ∧ q + 25 ≤ n + 5)) →
    (∀ q : ℕ, q.Prime → ¬ (n ≤ q + 49 ∧ q + 49 ≤ n + 5)) →
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧
      n + r = p ^ 2 + q

/-- Odd-`n` tail after eliminating all `n` covered by `p ∈ {2, 5, 7}`: every odd
`n ≥ 49` whose three shifted windows `[n - 4, n + 1]`, `[n - 25, n - 20]`, and
`[n - 49, n - 44]` are all prime-free admits a representation `n + r = p^2 + q`
with `r ≤ 5` and `p, q, 2p + 3` prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 49 ≤ n → Odd n →
    (∀ q : ℕ, q.Prime → ¬ (n ≤ q + 4 ∧ q + 4 ≤ n + 5)) →
    (∀ q : ℕ, q.Prime → ¬ (n ≤ q + 25 ∧ q + 25 ≤ n + 5)) →
    (∀ q : ℕ, q.Prime → ¬ (n ≤ q + 49 ∧ q + 49 ≤ n + 5)) →
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧
      n + r = p ^ 2 + q

section

private theorem witness_of_prime_shift {n p q : ℕ}
    (hp : p.Prime) (hp3 : (2 * p + 3).Prime) (hq : q.Prime)
    (hlo : n ≤ q + p ^ 2) (hhi : q + p ^ 2 ≤ n + 5) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ (2 * p' + 3).Prime ∧
      n + r = p' ^ 2 + q' := by
  refine ⟨q + p ^ 2 - n, by omega, p, q, hp, hq, hp3, ?_⟩
  omega

private theorem cover_small (n : ℕ) (h0 : 0 < n) (hle : n ≤ 48) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧
      n + r = p ^ 2 + q := by
  have hp2 : Nat.Prime 2 := by decide
  have hp7 : Nat.Prime (2 * 2 + 3) := by decide
  by_cases h1 : n ≤ 6
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 2) (by omega) (by omega)
  by_cases h2 : n ≤ 11
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 7) (by omega) (by omega)
  by_cases h3 : n ≤ 15
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 11) (by omega) (by omega)
  by_cases h4 : n ≤ 21
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 17) (by omega) (by omega)
  by_cases h5 : n ≤ 27
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 23) (by omega) (by omega)
  by_cases h6 : n ≤ 33
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 29) (by omega) (by omega)
  by_cases h7 : n ≤ 35
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 31) (by omega) (by omega)
  by_cases h8 : n ≤ 41
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 37) (by omega) (by omega)
  by_cases h9 : n ≤ 47
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 43) (by omega) (by omega)
  · exact witness_of_prime_shift hp2 hp7 (by decide : Nat.Prime 47) (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258141.main := by
  intro heven hodd n h0
  by_cases hsmall : n ≤ 48
  · exact cover_small n h0 hsmall
  have hge : 49 ≤ n := by omega
  by_cases h2 : ∃ q : ℕ, q.Prime ∧ n ≤ q + 4 ∧ q + 4 ≤ n + 5
  · obtain ⟨q, hq, hlo, hhi⟩ := h2
    exact witness_of_prime_shift (by decide : Nat.Prime 2) (by decide : Nat.Prime (2 * 2 + 3))
      hq hlo hhi
  by_cases h5 : ∃ q : ℕ, q.Prime ∧ n ≤ q + 25 ∧ q + 25 ≤ n + 5
  · obtain ⟨q, hq, hlo, hhi⟩ := h5
    exact witness_of_prime_shift (by decide : Nat.Prime 5) (by decide : Nat.Prime (2 * 5 + 3))
      hq hlo hhi
  by_cases h7 : ∃ q : ℕ, q.Prime ∧ n ≤ q + 49 ∧ q + 49 ≤ n + 5
  · obtain ⟨q, hq, hlo, hhi⟩ := h7
    exact witness_of_prime_shift (by decide : Nat.Prime 7) (by decide : Nat.Prime (2 * 7 + 3))
      hq hlo hhi
  have hno2 : ∀ q : ℕ, q.Prime → ¬ (n ≤ q + 4 ∧ q + 4 ≤ n + 5) := fun q hq h => h2 ⟨q, hq, h⟩
  have hno5 : ∀ q : ℕ, q.Prime → ¬ (n ≤ q + 25 ∧ q + 25 ≤ n + 5) := fun q hq h => h5 ⟨q, hq, h⟩
  have hno7 : ∀ q : ℕ, q.Prime → ¬ (n ≤ q + 49 ∧ q + 49 ≤ n + 5) := fun q hq h => h7 ⟨q, hq, h⟩
  rcases Nat.even_or_odd n with he | ho
  · exact heven n hge he hno2 hno5 hno7
  · exact hodd n hge ho hno2 hno5 hno7

end

end OMA.R_oeis_a258141_R2
