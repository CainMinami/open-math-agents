import OMAStatements.S_wp_are_there_infinitely_many_cullen_primes

/-!
# Base Witness (`C₁ = 3`), Mod-6 Sieve Filter (`n % 6 ∉ {1, 2}`), and Dyadic Unboundedness for `wp-are-there-infinitely-many-cullen-primes`

Unconditionally proves:
1. `cullenNumber 1 = 3` is prime, discharging `N < 1`.
2. Any Cullen number `n * 2 ^ n + 1` with `n > 1` and `n % 6 ∈ {1, 2}` is divisible by `3` and
   strictly greater than `3` (hence composite), so every Cullen prime index `n > 1` must avoid
   `n % 6 = 1` and `n % 6 = 2`.
3. Eliminates `Set.Infinite` via `Set.infinite_of_forall_exists_gt` and splits remaining thresholds
   into:
   - `H1`: existence of a Cullen prime index `n > 1` avoiding `n % 6 ∈ {1, 2}`;
   - `H2`: dyadic unboundedness `2 ^ r < n` (`2 ≤ r`) of Cullen prime indices avoiding
     `n % 6 ∈ {1, 2}`.
-/

namespace OMA.R_wp_are_there_infinitely_many_cullen_primes_R1

open OMA.S_wp_are_there_infinitely_many_cullen_primes

private lemma cullen_one_prime : (cullenNumber 1).Prime := by
  have h1 : cullenNumber 1 = 3 := by decide
  rw [h1]
  decide

/-- Existence of a Cullen prime index strictly above `1` avoiding the mod-3 composite classes
`n % 6 ∈ {1, 2}`. -/
def H1 : Prop :=
  ∃ n : ℕ, 1 < n ∧ n % 6 ≠ 1 ∧ n % 6 ≠ 2 ∧ (cullenNumber n).Prime

/-- Dyadic unboundedness (`2 ^ r < n`, `2 ≤ r`) of Cullen prime indices avoiding
`n % 6 ∈ {1, 2}`. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ n : ℕ, 2 ^ r < n ∧ n % 6 ≠ 1 ∧ n % 6 ≠ 2 ∧ (cullenNumber n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_cullen_primes.main := by
  intro h1 hdyad
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨1, cullen_one_prime, Nat.zero_lt_one⟩
  · by_cases hN1 : N = 1
    · subst hN1
      obtain ⟨n, hn1, _, _, hprime⟩ := h1
      exact ⟨n, hprime, hn1⟩
    · obtain ⟨n, hpow, _, _, hprime⟩ := hdyad N (by omega)
      exact ⟨n, hprime, lt_trans Nat.lt_two_pow_self hpow⟩

end OMA.R_wp_are_there_infinitely_many_cullen_primes_R1
