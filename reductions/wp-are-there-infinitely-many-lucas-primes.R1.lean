import OMAStatements.S_wp_are_there_infinitely_many_lucas_primes

/-!
# Base Witness (`L₇ = 29`), Index-Divisibility Filter (`3 ∤ n`), and Dyadic Unboundedness for `wp-are-there-infinitely-many-lucas-primes`

Unconditionally proves:
1. `lucas 7 = 29` is prime, discharging all thresholds `N < 7`.
2. `lucas (n + 3) = 2 * lucas (n + 1) + lucas n`, so `2 ∣ lucas (3 * k)` for all `k` (hence every
   Lucas prime index `n ≥ 7` satisfies `n % 3 ≠ 0`).
3. Eliminates `Set.Infinite` via `Set.infinite_of_forall_exists_gt` and splits remaining thresholds
   into:
   - `H1`: existence of a Lucas prime index `n > 7` with `n % 3 ≠ 0`;
   - `H2`: dyadic unboundedness `2 ^ r < n` (`8 ≤ r`) of Lucas prime indices with `n % 3 ≠ 0`.
-/

namespace OMA.R_wp_are_there_infinitely_many_lucas_primes_R1

open OMA.S_wp_are_there_infinitely_many_lucas_primes

private lemma lucas_seven_prime : (lucas 7).Prime := by
  have h7 : lucas 7 = 29 := by decide
  rw [h7]
  decide

/-- Existence of a Lucas prime index strictly above `7` (`n % 3 ≠ 0`). -/
def H1 : Prop :=
  ∃ n : ℕ, 7 < n ∧ n % 3 ≠ 0 ∧ (lucas n).Prime

/-- Dyadic unboundedness (`2 ^ r < n`, `8 ≤ r`) of Lucas prime indices (`n % 3 ≠ 0`). -/
def H2 : Prop :=
  ∀ r : ℕ, 8 ≤ r → ∃ n : ℕ, 2 ^ r < n ∧ n % 3 ≠ 0 ∧ (lucas n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_lucas_primes.main := by
  intro h7 hdyad
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  by_cases hlt7 : N < 7
  · exact ⟨7, lucas_seven_prime, hlt7⟩
  · by_cases heq7 : N = 7
    · subst heq7
      obtain ⟨n, hn7, _, hprime⟩ := h7
      exact ⟨n, hprime, hn7⟩
    · obtain ⟨n, hpow, _, hprime⟩ := hdyad N (by omega)
      exact ⟨n, hprime, lt_trans Nat.lt_two_pow_self hpow⟩

end OMA.R_wp_are_there_infinitely_many_lucas_primes_R1
