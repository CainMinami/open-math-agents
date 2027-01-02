import OMAReductions.R_oeis_a339268_R1_H2_R1_H2_R1
import Mathlib

/-!
# Trial division closes the sieve step

A candidate `m = 2 ^ (j + 1) - c` with no prime factor up to `Nat.sqrt m` is prime: otherwise
its least prime factor `q` satisfies `q ^ 2 ≤ m`, hence `q ≤ Nat.sqrt m`, and `q` divides `m`.

The candidate is at least `2` because `c ≤ 2 ^ j` gives `m ≥ 2 ^ (j + 1) - 2 ^ j = 2 ^ j ≥ c`,
and `c = 2 * p + 1 ≥ 5` for a prime `p`.
-/

namespace TrialDivisionA339268

/-- A number at least `2` with no prime factor up to its integer square root is prime. -/
lemma prime_of_no_small_factor {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ l : ℕ, l.Prime → l ≤ Nat.sqrt m → ¬l ∣ m) : m.Prime := by
  by_contra hp
  have h1 : m ≠ 1 := by omega
  have hq : (m.minFac).Prime := Nat.minFac_prime h1
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hp
  have hle : m.minFac ≤ Nat.sqrt m := by
    rw [Nat.le_sqrt, ← pow_two]
    exact hsq
  exact h _ hq hle (Nat.minFac_dvd m)

end TrialDivisionA339268

theorem OMA.solution : OMA.R_oeis_a339268_R1_H2_R1_H2_R1.H2 := by
  intro n hn
  rintro ⟨j, hc, hsieve⟩
  refine ⟨j, hc, ?_⟩
  have h2 : 2 ≤ Nat.nth Nat.Prime (n - 1) := (Nat.prime_nth_prime (n - 1)).two_le
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hm : 2 ≤ 2 ^ (j + 1) - (2 * Nat.nth Nat.Prime (n - 1) + 1) := by omega
  exact TrialDivisionA339268.prime_of_no_small_factor hm hsieve
