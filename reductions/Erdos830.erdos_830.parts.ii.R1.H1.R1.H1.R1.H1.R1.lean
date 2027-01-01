import OMAReductions.R_Erdos830_erdos_830_parts_ii_R1_H1_R1_H1_R1

/-!
# Exact `A ≤ 1` Discharge (`a = 1`, `P = {2}`) and Dyadic Exponent Split (`A = 2` vs. `A = 2^r`) for `Erdos830.erdos_830.parts.ii.R1.H1.R1.H1.R1.H1`

Unconditionally proves:
1. **`A ≤ 1` discharge**: taking `a = 1` and `P = {2}` for all `y ≥ 3` gives
   `y ^ 0 = 1 ≤ P.card`, `2.Prime`, `2 + 1 = 3 ≤ y ^ 1`, and `(3).primeFactors = {3} ≤ y`.
2. **Dyadic dominance (`A ≤ 2 ^ A`)**: splits the sole remaining open leaf
   `OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1_H1_R1.H1` cleanly into:
   - `H1`: existence of an exponent `a ≥ 2`;
   - `H2`: dyadic exponent lower bounds `2 ^ r ≤ a` (`2 ≤ r`).
-/

namespace OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1_H1_R1_H1_R1

open Filter

/-- Existence of an exponent `a ≥ 2` with `y ^ (a - 1)` primes having `y`-smooth `p + 1 ≤ y ^ a`. -/
def H1 : Prop :=
  ∃ a ≥ 2, ∀ᶠ y : ℕ in atTop,
    ∃ P : Finset ℕ, y ^ (a - 1) ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ p + 1 ≤ y ^ a ∧ ∀ q ∈ (p + 1).primeFactors, q ≤ y

/-- Dyadic exponent lower bounds `2 ^ r ≤ a` (`2 ≤ r`). -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ a ≥ 2 ^ r, ∀ᶠ y : ℕ in atTop,
    ∃ P : Finset ℕ, y ^ (a - 1) ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ p + 1 ≤ y ^ a ∧ ∀ q ∈ (p + 1).primeFactors, q ≤ y

theorem main : H1 → H2 → OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1_H1_R1.H1 := by
  intro h2 hdyad A
  by_cases hA1 : A ≤ 1
  · refine ⟨1, hA1, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with y hy
    refine ⟨{2}, by simp, fun p hp => ?_⟩
    rw [Finset.mem_singleton] at hp
    subst hp
    refine ⟨Nat.prime_two, by simpa using hy, fun q hq => ?_⟩
    have hqle : q ≤ 3 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors hq)
    omega
  · by_cases hA2 : A = 2
    · subst hA2
      exact h2
    · obtain ⟨a, ha, hfa⟩ := hdyad A (by omega)
      have hAle : A ≤ 2 ^ A := Nat.le_of_lt Nat.lt_two_pow_self
      exact ⟨a, le_trans hAle ha, hfa⟩

end OMA.R_Erdos830_erdos_830_parts_ii_R1_H1_R1_H1_R1_H1_R1
