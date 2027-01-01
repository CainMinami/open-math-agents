import OMAStatements.S_oeis_a382285_c2

/-!
# A382285. A progression that excludes all intervening primes

Source: https://oeis.org/A382285
Credit: @thatoneguy006
Statement: @max-otc

Use the product of the primes through 23 as step size. The starting residue
14355739 was chosen to cover every unwanted offset by a prime divisor
of the step size. This makes consecutiveness automatic throughout the
progression. To check local admissibility of the eight remaining forms,
it suffices to compare their products at the first two inputs.

The third step is a sufficient special case of Dickson's conjecture.
It does not ask for any information about primes between the eight forms.
-/

namespace OMA.R_oeis_a382285_c2_R1

open OMA.S_oeis_a382285_c2 (offsets)

/-- Finite certificate excluding each of the 45 unwanted positions. -/
def H1 : Prop :=
  ∀ i : Fin 53, i.val ∉ offsets →
    1 < Nat.gcd (14355739 + i.val) 223092870 ∧
    Nat.gcd (14355739 + i.val) 223092870 < 14355739

/-- Two sample products with no common prime divisor. -/
def H2 : Prop :=
  Nat.gcd (∏ d ∈ offsets, (14355739 + 223092870 * 0 + d))
    (∏ d ∈ offsets, (14355739 + 223092870 * 1 + d)) = 1

/-- Dickson's implication for these eight explicit linear forms. -/
def H3 : Prop :=
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ p ∣ ∏ d ∈ offsets, (14355739 + 223092870 * t + d)) →
  ∀ b : ℕ, ∃ t : ℕ, b < t ∧ ∀ d ∈ offsets, (14355739 + 223092870 * t + d).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a382285_c2.main := by
  intro cover coprime dickson
  have localCondition : ∀ p : ℕ, p.Prime →
      ∃ t : ℕ, ¬ p ∣ ∏ d ∈ offsets, (14355739 + 223092870 * t + d) := by
    intro p hp
    by_cases h : p ∣ ∏ d ∈ offsets, (14355739 + 223092870 * 0 + d)
    · refine ⟨1, fun h' => ?_⟩
      have hd := Nat.dvd_gcd h h'
      unfold H2 at coprime
      rw [coprime] at hd
      exact hp.ne_one (Nat.dvd_one.mp hd)
    · exact ⟨0, h⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  obtain ⟨t, ht, prime⟩ := dickson localCondition b
  suffices 14355739 + 223092870 * t ≤ b by omega
  apply hb
  refine ⟨prime, ?_⟩
  intro q lo hi hq
  let i : Fin 53 := ⟨q - (14355739 + 223092870 * t), by omega⟩
  have eq : q = 14355739 + 223092870 * t + i.val := by dsimp [i]; omega
  refine ⟨i.val, ?_, eq⟩
  by_contra absent
  obtain ⟨large, small⟩ := cover i absent
  have hd : Nat.gcd (14355739 + i.val) 223092870 ∣ q := by
    rw [eq, Nat.add_right_comm]
    exact dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega

end OMA.R_oeis_a382285_c2_R1
