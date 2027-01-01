import OMAStatements.S_oeis_a335969

/-!
# Sphenic sums of consecutive primes from a prime triplet

Source: https://oeis.org/A335969
Credit: @thatoneguy006
Statement: @unserus

Robert Israel's OEIS comment suggests fixing two factors of the sum.
Here they are 7 and 11. Put p = 462t + 23. The intervening integers
between p, p + 2 and p + 6 are even or divisible by three, and the
sum is 77(18t + 1). At t = 4 the sum is 5621. The products of the
four forms at t = 0, 1 and 2 have gcd one, so these three inputs
suffice for the local test. The simultaneous primality step remains
a special case of Dickson's conjecture.
-/

namespace OMA.R_oeis_a335969_R1

open OMA.S_oeis_a335969

/-- Convert a triplet of primes into consecutive prime indices. -/
def H1 : Prop :=
  ∀ p : ℕ, 3 < p → p % 3 = 2 → p.Prime → (p + 2).Prime → (p + 6).Prime →
    ∃ i : ℕ, Nat.nth Nat.Prime i = p ∧ Nat.nth Nat.Prime (i + 1) = p + 2 ∧
      Nat.nth Nat.Prime (i + 2) = p + 6

/-- The two fixed prime factors differ from the variable prime. -/
def H2 : Prop :=
  ∀ z : ℕ, 11 < z → z.Prime → IsSphenic (77 * z)

/-- Three sample inputs suffice to avoid every local obstruction. -/
def H3 : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ t : Fin 3,
    ¬ ℓ ∣ (462 * t.val + 23) * (462 * t.val + 25) *
      (462 * t.val + 29) * (18 * t.val + 1)

/-- Dickson's implication for the four specific forms. -/
def H4 : Prop :=
  (∀ ℓ : ℕ, ℓ.Prime → ∃ t : ℕ, ¬ ℓ ∣ (462*t+23)*(462*t+25)*(462*t+29)*(18*t+1)) →
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧ (462*t+23).Prime ∧ (462*t+25).Prime ∧
    (462*t+29).Prime ∧ (18*t+1).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a335969.main := by
  intro triplet sphenic test dickson
  have admissible : ∀ ℓ : ℕ, ℓ.Prime →
      ∃ t : ℕ, ¬ ℓ ∣ (462*t+23)*(462*t+25)*(462*t+29)*(18*t+1) := by
    intro ℓ hℓ
    obtain ⟨t, ht⟩ := test ℓ hℓ
    exact ⟨t.val, ht⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t, ht, hp, hq, hr, hz⟩ := dickson admissible B
  obtain ⟨i, h₀, h₁, h₂⟩ :=
    triplet (462 * t + 23) (by omega) (by omega) hp hq hr
  refine ⟨77 * (18 * t + 1), ⟨sphenic _ (by omega) hz, i, ?_⟩, by omega⟩
  rw [h₀, h₁, h₂]
  ring

end OMA.R_oeis_a335969_R1
