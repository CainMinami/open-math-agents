import OMAReductions.R_oeis_a281370_R1_H1_R1

/-!
A criterion using the order of first occurrences of prime factors.

Suppose a power of two is selected while some smaller prime has yet to
divide any term. That prime could only have been rejected because the
required divisor was greater than one. The divisor must then be even,
so the power of two ends a pair of even terms. At the following step
every unused odd number is eligible. Arbitrarily late occurrences of
this configuration therefore suffice for all the odd squares.
-/

namespace OMA.R_oeis_a281370_R1_H1_R1_H2_R1

open OMA.S_oeis_a281370

def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ r p : ℕ, next (terms n) = 2^r →
    p.Prime → p < 2^r → (∀ v ∈ terms n, ¬ p ∣ v) →
    ∀ y : ℕ, y ≤ B → Odd y → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n+3 ∧ t m = y

def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ r p : ℕ, next (terms n) = 2^r ∧ p.Prime ∧
    p < 2^r ∧ ∀ v ∈ terms n, ¬ p ∣ v

theorem main : H1 → H2 → OMA.R_oeis_a281370_R1_H1_R1.H2 := by
  intro local_bound lag k hk
  obtain ⟨N, hN⟩ := local_bound (k*k)
  obtain ⟨n, hn, r, p, hx, hp, hlt, hf⟩ := lag N
  obtain ⟨m, hm, _, he⟩ := hN n hn r p hx hp hlt hf (k*k) le_rfl (hk.mul hk)
  exact ⟨m,hm,he⟩

end OMA.R_oeis_a281370_R1_H1_R1_H2_R1

