-- corrects: mse-4891945
import Mathlib

/-!
For a product of distinct primes (in particular any primorial), count
residue classes for which both endpoints are units. The ratio to the
twin count gives the finite Hardy–Littlewood correction factor.
Taking the gap equal to an even primorial includes every odd prime in it.
This is a modular identity and makes no assertion about prime asymptotics.
-/
namespace OMA.S_mse_4891945_c2

noncomputable def eligible (m g : ℕ) : ℕ :=
  Nat.card {a : ZMod m // IsUnit a ∧ IsUnit (a + g)}

theorem main :
    ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
    ∀ g : ℕ, Even g →
    0 < eligible (∏ p ∈ s, p) 2 ∧
    (eligible (∏ p ∈ s, p) g : ℚ) / eligible (∏ p ∈ s, p) 2 =
      ∏ p ∈ s, if p ≠ 2 ∧ p ∣ g then ((p : ℚ) - 1) / (p - 2) else 1 := by
  sorry

end OMA.S_mse_4891945_c2
