-- corrects: mo-315990
import Mathlib

namespace OMA.S_mo_315990_c2

/-!
For the 4n+1 alternative of MathOverflow 315990, use the finite cover
Spec ℤ[i] → Spec ℤ. Over every basic open D(n) with n positive, the
principal divisor of 2n+i has a closed point whose residue characteristic
is 1 modulo 4. Taking n to be a factorial gives unbounded such primes.
This uses maximal ideals directly, without assuming that a ring with
finite spectrum is Artinian.
-/
theorem main :
    (∀ n : ℕ, 0 < n → ∃ (M : Ideal GaussianInt) (p : ℕ),
      M.IsMaximal ∧ (⟨2 * (n : ℤ), 1⟩ : GaussianInt) ∈ M ∧
      ringChar (GaussianInt ⧸ M) = p ∧ p.Prime ∧ ¬ p ∣ n ∧ p % 4 = 1) ∧
    (∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ B < p ∧ p % 4 = 1) := by
  sorry

end OMA.S_mo_315990_c2
