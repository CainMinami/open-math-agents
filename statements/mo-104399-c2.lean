-- corrects: mo-104399
import Mathlib

namespace OMA.S_mo_104399_c2

/-! The proposed product over finite primes in https://mathoverflow.net/questions/104399.
The real Borel sum does not occur in the displayed product. -/

instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem main :
    ∃ s : (p : Nat.Primes) → ℚ_[p.val],
      (∀ p, HasSum (fun n : ℕ => (-1 : ℚ_[p.val]) ^ n * n.factorial) (s p)) ∧
      HasProd (fun p : Nat.Primes => ‖s p‖ ^ (1 - 1 / (p.val : ℝ) ^ 3)) (1 : ℝ) := by
  sorry

end OMA.S_mo_104399_c2
