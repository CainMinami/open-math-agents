import OMAStatements.S_oeis_a340726_c2

-- Reduction oeis-a340726-c2.R1 of A340726: Maximum power Vs*As consumed by an electrical network with n unit resistors and input voltage Vs and current As constrained to be 
-- Credit: @adavidzh

namespace OMA.R_oeis_a340726_c2_R1
open OMA.S_oeis_a340726_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n →
      ∀ (m : ℕ) (e : Fin n → Fin m × Fin m) (s t : Fin m) (V A : ℕ), IsSpecific e s t V A →
        ∃ (m' : ℕ) (e' : Fin n → Fin m' × Fin m') (s' t' : Fin m') (V' A' : ℕ),
          IsSpecific e' s' t' V' A' ∧ Nat.Coprime V' A' ∧
            (V / Nat.gcd V A) * (A / Nat.gcd V A) ≤ V' * A'

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n →
      ∀ (m : ℕ) (e : Fin n → Fin m × Fin m) (s t : Fin m) (V A : ℕ), IsSpecific e s t V A →
        ∃ (m' : ℕ) (e' : Fin n → Fin m' × Fin m') (s' t' : Fin m') (V' A' : ℕ),
          IsSpecific e' s' t' V' A' ∧ Nat.Coprime V' A' ∧
            (V / Nat.gcd V A) * (A / Nat.gcd V A) ≤ V' * A'

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a340726_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a340726_c2_R1
