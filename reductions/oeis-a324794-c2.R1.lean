import OMAStatements.S_oeis_a324794_c2

-- Reduction oeis-a324794-c2.R1 of A324794: Conjectured value of N(2^n), defined by property that the Jensen polynomial J^{2^n,m}_p(X) is hyperbolic for m >= N(2^n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a324794_c2_R1
open OMA.S_oeis_a324794_c2
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (n : Fin 6), Nonempty (Fin 6) → IsLeast {N : ℕ | 1 ≤ N ∧ ∀ m, N ≤ m → IsHyperbolic (jensen (2 ^ (n : ℕ)) m)} (listed n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : Fin 6), ¬ Nonempty (Fin 6) → IsLeast {N : ℕ | 1 ≤ N ∧ ∀ m, N ≤ m → IsHyperbolic (jensen (2 ^ (n : ℕ)) m)} (listed n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a324794_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : Nonempty (Fin 6)
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a324794_c2_R1
