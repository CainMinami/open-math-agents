import OMAStatements.S_arxiv_2201_02751_c2

-- Reduction arxiv-2201.02751-c2.R1 of Some notes about power residues modulo prime
-- Credit: @adavidzh

namespace OMA.R_arxiv_2201_02751_c2_R1
open OMA.S_arxiv_2201_02751_c2
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (n p : ℕ), n % 2 = 0 → 2 < n → p.Prime → p ≡ 1 [MOD n] →
    ((∃ x : ℤ, x ^ n ≡ 2 [ZMOD p]) ↔ ∃ x : Fin n → ℤ, normForm n x = p)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n p : ℕ), n % 2 ≠ 0 → 2 < n → p.Prime → p ≡ 1 [MOD n] →
    ((∃ x : ℤ, x ^ n ≡ 2 [ZMOD p]) ↔ ∃ x : Fin n → ℤ, normForm n x = p)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2201_02751_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n p
  by_cases hc : n % 2 = 0
  · exact @h1 n p hc
  · exact @h2 n p hc

end OMA.R_arxiv_2201_02751_c2_R1
