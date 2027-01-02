import OMAStatements.S_oeis_a235925

-- Reduction oeis-a235925.R1 of A235925: Primes p with q = prime(p) - p + 1 and r = prime(q) - q + 1 both prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a235925_R1
open OMA.S_oeis_a235925

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 1 < m → Set.Infinite {c : Fin m → ℕ | StrictMono c ∧ (∀ k, (c k).Prime) ∧
    ∀ k : Fin m, ∀ h : k.val + 1 < m, c ⟨k.val + 1, h⟩ + c k = pr (c k) + 1}

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 1 < m → Set.Infinite {c : Fin m → ℕ | StrictMono c ∧ (∀ k, (c k).Prime) ∧
    ∀ k : Fin m, ∀ h : k.val + 1 < m, c ⟨k.val + 1, h⟩ + c k = pr (c k) + 1}

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a235925.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a235925_R1
