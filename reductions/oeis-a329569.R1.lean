import OMAStatements.S_oeis_a329569

-- Reduction oeis-a329569.R1 of A329569: For all n >= 0, exactly 9 sums are prime among a(n+i) + a(n+j), 0 <= i < j < 6: lexicographically earliest such sequence of distin
-- Credit: @adavidzh

namespace OMA.R_oeis_a329569_R1
open OMA.S_oeis_a329569

/-- First half. -/
def H1 : Prop :=
  ∀ (s : ℕ → ℕ), Function.Injective s → IsLexEarliest s → Function.Bijective s

/-- Second half. -/
def H2 : Prop :=
  ∀ (s : ℕ → ℕ), ¬ Function.Injective s → IsLexEarliest s → Function.Bijective s

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a329569.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro s
  by_cases hc : Function.Injective s
  · exact @h1 s hc
  · exact @h2 s hc

end OMA.R_oeis_a329569_R1
