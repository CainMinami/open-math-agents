import OMAReductions.R_oeis_a397705_c2_R1

/-!
# Reduction oeis-a397705-c2.R1.H2.R1

Split the tail `m > 1000` of the ordered Lemoine statement by the residue of `m` modulo 4:
`H1` covers `m ≡ 1 (mod 4)` and `H2` covers the remaining residues (even `m` are never
exceptions, so `H2` is effectively `m ≡ 3 (mod 4)`).
-/

namespace OMA.R_oeis_a397705_c2_R1_H2_R1

open OMA.S_oeis_a397705_c2

/-- The tail for `m ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1000 < m → m % 4 = 1 → ¬ IsException m

/-- The tail for `m ≢ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 < m → m % 4 ≠ 1 → ¬ IsException m

theorem main : H1 → H2 → OMA.R_oeis_a397705_c2_R1.H2 := by
  intro h1 h2 m hm
  by_cases h : m % 4 = 1
  · exact h1 m hm h
  · exact h2 m hm h

end OMA.R_oeis_a397705_c2_R1_H2_R1
