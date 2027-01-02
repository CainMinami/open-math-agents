import OMAReductions.R_oeis_a321610_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 622.
-/

namespace OMA.R_oeis_a321610_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 311 < m → m ≤ 622 → ∃ f : Fin m ≃ Fin m, ∀ i : Fin m,
    Nat.Prime ((2*i.val+1)^2 + (2*i.val+1)*(2*(f i).val+2) + (2*(f i).val+2)^2)

def H2 : Prop :=
  ∀ m : ℕ, 622 < m → ∃ f : Fin m ≃ Fin m, ∀ i : Fin m,
    Nat.Prime ((2*i.val+1)^2 + (2*i.val+1)*(2*(f i).val+2) + (2*(f i).val+2)^2)

theorem main : H1 → H2 → OMA.R_oeis_a321610_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 622
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a321610_R1_H2_R1_H1_R1_H2_R1
