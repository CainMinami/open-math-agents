import OMAReductions.R_oeis_a321610_R1_H1_R1

/-!
Refine H2 at n = 618.
-/

namespace OMA.R_oeis_a321610_R1_H1_R1_H2_R1

open OMA.S_oeis_a321610

def H1 : Prop :=
  ∀ n : ℕ, 309 < n → n ≤ 618 → ∃ f : Fin (n / 2) ≃ Fin (n / 2),
      ∀ i : Fin (n / 2),
        Nat.Prime ((2 * i.val + 1 + 2 * (n % 2)) ^ 2 + (2 * (f i).val + 2) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 618 < n → ∃ f : Fin (n / 2) ≃ Fin (n / 2),
      ∀ i : Fin (n / 2),
        Nat.Prime ((2 * i.val + 1 + 2 * (n % 2)) ^ 2 + (2 * (f i).val + 2) ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a321610_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 618
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a321610_R1_H1_R1_H2_R1
