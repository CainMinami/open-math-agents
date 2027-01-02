import OMAReductions.R_mo_445673_R2_H4_R1_H2_R1

/-!
Refine H2 at n = 604.
-/

namespace OMA.R_mo_445673_R2_H4_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 604 → X ∣ OMA.S_mo_445673.f n → Irreducible (OMA.S_mo_445673.f n /ₘ X) →
    Nat.card (OMA.S_mo_445673.f n /ₘ X).Gal =
      (OMA.S_mo_445673.f n /ₘ X).natDegree.factorial

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → X ∣ OMA.S_mo_445673.f n → Irreducible (OMA.S_mo_445673.f n /ₘ X) →
    Nat.card (OMA.S_mo_445673.f n /ₘ X).Gal =
      (OMA.S_mo_445673.f n /ₘ X).natDegree.factorial

theorem main : H1 → H2 → OMA.R_mo_445673_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 604
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_445673_R2_H4_R1_H2_R1_H2_R1
