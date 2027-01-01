import OMAReductions.R_mo_315679_R2_H2_R1

/-!
Refine H2 at n = 624.
-/

namespace OMA.R_mo_315679_R2_H2_R1_H2_R1

open OMA.S_mo_315679 (PrimeProductsMinusTwo)

def H1 : Prop :=
  ∀ n : ℕ, 312 < n → n ≤ 624 → (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ PrimeProductsMinusTwo σ) ∧
    (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = -1 ∧ PrimeProductsMinusTwo σ)

def H2 : Prop :=
  ∀ n : ℕ, 624 < n → (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ PrimeProductsMinusTwo σ) ∧
    (∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = -1 ∧ PrimeProductsMinusTwo σ)

theorem main : H1 → H2 → OMA.R_mo_315679_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 624
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_315679_R2_H2_R1_H2_R1
