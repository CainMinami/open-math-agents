import OMAReductions.R_mo_513120_R3_H4_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_mo_513120_R3_H4_R1_H2_R1

open OMA.S_mo_513120

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Even n → 3 ≤ (n.primeFactors.erase 2).card →
    ((∃ p s w r : ℕ, p ∈ n.primeFactors.erase 2 ∧ 7 ≤ p ∧ s.Prime ∧ s ≠ 2 ∧
       s ∣ w ∧ w+s+p = n ∧ losing w = true ∧ r ∈ w.primeFactors ∧ 7 ≤ r) ∨
     (∃ p q s w v k : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ 7 ≤ q ∧ q < p ∧
       (s = 3 ∨ s = 5) ∧ s ∣ w ∧ s ∣ v ∧ w+s+p = n ∧ v+s+q = n ∧
       losing w = true ∧ losing v = true ∧
       (∀ r ∈ w.primeFactors, r < 7) ∧ (∀ r ∈ v.primeFactors, r < 7) ∧
       n = p*k ∧ q ≤ k ∧ q*q < n ∧ w < v ∧ v-w < p ∧
       (k-1)*v < k*w ∧ k*w - (k-1)*v < k*q)) → losing n = false

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Even n → 3 ≤ (n.primeFactors.erase 2).card →
    ((∃ p s w r : ℕ, p ∈ n.primeFactors.erase 2 ∧ 7 ≤ p ∧ s.Prime ∧ s ≠ 2 ∧
       s ∣ w ∧ w+s+p = n ∧ losing w = true ∧ r ∈ w.primeFactors ∧ 7 ≤ r) ∨
     (∃ p q s w v k : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ 7 ≤ q ∧ q < p ∧
       (s = 3 ∨ s = 5) ∧ s ∣ w ∧ s ∣ v ∧ w+s+p = n ∧ v+s+q = n ∧
       losing w = true ∧ losing v = true ∧
       (∀ r ∈ w.primeFactors, r < 7) ∧ (∀ r ∈ v.primeFactors, r < 7) ∧
       n = p*k ∧ q ≤ k ∧ q*q < n ∧ w < v ∧ v-w < p ∧
       (k-1)*v < k*w ∧ k*w - (k-1)*v < k*q)) → losing n = false

theorem main : H1 → H2 → OMA.R_mo_513120_R3_H4_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_513120_R3_H4_R1_H2_R1
