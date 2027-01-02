import OMAReductions.R_oeis_a273917_R1_H2_R1

/-!
For s congruent to one modulo three, a divisor congruent to two
has a complementary divisor in the same class. It suffices to sieve
through the square root. Surviving s greater than one supply a split
prime both for s and for three times s.
-/

namespace OMA.R_oeis_a273917_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ s : ℕ, 1 < s → s%3 = 1 →
    (∀ d ∈ Icc 2 s.sqrt, d%3 = 2 → ¬ d ∣ s) →
    ∀ d : ℕ, d ∣ s → d%3 = 1

def H2 : Prop :=
  ∀ s m : ℕ, 1 < s → (∀ d : ℕ, d ∣ s → d%3 = 1) → (m = s ∨ m = 3*s) →
    (∀ p ∈ m.primeFactors, p%3 = 2 → Even (m.factorization p)) ∧
      (∃ p ∈ m.primeFactors, p%3 = 1)

def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n →
    let P (u : ℕ × ℕ) := ∃ s ∈ Icc 2 n, s%3 = 1 ∧
      (n = u.1^4 + u.2^5 + s ∨ n = u.1^4 + u.2^5 + 3*s) ∧
      ∀ d ∈ Icc 2 s.sqrt, d%3 = 2 → ¬ d ∣ s
    ∃ a b : ℕ × ℕ, a ≠ b ∧ P a ∧ P b

theorem main : H1 → H2 → H3 → OMA.R_oeis_a273917_R1_H2_R1.H2 := by
  intro small lift cover n hn he _ _
  obtain ⟨a,b,ne,ha,hb⟩ := cover n hn he
  have fact (u : ℕ × ℕ) (h : ∃ s ∈ Icc 2 n, s%3 = 1 ∧
        (n = u.1^4 + u.2^5 + s ∨ n = u.1^4 + u.2^5 + 3*s) ∧
        ∀ d ∈ Icc 2 s.sqrt, d%3 = 2 → ¬ d ∣ s) :
      let m := n-(u.1^4+u.2^5)
      u.1^4+u.2^5 < n ∧
      (∀ p ∈ m.primeFactors, p%3 = 2 → Even (m.factorization p)) ∧
      (∃ p ∈ m.primeFactors, p%3 = 1) := by
    obtain ⟨s,hs,r,e,ok⟩ := h
    have lo : 1 < s := (mem_Icc.mp hs).1
    exact ⟨by omega,lift s _ lo (small s lo r ok) (by omega)⟩
  obtain ⟨la,va,sa⟩ := fact a ha
  obtain ⟨lb,vb,sb⟩ := fact b hb
  exact Or.inr ⟨a.1,a.2,b.1,b.2,ne,la,lb,
    ⟨⟨Nat.sub_pos_of_lt la,va⟩,Or.inr (Or.inr sa)⟩,
    ⟨⟨Nat.sub_pos_of_lt lb,vb⟩,Or.inr (Or.inr sb)⟩⟩

end OMA.R_oeis_a273917_R1_H2_R1_H2_R1
