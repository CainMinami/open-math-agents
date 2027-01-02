import OMAReductions.R_OeisA281976_conjecture_R1_H1_R1_H1_R1
import Mathlib

/-! # Factor pairs for the shifted square and a short divisor test

Writing t = g*u and a+t = h*v with g*h = 6 makes the second coordinate u*v.
The remaining part may contain an arbitrary square and a factor of two.
Only primes strictly below the square root of the remaining odd part need testing.
-/

namespace OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H2_R1

/-- A failure in the class 1 modulo 4 has two distinct inert prime factors. -/
def H1 : Prop := ∀ m : ℕ, m%4 = 1 →
    (∀ q : ℕ, q.Prime → q%4 = 3 → q^2 < m → ¬q ∣ m) →
    ∃ x y : ℕ, m = x^2+y^2

/-- Absorb the removed factors by scaling and, if necessary, taking the
sum and absolute difference of two coordinates. -/
def H2 : Prop := ∀ m c d : ℕ, c=1 ∨ c=2 → (∃ x y : ℕ, m = x^2+y^2) →
    ∀ q ∈ (c*d^2*m).primeFactors, q%4=3 → Even (padicValNat q (c*d^2*m))

/-- Find a factor pair and an odd remainder that passes the divisor test. -/
def H3 : Prop := ∀ n : ℕ, 331776 < n → n%4=1 → n%3≠1 →
    (∀ p : ℕ, p.Prime → ¬p^4 ∣ n) →
    ∃ g h u v c d m : ℕ, g*h=6 ∧ g*u ≤ h*v ∧ (c=1 ∨ c=2) ∧
      n = (h*v-g*u)^4 + (u*v)^2 + c*d^2*m ∧ m%4=1 ∧
      ∀ q : ℕ, q.Prime → q%4=3 → q^2 < m → ¬ q ∣ m

theorem main : H1 → H2 → H3 → OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1.H2 := by
  intro test scale find n hn h4 h3 hf _ _
  obtain ⟨g,h,u,v,c,d,m,hgh,hord,hc,he,hm,hs⟩ := find n hn h4 h3 hf
  have hprod : g*u*(h*v-g*u+g*u) = 6*(u*v) := by
    rw [Nat.sub_add_cancel hord, ← hgh]
    ring
  refine ⟨h*v-g*u,g*u,⟨u*v,hprod⟩,?_⟩
  dsimp only
  rw [hprod, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
  have hrem : n-((h*v-g*u)^4+(u*v)^2) = c*d^2*m := by omega
  refine ⟨by omega,?_⟩
  rw [hrem]
  exact scale m c d hc (test m hm hs)

end OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H2_R1
