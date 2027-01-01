import OMAReductions.R_OeisA67720_prime_add_one_of_a_R1_H2_R1
import Mathlib

/-!
A067720. A repeated prime of the quadratic value must occur in a
shifted prime of the successor, with both the prime and its cofactor
bounded below in terms of that repeated prime. For a squarefree value,
the product modulo eight controls the borderline 2-adic valuation.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, (301 < k ∧ Even k ∧ (k^2+1).totient = k*(k+1).totient ∧
    (∀ p d : ℕ, p.Prime → k = p*d → p ≤ d^2) ∧
    (∀ a : ℕ, k+1 ≠ 3^a ∧ k+1 ≠ 5^a)) → (∃ q : ℕ, q.Prime ∧ q^2 ∣ k^2+1) →
    (∀ q : ℕ, q.Prime → q^2 ∣ k^2+1 → (∃ p d : ℕ, p.Prime ∧ k+1 = p*d ∧ q ∣ p-1 ∧ 2*q+1 ≤ p ∧
    3 ≤ d ∧ q ∣ (d-1)^2+1 ∧ d < 2*q*(d-d.totient) ∧ 4*q^3 < (k+1)^2)) → False

def H2 : Prop :=
  ∀ k : ℕ, (301 < k ∧ Even k ∧ (k^2+1).totient = k*(k+1).totient ∧
    (∀ p d : ℕ, p.Prime → k = p*d → p ≤ d^2) ∧
    (∀ a : ℕ, k+1 ≠ 3^a ∧ k+1 ≠ 5^a)) → Squarefree (k^2+1) → 3 ≤ (k^2+1).primeFactors.card →
    64 ∣ k*(k+1).totient → (4 ∣ k → 128 ∣ k*(k+1).totient) → (k+1).Prime

def H3 : Prop :=
  ∀ k : ℕ, Even k → (k^2+1).totient = k*(k+1).totient →
    ∀ q : ℕ, q.Prime → q^2 ∣ k^2+1 → (∃ p d : ℕ, p.Prime ∧ k+1 = p*d ∧ q ∣ p-1 ∧ 2*q+1 ≤ p ∧
    3 ≤ d ∧ q ∣ (d-1)^2+1 ∧ d < 2*q*(d-d.totient) ∧ 4*q^3 < (k+1)^2)

def H4 : Prop :=
  ∀ k : ℕ, 4 ∣ k → Squarefree (k^2+1) → 3 ≤ (k^2+1).primeFactors.card →
    128 ∣ (k^2+1).totient

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1.H2 := by
  intro h3 h4 h1 h2 k hk he hd hf hn hs hv hx
  by_cases sf : Squarefree (k^2+1)
  · have hp := Nat.prod_primeFactors_of_squarefree sf
    have hc : 3 ≤ (k^2+1).primeFactors.card := by
      by_contra! hc
      have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by nlinarith : 1 < k^2+1))
      rcases (show (k^2+1).primeFactors.card = 1 ∨ (k^2+1).primeFactors.card = 2 by omega)
        with e|e
      · obtain ⟨p,hp'⟩ := Finset.card_eq_one.mp e
        have pr := Nat.prime_of_mem_primeFactors (show p ∈ (k^2+1).primeFactors by simp [hp'])
        rw [hp',Finset.prod_singleton] at hp
        exact hn (hp ▸ pr)
      · obtain ⟨p,q,ne,eq⟩ := Finset.card_eq_two.mp e
        have p' := Nat.prime_of_mem_primeFactors (show p ∈ (k^2+1).primeFactors by simp [eq])
        have q' := Nat.prime_of_mem_primeFactors (show q ∈ (k^2+1).primeFactors by simp [eq])
        rw [eq,Finset.prod_insert (by simp [ne]),Finset.prod_singleton] at hp
        exact hs p q p' q' hp.symm
    apply h4 k ⟨hk,he,hd,hf,hx⟩ sf hc (hv sf)
    intro ha
    rw [← hd]
    exact h2 k ha sf hc
  · rw [Nat.squarefree_iff_prime_squarefree] at sf
    push Not at sf
    obtain ⟨q,hq,hq'⟩ := sf
    exact (h3 k ⟨hk,he,hd,hf,hx⟩ ⟨q,hq,by rwa [sq]⟩ (h1 k he hd)).elim

end OMA.R_OeisA67720_prime_add_one_of_a_R1_H2_R1_H2_R1
