import OMAReductions.R_oeis_a270592_R1_H1_R1_H1_R1_H2_R1

/-!
Separate a coarse gap bound from a restriction on the common primes.
For gaps less than twice the primorial, the product of the common primes
already accounts for the whole gap. Thus the prime restriction only
needs to be established for gaps dividing the shifted left endpoint.
-/

namespace OMA.R_oeis_a270592_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a270592

def H1 : Prop :=
  ∀ n p q : ℕ, Good n p q → q - p < 2 * prim n →
    q - p = ∏ r ∈ (p + 1).primeFactors ∩ (q + 1).primeFactors, r ∧
    q - p ∣ p + 1

def H2 : Prop :=
  ∀ n p q : ℕ, 150 < n → n ≤ 300 → Good n p q →
    (∀ a b : ℕ, Good n a b → p ≤ a) → q - p < 2 * prim n

def H3 : Prop :=
  ∀ n p q : ℕ, 150 < n → n ≤ 300 → Good n p q →
    (∀ a b : ℕ, Good n a b → p ≤ a) → q - p ∣ p + 1 →
    ∀ r ∈ (p + 1).primeFactors ∩ (q + 1).primeFactors, r < Nat.nth Nat.Prime n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a270592_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 n p q hlo hhi _ hg hm
  obtain ⟨he, hd⟩ := h1 n p q hg (h2 n p q hlo hhi hg hm)
  have hb := h3 n p q hlo hhi hg hm hd
  let S := (p + 1).primeFactors ∩ (q + 1).primeFactors
  have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have heq : S = (Finset.range n).image (Nat.nth Nat.Prime) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      have hp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).1
      refine Finset.mem_image.mpr ⟨Nat.count Nat.Prime r, Finset.mem_range.mpr ?_, Nat.nth_count hp⟩
      apply (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      rw [Nat.nth_count hp]
      exact hb r hr
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      exact hg.2.ge
  rw [he]
  change (∏ r ∈ S, r) ≤ prim n
  rw [heq, Finset.prod_image hinj.injOn]
  exact le_rfl

end OMA.R_oeis_a270592_R1_H1_R1_H1_R1_H2_R1_H1_R1
