import OMAReductions.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Replace the odd component by its prime powers. Their geometric sums contribute
additively to the valuations of the divisor sum. Since k and m are odd, the
exponent of two is forced by those contributions. Only the odd part of the
balance needs to be matched in H3.
-/

namespace OMA.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ s, p.Prime ∧ p % 2 = 1) →
    let g := fun p => ∑ i ∈ range (e p + 1), p ^ i
    ∃ m : ℕ, 1 ≤ m ∧ m % 2 = 1 ∧ 0 < (∑ d ∈ m.divisors, d) ∧
      (∀ q, m.factorization q = ∑ p ∈ s, (p ^ e p).factorization q) ∧
      ∀ q, (∑ d ∈ m.divisors, d).factorization q = ∑ p ∈ s, (g p).factorization q

def H2 : Prop :=
  ∀ k m t : ℕ, k % 2 = 1 → m % 2 = 1 → 0 < t →
    let a := t.factorization 2
    let b : ℕ := if a = 0 then 1 else 2 ^ a + 1
    (∀ q : ℕ, q ≠ 2 → b.factorization q + t.factorization q =
      k.factorization q + m.factorization q) →
    t = k * m ∨ (1 ≤ a ∧ (2 ^ a + 1) * t = k * 2 ^ a * m)

def H3 : Prop :=
  ∀ k : ℕ, 454 < k → k ≤ 606 → k % 2 = 1 →
    ∃ (s : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ s, p.Prime ∧ p % 2 = 1) ∧
      let g := fun p => ∑ i ∈ range (e p + 1), p ^ i
      let v := fun q => ∑ p ∈ s, (g p).factorization q
      let b : ℕ := if v 2 = 0 then 1 else 2 ^ v 2 + 1
      ∀ q : ℕ, q ≠ 2 → b.factorization q + v q =
        k.factorization q + ∑ p ∈ s, (p ^ e p).factorization q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 k hl _ hu hk
  obtain ⟨s, e, hs, he⟩ := h3 k hl hu hk
  obtain ⟨m, hm, ho, ht, hmval, htval⟩ := h1 s e hs
  have h := h2 k m (∑ d ∈ m.divisors, d) hk ho ht
  dsimp only at h he
  have hb := h (by
    intro q hq
    rw [htval 2, htval q, hmval q]
    exact he q hq)
  rcases hb with heq | ⟨ha, heq⟩
  · exact Or.inl ⟨m, hm, ho, heq⟩
  · exact Or.inr ⟨_, m, ha, hm, ho, heq⟩

end OMA.R_oeis_a092356_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
