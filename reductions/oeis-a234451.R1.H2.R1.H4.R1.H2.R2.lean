import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1
import Mathlib

/-!
# Reduction of the second band to five fixed primality statements

For each n between 25001 and 50000, the weighted sum of totients
can be chosen from five values. The exponents are candidates from
OEIS A057732. Primality is a separate obligation.
-/

namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R2

def H1 : Prop := ∀ n : ℕ, 25000 < n → n ≤ 50000 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k+m=n ∧
      3 * Nat.totient k + Nat.totient m ∈ ([24012,24360,24372,27312,124344] : List ℕ)

def H2 : Prop := ∀ e ∈ ([4002,4060,4062,4552,20724] : List ℕ), (2^e+3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234451_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n lo hi
  obtain ⟨k,m,hk,hm,eq,hs⟩ := h1 n lo hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h|h|h|h|h
  · exact ⟨k,m,4002,hk,hm,eq,h,h2 4002 (by decide)⟩
  · exact ⟨k,m,4060,hk,hm,eq,h,h2 4060 (by decide)⟩
  · exact ⟨k,m,4062,hk,hm,eq,h,h2 4062 (by decide)⟩
  · exact ⟨k,m,4552,hk,hm,eq,h,h2 4552 (by decide)⟩
  · exact ⟨k,m,20724,hk,hm,eq,h,h2 20724 (by decide)⟩

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H2_R2
