import OMAReductions.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! # A sieve on the position of the missing binary digit -/

namespace OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- Removing bit j from a block of N ones gives weight N-1. -/
def H1 : Prop := ∀ N j : ℕ, j < N →
  ∃ x : ℕ, x + 2^j + 1 = 2^N ∧ (Nat.digits 2 x).sum = N-1

/-- A composite candidate forces the missing position into a forbidden
residue class modulo the multiplicative order of two. -/
def H2 : Prop := ∀ N j x : ℕ, 3 ≤ N → 1 ≤ j → j < N →
  x + 2^j + 1 = 2^N → ¬ x.Prime →
  ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q^2 < 2^N ∧
    let t := orderOf (2 : ZMod q)
    ¬ t ∣ N ∧ ¬ t ∣ (N-j) ∧ (2 : ZMod q)^(N%t) = 2^(j%t) + 1

/-- The modular obstructions do not cover all possible positions. -/
def H3 : Prop := ∀ k : ℕ, 153 < k → k ≤ 303 →
  let N := 2^k
  ∃ j : ℕ, 1 ≤ j ∧ j < N ∧
    ∀ q : ℕ, q.Prime → 2 < q → q^2 < 2^N →
      let t := orderOf (2 : ZMod q)
      ¬ t ∣ N → ¬ t ∣ (N-j) → (2 : ZMod q)^(N%t) ≠ 2^(j%t) + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro weight detect avoid k hlo _ hhi
  obtain ⟨j,hj,hu,hgood⟩ := avoid k hlo hhi
  obtain ⟨x,he,hw⟩ := weight (2^k) j hu
  refine ⟨x,?_,hw,by rw [← he]; exact Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
  by_contra h
  have hl : k < 2^k := Nat.lt_two_pow_self
  obtain ⟨q,hq,hq2,hb,hN,hj',heq⟩ := detect _ j x (by omega : 3 ≤ 2^k) hj hu he h
  exact hgood q hq hq2 hb hN hj' heq

end OMA.R_oeis_a177768_R1_H1_R1_H1_R1_H2_R1_H1_R1
