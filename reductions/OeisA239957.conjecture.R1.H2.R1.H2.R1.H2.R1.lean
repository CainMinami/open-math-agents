import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Count prime divisors of the index on the nonsquare set

For a nonsquare the index is odd, and the prime obstructions are
exactly its distinct prime factors. Double counting the incidences
replaces the family of congruence counts by one additive statistic.
-/
namespace OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∀ g : ZMod p, g ≠ 0 →
    (((p-1).primeFactors.erase 2).filter fun q => g^((p-1)/(2*q)) = -1) =
      if g^((p-1)/2) = -1 then ((p-1)/orderOf g).primeFactors else ∅

def H2 : Prop :=
  ∀ (Q X : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ q k, Decidable (P q k)],
    (∑ q ∈ Q, ((X.filter fun k => P q k).card : ℚ)) =
    ∑ k ∈ X, ((Q.filter fun q => P q k).card : ℚ)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 2551 < p →
    (∀ a : ℕ, p ≠ 2^a+1) →
    (∀ r q : ℕ, q.Prime → Odd q → p ≠ 2^(r+1)*q+1) →
    let Q := (p-1).primeFactors.erase 2
    let g (k : ℕ) := (k : ZMod p)^2 + 1
    let X := (Icc 1 (p-2).sqrt).filter fun k : ℕ => (g k)^((p-1)/2) = -1
    (∑ k ∈ X, (((p-1)/orderOf (g k)).primeFactors.card : ℚ)) ≤
      (X.card : ℚ) * ((∑ q ∈ Q, 1/(q : ℚ)) + 3/5 * ∏ q ∈ Q, (1 - 1/(q : ℚ)))

theorem main : H1 → H2 → H3 → OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ p hp hb ha hq
  let Q := (p-1).primeFactors.erase 2
  let g := fun k : ℕ => (k : ZMod p)^2 + 1
  let S := Icc 1 (p-2).sqrt
  let P := fun q k : ℕ => (g k)^((p-1)/(2*q)) = -1
  let _ : ∀ q k, Decidable (P q k) := fun q k => by unfold P; infer_instance
  have hc : (∑ q ∈ Q, ((S.filter fun k => P q k).card : ℚ)) =
      ∑ k ∈ S.filter (fun k => (g k)^((p-1)/2) = -1), (((p-1)/orderOf (g k)).primeFactors.card : ℚ) := by
    rw [h₂ Q S P, sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hl : k^2 + 1 < p := by
      have hk' := Nat.le_sqrt.mp (mem_Icc.mp hk).2
      rw [sq]
      omega
    have hg : g k ≠ 0 := by
      intro hz
      have hd : p ∣ k^2 + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
      exact hl.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hd)
    have he := h₁ p hp (by omega) (g k) hg
    unfold Q P
    rw [he]
    split_ifs <;> simp
  have ht := h₃ p hp hb ha hq
  dsimp only [mul_one]
  exact hc.trans_le ht

end OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H2_R1
