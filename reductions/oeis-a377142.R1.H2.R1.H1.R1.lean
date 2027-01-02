import OMAReductions.R_oeis_a377142_R1_H2_R1
import Mathlib

/-!
For dyadic blocks use decreasing weights (i+2)/(i+1). Prefix counts
below a line of slope two force the corresponding product to grow at
most quadratically. The proof keeps the unused prefix allowance as
an extra power of the next weight. Only a multiplicative growth
estimate remains.
-/

namespace OMA.R_oeis_a377142_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (P : ℕ → Prop) [DecidablePred P] (n : ℕ),
    ((Icc 3 (2^n)).filter P).card =
    ∑ i ∈ range n, ((Ioc (2^i) (2^(i+1))).filter fun p => 3 ≤ p ∧ P p).card

def H2 : Prop :=
  ∀ (f : ℕ → ℕ) (B : ℕ), (∀ n, (∑ i ∈ range n, f i) ≤ B+2*n) →
    ∀ n : ℕ, (∏ i ∈ range n, (((i:ℚ)+2)/(i+1))^(f i)) ≤ (2:ℚ)^B*(n+1)^2

def H3 : Prop :=
  let f := fun i : ℕ => ((Ioc (2^i) (2^(i+1))).filter fun p : ℕ =>
      3 ≤ p ∧ p.Prime ∧
      (∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → 2^p ≤ q^3)).card
  ∀ B : ℕ, ∃ n : ℕ, (2:ℚ)^B*(n+1)^2 < ∏ i ∈ range n, (((i:ℚ)+2)/(i+1))^(f i)



theorem main : H1 → H2 → H3 → OMA.R_oeis_a377142_R1_H2_R1.H1 := by
  intro partition growth excess N
  let P := fun p : ℕ => p.Prime ∧
      (∀ q : ℕ, q.Prime → orderOf (2 : ZMod q) = p → 2^p ≤ q^3)
  let f := fun i : ℕ => ((Ioc (2^i) (2^(i+1))).filter fun p => 3 ≤ p ∧ P p).card
  obtain ⟨n,prod⟩ := excess (2^N)
  by_contra! bad
  have bound (k : ℕ) : (∑ i ∈ range k, f i) ≤ 2^N+2*k := by
    unfold f
    rw [← partition P k]
    by_cases e : N ≤ k
    · exact (le_of_lt (bad k e)).trans (Nat.le_add_left _ _)
    · have a : ((Icc 3 (2^k)).filter P).card ≤ (Icc 3 (2^k)).card := card_filter_le _ _
      rw [Nat.card_Icc] at a
      have b : (2:ℕ)^k ≤ 2^N := Nat.pow_le_pow_right (by decide) (by omega)
      have sub (x : ℕ) : x+1-3 ≤ x := by omega
      exact a.trans ((sub _).trans (b.trans (Nat.le_add_right _ _)))
  exact prod.not_ge (growth f (2^N) bound n)

end OMA.R_oeis_a377142_R1_H2_R1_H1_R1
