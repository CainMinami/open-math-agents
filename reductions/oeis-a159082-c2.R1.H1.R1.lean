import OMAReductions.R_oeis_a159082_c2_R1

/-!
# A local-density product and signed errors for the quadratic sieve

At p the actual loss A(p) counts newly discarded indices. The model
loss is the fraction of roots modulo p times the surviving count R(p).
Weight the difference by the product of all subsequent retention factors.
This gives an exact finite identity, with no independence assumption.

The two open estimates use a main term of at least 5X/(16k) and
a signed shortfall strictly below X/(16k) on arbitrarily large scales.
-/

open Finset
namespace OMA.R_oeis_a159082_c2_R1_H1_R1

/-- Telescoping with the remaining product as integrating factor. -/
def H1 : Prop := ∀ (z : ℕ) (w R A : ℕ → ℚ), (∀ p, R (p+1) + A p = R p) →
  R z + (∑ p ∈ range z, (A p - (1-w p)*R p) * ∏ q ∈ Ico (p+1) z, w q) =
    R 0 * ∏ p ∈ range z, w p

/-- Exact initial size and loss at every level, including composite levels. -/
def H2 : Prop := ∀ X : ℕ,
  let R := fun j : ℕ => (((Ico X (2*X)).filter fun n : ℕ =>
    j ≤ (n^2+5040).minFac).card : ℚ)
  let A := fun j : ℕ => (((Ico X (2*X)).filter fun n : ℕ =>
    (n^2+5040).minFac = j).card : ℚ)
  R 0 = X ∧ ∀ p, R (p+1) + A p = R p

/-- Euler product estimate for local root densities. -/
def H3 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  let w := fun p : ℕ => if p.Prime then
    (1 : ℚ) - (((range p).filter fun r => p ∣ r^2+5040).card : ℚ) / p else 1
  (5 : ℚ) ≤ 16 * k * ∏ p ∈ range (2*4^k), w p

/-- Signed error estimate along an unbounded subsequence of scales. -/
def H4 : Prop := ∀ K : ℕ, ∃ k ≥ K,
  let X : ℕ := 8^k
  let z : ℕ := 2*4^k
  let w := fun p : ℕ => if p.Prime then
    (1 : ℚ) - (((range p).filter fun r => p ∣ r^2+5040).card : ℚ) / p else 1
  let R := fun j : ℕ => (((Ico X (2*X)).filter fun n : ℕ =>
    j ≤ (n^2+5040).minFac).card : ℚ)
  let A := fun j : ℕ => (((Ico X (2*X)).filter fun n : ℕ =>
    (n^2+5040).minFac = j).card : ℚ)
  16 * (k : ℚ) * (∑ p ∈ range z,
    (A p - (1-w p)*R p) * ∏ q ∈ Ico (p+1) z, w q) < (X : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a159082_c2_R1.H1 := by
  rintro h₁ h₂ ⟨M,h₃⟩ h₄ K
  obtain ⟨k,hk,he⟩ := h₄ (max K M)
  let X : ℕ := 8^k
  let z : ℕ := 2*4^k
  let w := fun p : ℕ => if p.Prime then
    (1 : ℚ) - (((range p).filter fun r => p ∣ r^2+5040).card : ℚ) / p else 1
  let R := fun j : ℕ => (((Ico X (2*X)).filter fun n : ℕ =>
    j ≤ (n^2+5040).minFac).card : ℚ)
  let A := fun j : ℕ => (((Ico X (2*X)).filter fun n : ℕ =>
    (n^2+5040).minFac = j).card : ℚ)
  obtain ⟨h0,hd⟩ : R 0 = X ∧ ∀ p, R (p+1) + A p = R p := h₂ X
  let E := ∑ p ∈ range z, (A p - (1-w p)*R p) * ∏ q ∈ Ico (p+1) z, w q
  change 16 * (k : ℚ) * E < X at he
  have hp : (5 : ℚ) ≤ 16 * k * ∏ p ∈ range z, w p := h₃ k (by omega)
  have ht : R z + E = R 0 * ∏ p ∈ range z, w p := h₁ z w R A hd
  rw [h0] at ht
  have hb : (X : ℚ) < 4 * k * R z := by
    have hmul := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℚ) X)
    have hscale := congrArg (fun v : ℚ => 16*k*v) ht
    linarith only [he,hmul,hscale]
  refine ⟨k, by omega, ?_⟩
  dsimp only [R] at hb
  change X < 4 * k * ((Ico X (2*X)).filter fun n : ℕ => z ≤ (n^2+5040).minFac).card
  exact_mod_cast hb

end OMA.R_oeis_a159082_c2_R1_H1_R1
