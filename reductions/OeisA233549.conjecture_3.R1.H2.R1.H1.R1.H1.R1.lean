import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1
import Mathlib

/-!
Replace the changing cube-root cutoff by the common maximum coming from
(p+1)(n-p). Only primes congruent to one modulo four intervene. For each such
prime, a nonzero totient residue forbids just two opposite shifts of p+1.
-/
namespace OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1
open Finset
open scoped Classical

/-- Every elimination is witnessed by a prime from one uniform range. -/
def H1 : Prop :=
  ∀ n p : ℕ, Even n → p < n → Odd (n-p) →
    let x := (p+1)*(n-p).totient
    (x^2+1).minFac^3 ≤ x^2+1 →
    ∃ q : ℕ, q.Prime ∧ q%4 = 1 ∧ q^3 ≤ ((n+1)^2/4)^2 + 1 ∧ q ∣ x^2+1

/-- A simultaneous choice of the two local residue classes. -/
def H2 : Prop :=
  ∃ r : (q : ℕ) → ZMod q, ∀ q : ℕ, q.Prime → q%4 = 1 →
    (r q)^2 = -1 ∧ ∀ u v : ℕ, q ∣ (u*v)^2+1 →
      ¬q ∣ v ∧
      ((u : ZMod q) = r q * (v : ZMod q)⁻¹ ∨ (u : ZMod q) = -(r q * (v : ZMod q)⁻¹))

/-- Lower bound for avoiding the two classes with a common cutoff. -/
def H3 : Prop :=
  ∀ n : ℕ, 403 < n → Even n → ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →
    let B := ((n+1)^2/4)^2 + 1
    let Q := (range (B+1)).filter (fun q => q.Prime ∧ q%4 = 1 ∧ q^3 ≤ B)
    ∀ r : (q : ℕ) → ZMod q, (∀ q ∈ Q, (r q)^2 = -1) →
    let S := ((range n).filter (fun p => p.Prime ∧ Odd (n-p))).filter fun p =>
      ∀ q ∈ Q, ¬q ∣ (n-p).totient →
        let t := r q * ((n-p).totient : ZMod q)⁻¹
        (↑(p+1:ℕ) : ZMod q) ≠ t ∧ (↑(p+1:ℕ) : ZMod q) ≠ -t
    n ≤ 2 * (Nat.log 2 n)^2 * S.card

theorem main : H1 → H2 → H3 → OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hn he ht
  obtain ⟨r,hr⟩ := h2
  let B := ((n+1)^2/4)^2 + 1
  let Q := (range (B+1)).filter (fun q => q.Prime ∧ q%4 = 1 ∧ q^3 ≤ B)
  let S := ((range n).filter (fun p => p.Prime ∧ Odd (n-p))).filter fun p =>
      ∀ q ∈ Q, ¬q ∣ (n-p).totient →
        let t := r q * ((n-p).totient : ZMod q)⁻¹
        (↑(p+1:ℕ) : ZMod q) ≠ t ∧ (↑(p+1:ℕ) : ZMod q) ≠ -t
  have hlow : n ≤ 2 * (Nat.log 2 n)^2 * S.card := by
    apply h3 n hn he ht r
    intro q hq
    obtain ⟨_,hp,h4,_⟩ := mem_filter.mp hq
    exact (hr q hp h4).1
  apply hlow.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨hcan,havoid⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hcan,?_⟩
  obtain ⟨hlt,_,ho⟩ := mem_filter.mp hcan
  by_contra! hbad
  obtain ⟨q,hq,h4,hb,hd⟩ := h1 n p he (mem_range.mp hlt) ho hbad
  have hm : q ∈ Q := mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_self_pow (by decide : 3 ≠ 0) q).trans hb)),hq,h4,hb⟩
  obtain ⟨hv,hal⟩ := (hr q hq h4).2 (p+1) (n-p).totient hd
  obtain ⟨hl,hu⟩ := havoid q hm hv
  exact hal.elim hl hu

end OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1
