import OMAReductions.R_oeis_a237594_R1_H2_R1_H2_R1
import Mathlib

/-!
Apply the saved order criterion only at the small prime divisors of p-1.
There can be at most one omitted divisor r. Among residues that already
pass the test at 2, failure at r forces z^((p-1)/(2r)) = -1. Counting
distinct residues bounds the loss by half the square root of p-1.
-/

namespace OMA.R_oeis_a237594_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a237594 Finset
open scoped Classical

def H1 : Prop :=
  ∀ g p : ℕ, p.Prime → 2 < p →
    (IsPrimitiveRootMod g p ↔
    (g : ZMod p) ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 → (g : ZMod p)^((p-1)/r) ≠ 1)

def H2 : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ r : ℕ, 2 < p → r.Prime → 2 < r → r ∣ p-1 →
    let k := (p-1)/(2*r)
    0 < k ∧ 2*k*r=p-1 ∧ ∀ z : ZMod p,
      z^((p-1)/2) ≠ 1 → z^((p-1)/r) = 1 → z^k = -1

def H3 : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ k : ℕ, 0 < k → ∀ S : Finset (ZMod p),
    (∀ z ∈ S, z^k = -1) → S.card ≤ k

def H4 : Prop :=
  ∀ p : ℕ, 4000 < p → p.Prime →
    ¬ IsPrimitiveRootMod 2 p → ¬ IsPrimitiveRootMod 5 p →
    ¬ IsPrimitiveRootMod 52 p → ¬ IsPrimitiveRootMod 877 p →
  let Q := (range p).filter fun q =>
    q.Prime ∧ 2*q < p ∧ (Nat.bell q : ZMod p) ≠ 0 ∧
      ∀ r : ℕ, r.Prime → r ∣ p-1 → r*r ≤ p-1 → (Nat.bell q : ZMod p)^((p-1)/r) ≠ 1
  let V := Q.image fun q => (Nat.bell q : ZMod p)
  (p-1).sqrt < 2*V.card

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a237594_R1_H2_R1_H2_R1.H2 := by
  intro criterion halve roots many p hi hp h2 h5 h52 h877
  have : Fact p.Prime := ⟨hp⟩
  let Q := (range p).filter fun q =>
    q.Prime ∧ 2*q < p ∧ (Nat.bell q : ZMod p) ≠ 0 ∧
      ∀ r : ℕ, r.Prime → r ∣ p-1 → r*r ≤ p-1 → (Nat.bell q : ZMod p)^((p-1)/r) ≠ 1
  let V := Q.image fun q => (Nat.bell q : ZMod p)
  have size : (p-1).sqrt < 2*V.card := many p hi hp h2 h5 h52 h877
  have par : 2 ∣ p-1 := by rcases hp.eq_two_or_odd with h|h <;> omega
  by_contra fail
  have bad (x) (hx : x ∈ V) : ∃ r : ℕ, r.Prime ∧ r ∣ p-1 ∧ (p-1).sqrt < r ∧
      x^((p-1)/(2*r)) = -1 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨_,pr,small,nz,tests⟩ := mem_filter.mp hq
    have miss : ¬ IsPrimitiveRootMod (Nat.bell q) p := fun e => fail ⟨q,pr,small,e⟩
    have err : ¬ ∀ r : ℕ, r.Prime → r ∣ p-1 → (Nat.bell q : ZMod p)^((p-1)/r) ≠ 1 :=
      fun all => miss ((criterion _ _ hp (by omega)).mpr ⟨nz,all⟩)
    push Not at err
    obtain ⟨r,prime,dvd,pow⟩ := err
    have large : p-1 < r*r := lt_of_not_ge fun h =>
      tests r prime dvd h pow
    have ge : 2 < r := by by_contra! h; have := Nat.mul_le_mul h h; omega
    have ns := tests 2 Nat.prime_two par (by omega)
    exact ⟨r,prime,dvd,Nat.sqrt_lt.mpr large,
      (halve p r (by omega) prime ge dvd).2.2 _ ns pow⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨r,pr,dr,lr,_⟩ := bad _ hx
  have ge : 2 < r := by
    by_contra! h
    have hh := Nat.mul_le_mul h h
    have := Nat.sqrt_lt.mp lr
    omega
  let k := (p-1)/(2*r)
  obtain ⟨hk,eq,_⟩ := halve p r (by omega) pr ge dr
  have small : 2*k ≤ (p-1).sqrt := by
    apply Nat.le_sqrt.mpr
    change 2*k*r=p-1 at eq
    have le : 2*k ≤ r := by
      by_contra! h
      have := Nat.mul_le_mul_right r h.le
      have := Nat.sqrt_lt.mp lr
      omega
    exact (Nat.mul_le_mul_left _ le).trans eq.le
  have all (z) (hz : z ∈ V) : z^k = -1 := by
    obtain ⟨s,ps,ds,ls,he⟩ := bad _ hz
    have same : r = s := by
      by_contra ne
      have div := ((Nat.coprime_primes pr ps).mpr ne).mul_dvd_of_dvd_of_dvd dr ds
      have bound := Nat.le_of_dvd (by omega : 0 < p-1) div
      rcases le_total r s with h|h
      · exact (Nat.sqrt_lt.mp lr).not_ge ((Nat.mul_le_mul_left r h).trans bound)
      · exact (Nat.sqrt_lt.mp ls).not_ge ((Nat.mul_le_mul_right s h).trans bound)
    subst s
    exact he
  have bd : V.card ≤ k := roots p k hk V all
  omega

end OMA.R_oeis_a237594_R1_H2_R1_H2_R1_H2_R1
