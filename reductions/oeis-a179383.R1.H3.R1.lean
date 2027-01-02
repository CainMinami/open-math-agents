import OMAReductions.R_oeis_a179383_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A179383
-- Source: https://www.math.tau.ac.il/~rudnick/courses/sieves2015/artin.pdf (Artin sieve)
/-
Use the elementary product bound on primes of small order in the short
interval. The first input counts two congruence classes. The second counts
only odd prime obstructions whose complementary exponent exceeds sqrt(p/16).
Both estimates are sought just at the prime squares in the parent step.
-/

namespace OMA.R_oeis_a179383_R1_H3_R1

open Finset
open OMA.R_oeis_a179383_R1 (residueEnd)
open scoped Classical

private theorem few_small {p T : ℕ} (hp : 3 ≤ p) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q.Prime ∧ p ≤ q ∧ orderOf (2 : ZMod q) ≤ T) :
    Nat.log 2 p * S.card ≤ T^2 := by
  let M := ∏ k ∈ Icc 1 T, (2^k-1 : ℕ)
  have pos : 0 < M := by
    refine prod_pos ?_
    intro k hk
    have := (mem_Icc.mp hk).1
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega))
  have sub : S ⊆ M.primeFactors := by
    intro q hq
    obtain ⟨pr,ge,small⟩ := hs q hq
    have r := residueEnd (show 1 < q by omega)
    have nz : orderOf (2 : ZMod q) ≠ 0 := by
      have : Fact q.Prime := ⟨pr⟩
      have unit := OMA.R_oeis_a179383_R1.twoUnit (pr.odd_of_ne_two (by omega))
      exact (Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one unit.ne_zero)
          (by omega : 0 < q-1)).ne'
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,pos.ne'⟩
    have hm := Nat.mod_add_div (2^orderOf (2 : ZMod q)) q
    have div : q ∣ 2^orderOf (2 : ZMod q)-1 := by
      rw [r] at hm
      exact ⟨2^orderOf (2 : ZMod q)/q, by omega⟩
    exact div.trans (dvd_prod_of_mem (fun k : ℕ => 2^k-1)
      (mem_Icc.mpr ⟨by omega,small⟩))
  have dv := (prod_dvd_prod_of_subset S M.primeFactors id sub).trans
    (Nat.prod_primeFactors_dvd M)
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (Nat.log 2 p * S.card) = ∏ _q ∈ S, 2 ^ Nat.log 2 p := by rw [pow_mul,prod_const]
    _ ≤ ∏ q ∈ S, id q := prod_le_prod' (fun q hq =>
      (Nat.pow_log_le_self 2 (by omega : p ≠ 0)).trans (hs q hq).2.1)
    _ ≤ M := Nat.le_of_dvd pos dv
    _ ≤ ∏ _k ∈ Icc 1 T, 2 ^ T := by
      apply prod_le_prod'
      intro k hk
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hk).2)
    _ = 2 ^ (T^2) := by rw [prod_const,Nat.card_Icc,Nat.add_sub_cancel,← pow_mul,sq]

private theorem obstruction {q T : ℕ} (pr : q.Prime) (res : q%8 = 3 ∨ q%8 = 5)
    (large : T < orderOf (2 : ZMod q)) (bad : orderOf (2 : ZMod q) ≠ q-1) :
    ∃ r ∈ (q-1).primeFactors, 2 < r ∧ T < (q-1)/r ∧ (2 : ZMod q)^((q-1)/r) = 1 := by
  have : Fact q.Prime := ⟨pr⟩
  have qt : q ≠ 2 := by omega
  have unit := OMA.R_oeis_a179383_R1.twoUnit (pr.odd_of_ne_two qt)
  obtain ⟨k,hk⟩ := ZMod.orderOf_dvd_card_sub_one unit.ne_zero
  have nk : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    exact bad hk.symm
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd nk
  obtain ⟨s,hs⟩ := rd
  have eq : q-1 = r*(orderOf (2 : ZMod q)*s) := by rw [hk,hs]; ring
  have div : (q-1)/r = orderOf (2 : ZMod q)*s := by
    rw [eq,Nat.mul_div_cancel_left _ rp.pos]
  have sp : 1 ≤ s := by
    by_contra! h
    rw [show s=0 by omega,mul_zero,mul_zero] at eq
    omega
  have pow : (2 : ZMod q)^((q-1)/r) = 1 := by
    rw [div,pow_mul,pow_orderOf_eq_one,one_pow]
  refine ⟨r,Nat.mem_primeFactors.mpr ⟨rp,⟨_,eq⟩,by omega⟩,?_,?_,pow⟩
  · have := rp.two_le
    by_contra! h
    have rr : r = 2 := by omega
    rw [rr,show (q-1)/2 = q/2 by omega] at pow
    have ch : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    have isq := (FiniteField.isSquare_iff ch unit.ne_zero).mpr (by rwa [ZMod.card])
    have := (ZMod.exists_sq_eq_two_iff qt).mp isq
    omega
  · rw [div]
    exact lt_of_lt_of_le large (Nat.le_mul_of_pos_right _ sp)

/-- A lower bound involving only primes in two progressions. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
    orderOf (2 : ZMod (p^2)) = (p^2).totient →
    let A := (Ioo (p^2).totient (p^2)).filter fun q => q.Prime ∧ (q%8 = 3 ∨ q%8 = 5)
    p < 4 * (Nat.log 2 p * A.card)

/-- An upper bound for obstructions from odd primes with large complementary exponent. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
    orderOf (2 : ZMod (p^2)) = (p^2).totient →
    let A := (Ioo (p^2).totient (p^2)).filter fun q => q.Prime ∧ (q%8 = 3 ∨ q%8 = 5)
    let B := A.filter fun q => ∃ r ∈ (q-1).primeFactors, 2 < r ∧
      Nat.sqrt (p/16) < (q-1)/r ∧ (2 : ZMod q)^((q-1)/r) = 1
    6 * (Nat.log 2 p * B.card) ≤ p

theorem main : H1 → H2 → OMA.R_oeis_a179383_R1.H3 := by
  rintro ⟨N,hN⟩ ⟨M,hM⟩
  refine ⟨max 3 (max N M),?_⟩
  intro p hp big full
  have hp3 : 3 ≤ p := by omega
  have ht : p ≤ (p^2).totient := by
    rw [Nat.totient_prime_pow_succ hp 1,pow_one]
    exact Nat.le_mul_of_pos_right _ (by omega)
  let A := (Ioo (p^2).totient (p^2)).filter fun q => q.Prime ∧ (q%8 = 3 ∨ q%8 = 5)
  let T := Nat.sqrt (p/16)
  let B := A.filter fun q => ∃ r ∈ (q-1).primeFactors, 2 < r ∧
    T < (q-1)/r ∧ (2 : ZMod q)^((q-1)/r) = 1
  let S := A.filter fun q => orderOf (2 : ZMod q) ≤ T
  have many : p < 4 * (Nat.log 2 p * A.card) := hN p hp (by omega) full
  have few : 6 * (Nat.log 2 p * B.card) ≤ p := hM p hp (by omega) full
  have small : Nat.log 2 p * S.card ≤ p/16 := by
    refine le_trans (few_small (T := T) hp3 S ?_) ?_
    · intro q hq
      obtain ⟨ha,lt⟩ := mem_filter.mp hq
      obtain ⟨hi,hpr,_⟩ := mem_filter.mp ha
      exact ⟨hpr,ht.trans (mem_Ioo.mp hi).1.le,lt⟩
    · rw [sq]
      exact Nat.sqrt_le _
  by_contra absent
  have sub : A ⊆ S ∪ B := by
    intro q hq
    obtain ⟨hi,pr,res⟩ := mem_filter.mp hq
    by_cases short : orderOf (2 : ZMod q) ≤ T
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,short⟩)
    have bad : orderOf (2 : ZMod q) ≠ q-1 :=
      fun he => absent ⟨q,pr,he,mem_Ioo.mp hi⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hq,obstruction pr res (lt_of_not_ge short) bad⟩)
  have size := Nat.mul_le_mul_left (Nat.log 2 p) ((card_le_card sub).trans (card_union_le S B))
  rw [mul_add] at size
  omega

end OMA.R_oeis_a179383_R1_H3_R1
