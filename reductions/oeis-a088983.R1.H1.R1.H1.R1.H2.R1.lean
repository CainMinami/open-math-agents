import OMAReductions.R_oeis_a088983_R1_H1_R1_H1_R1
import Mathlib

/-! # Adjacent prime powers on the base-three axis

The odd part of the upper even offset cannot be a square, since
factoring a difference of squares would give two powers of three
differing by two. Neither quotient can be a cube modulo nine.
-/

namespace OMA.R_oeis_a088983_R1_H1_R1_H1_R1_H2_R1

theorem noCube (x e : ℕ) (he : 2 ≤ e)
    (h : 3^e = 2*x^3+1 ∨ 3^e+1 = 4*x^3) : False := by
  have hd : 9 ∣ 3^e := pow_dvd_pow 3 he
  have ht : ∀ i : Fin 9, (i.val^3)%9=0 ∨ (i.val^3)%9=1 ∨ (i.val^3)%9=8 := by decide
  have hres : x^3%9=0 ∨ x^3%9=1 ∨ x^3%9=8 := by
    rw [Nat.pow_mod]
    exact ht ⟨x%9,Nat.mod_lt _ (by decide)⟩
  omega

theorem orderNine {p e : ℕ} (hp : p.Prime) (he : e.Prime) (ho : Odd p)
    (h : p ∣ 3^e-1 ∨ p ∣ 3^e+1) : e ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h9 : (9:ZMod p)^e = 1 := by
    rw [show (9:ZMod p)=3^2 by norm_num,← pow_mul,mul_comm,pow_mul]
    rcases h with h|h
    · have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hz
      push_cast at hz
      rw [sub_eq_zero.mp hz,one_pow]
    · have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
      push_cast at hz
      rw [eq_neg_of_add_eq_zero_left hz]
      norm_num
  have hn : (9:ZMod p) ≠ 1 := by
    intro h1
    have h8 : (↑(8:ℕ) : ZMod p) = 0 := by push_cast; linear_combination h1
    have hd : p ∣ 2^3 := (ZMod.natCast_eq_zero_iff _ _).mp h8
    have ht := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    have := Nat.odd_iff.mp ho
    omega
  have h0 : (9:ZMod p) ≠ 0 := by
    intro h0
    rw [h0,zero_pow he.ne_zero] at h9
    exact zero_ne_one h9
  have hor := ((Nat.dvd_prime he).mp (orderOf_dvd_of_pow_eq_one h9)).resolve_left
    (mt orderOf_eq_one_iff.mp hn)
  rw [← hor]
  exact ZMod.orderOf_dvd_card_sub_one h0

theorem threeMod {e : ℕ} (hl : 7 ≤ e) (he : e.Prime) : 3^e%8=3 := by
  obtain ⟨j,rfl⟩ := he.odd_of_ne_two (by omega)
  have hu : 3^(2*j+1) ≡ 3 [MOD 8] := by
    rw [pow_succ,pow_mul]
    simpa using ((show 3^2 ≡ 1 [MOD 8] by decide).pow j).mul_right 3
  exact hu

/-- The lower quotient has prime base 1 modulo twice the exponent. -/
def H1 : Prop := ∀ e : ℕ, 7 ≤ e → e.Prime → IsPrimePow ((3^e-1)/2) →
    ∃ p k : ℕ, p.Prime ∧ 2*e ∣ p-1 ∧ ¬3 ∣ k ∧ 3^e = 2*p^k+1

/-- The upper quotient has prime base 1 modulo six times the exponent. -/
def H2 : Prop := ∀ e : ℕ, 7 ≤ e → e.Prime → IsPrimePow ((3^e+1)/4) →
    ∃ q l : ℕ, q.Prime ∧ 6*e ∣ q-1 ∧ Odd l ∧ ¬3 ∣ l ∧ 3^e+1 = 4*q^l

/-- Exclude the two central neighbours in the resulting system. -/
def H3 : Prop := ∀ e p q k l r : ℕ, 7 ≤ e → e.Prime →
    p.Prime → 2*e ∣ p-1 → ¬3 ∣ k → q.Prime → 6*e ∣ q-1 → Odd l → ¬3 ∣ l →
    3^e = 2*p^k+1 → p^k+1 = 2*q^l → r.Prime → 3*r = 4*p^k+5 →
    (4*p^k+1).primeFactors.card ≠ 2 ∨ (4*p^k+3).primeFactors.card ≠ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a088983_R1_H1_R1_H1_R1.H2 := by
  intro lower upper exclude e hl he hprime hm hp
  obtain ⟨p,k,hp',hd,hk,hleft⟩ := lower e hl he hm
  obtain ⟨q,l,hq,hd',ho,hc,hright⟩ := upper e hl he hp
  have hv : 3^e = 3*3^(e-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ e)]
  rw [show 2*3^e-1 = 4*p^k+1 by omega,show 2*3^e+1 = 4*p^k+3 by omega]
  exact exclude e p q k l _ hl he hp' hd hk hq hd' ho hc hleft
    (by omega) hprime (by omega)

end OMA.R_oeis_a088983_R1_H1_R1_H1_R1_H2_R1
