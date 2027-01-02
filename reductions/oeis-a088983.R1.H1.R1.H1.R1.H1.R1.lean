import OMAReductions.R_oeis_a088983_R1_H1_R1_H1_R1
import Mathlib

/-! # Two linked prime powers forced on the base-two axis

The left neighbour is divisible by 5 exactly once. The prime power
coming from the outer offset has base 1 + (24a+18)e, by considering
the order of four and reducing the base modulo 24.
-/

namespace OMA.R_oeis_a088983_R1_H1_R1_H1_R1_H1_R1

theorem oddBase {n : ℕ} (h : IsPrimePow n) (hr : n%24 = 19) :
    ∃ p k : ℕ, p.Prime ∧ p%24=19 ∧ Odd k ∧ n=p^k := by
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff n).mp h
  have hs : ∀ r : ℕ, r^2%24 ≠ 19 := by
    intro r
    rw [Nat.pow_mod]
    have htab : ∀ i : Fin 24, (i.val^2)%24 ≠ 19 := by decide
    exact htab ⟨r%24,Nat.mod_lt _ (by decide)⟩
  have ho : Odd k := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨l,rfl⟩
    rw [← mul_two, pow_mul] at hr
    exact hs _ hr
  have hp2 : ¬2 ∣ p := fun hd => (show ¬2 ∣ p^k by omega) (dvd_pow hd (by
    have := Nat.odd_iff.mp ho; omega : k ≠ 0))
  have hp3 : ¬3 ∣ p := fun hd => (show ¬3 ∣ p^k by omega) (dvd_pow hd (by
    have := Nat.odd_iff.mp ho; omega : k ≠ 0))
  have hsq : p^2 ≡ 1 [MOD 24] := by
    have htab : ∀ i : Fin 24, ¬2 ∣ i.val → ¬3 ∣ i.val → i.val^2%24=1 := by decide
    change p^2%24=1
    rw [Nat.pow_mod]
    exact htab ⟨p%24,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)
  refine ⟨p,k,hp,?_,ho,rfl⟩
  obtain ⟨l,rfl⟩ := ho
  have ht : p^(2*l+1) ≡ p [MOD 24] := by
    rw [pow_succ,pow_mul]
    simpa using (hsq.pow l).mul_right p
  exact (show p%24 = p^(2*l+1)%24 from ht.symm).trans hr

/-- The left twin primality excludes a second factor of five. -/
def H1 : Prop := ∀ e : ℕ, 13 ≤ e → e%12=1 →
    (3*2^(e-1)-1).Prime → (3*2^e-1).primeFactors.card = 2 →
    ∃ p k : ℕ, p.Prime ∧ p%24=19 ∧ Odd k ∧ 3*2^e-1=5*p^k

/-- The prime below the outer prime power lies in a thin progression. -/
def H2 : Prop := ∀ e : ℕ, 13 ≤ e → e.Prime → e%12=1 → IsPrimePow ((2^e+1)/3) →
    ∃ q l a : ℕ, q.Prime ∧ q=1+(24*a+18)*e ∧ Odd l ∧ 2^e+1=3*q^l

/-- Eliminate the linked powers whose weighted difference is four. -/
def H3 : Prop := ∀ e p q k l a : ℕ, 13 ≤ e → e.Prime → e%12=1 →
    (3*2^(e-1)-1).Prime → (3*2^(e-1)+1).Prime →
    p.Prime → p%24=19 → q.Prime → q=1+(24*a+18)*e → Odd k → Odd l →
    2^e+1=3*q^l → 5*p^k+4=9*q^l → (5*p^k+2).primeFactors.card ≠ 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a088983_R1_H1_R1_H1_R1.H1 := by
  intro left outer eliminate e hl he hr hminus hplus hpow
  by_cases h : (3*2^e-1).primeFactors.card=2
  · obtain ⟨p,k,hp,hpr,hk,hleft⟩ := left e hl hr hminus h
    obtain ⟨q,l,a,hq,hqr,ho,hout⟩ := outer e hl he hr hpow
    have hpos : 0 < (2:ℕ)^e := by positivity
    right
    rw [show 3*2^e+1 = 5*p^k+2 by omega]
    exact eliminate e p q k l a hl he hr hminus hplus hp hpr hq hqr hk ho hout (by omega)
  · exact Or.inl h

end OMA.R_oeis_a088983_R1_H1_R1_H1_R1_H1_R1
