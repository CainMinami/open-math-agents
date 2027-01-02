import OMAReductions.R_mo_461219_R3_H3_R1
import Mathlib

/-!
# A prime companion rules out two factors and prime powers

Source: https://mathoverflow.net/questions/461219
Credit: @retiredrats

In the positive repunit branch let A=2cp-1, B=2p+b. Suppose b>=5 and
B is prime. We prove, already with the weaker condition
c(p-1) | sigma(A)(B+1), that A cannot be a prime power or a product of
two primes, including the repeated case. In particular the desired
primality in this branch could only hold vacuously.

Write g=gcd(c(p-1),B+1). The identity b^e B=A+2 gives g | b^2-9.
For A=qr with q<r the divisor sum forces b+2 <= q < 3g, and also
c <= (b-3)(q^2-1). For A=q^j the corresponding bounds are b+2 < q
and c <= (b-3)(q+1). Quantitative cutoffs contradict both possibilities.
The only finite checks are two elementary gcd tests, with b below 362
and 1000 respectively. Both use kernel reduction.

H1 is the exceptional base or composite companion. H2 asks for the
remaining impossibility with at least three factors and at least two
different primes. It contains no primality goal.
-/

namespace OMA.R_mo_461219_R3_H3_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ c p b e : ℕ, 0 < c → c < p → p.Prime → b.Prime → 3 ≤ b → 2 ≤ e →
    (e+1).Prime → p = ∑ i ∈ range (e+1), b^i → 2*c = 2*b^e+(b-1) →
    (b=3 ∨ ¬ (2*p+b).Prime) →
    c*Nat.totient (2*(c*p)) ∣
      (∑ d ∈ (2*(c*p)-1).divisors, d)*(∑ d ∈ (2*p+b).divisors, d) →
    (2*(c*p)-1).Prime

def H2 : Prop :=
  ∀ c p b e : ℕ, 0 < c → c < p → p.Prime → b.Prime → 5 ≤ b → 2 ≤ e →
    (e+1).Prime → p = ∑ i ∈ range (e+1), b^i → 2*c = 2*b^e+(b-1) →
    (2*p+b).Prime →
    (∀ q j : ℕ, q.Prime → q^j+1 ≠ 2*c*p) →
    (∀ q r : ℕ, q.Prime → r.Prime → q ≤ r → q*r+1 ≠ 2*c*p) →
    ¬ c*Nat.totient (2*c)*(p-1) ∣ (∑ d ∈ (2*(c*p)-1).divisors, d)*(2*p+b+1)

namespace Companion

private theorem resultant {b p c v : ℕ} (big : 5 ≤ b) (hp : 0 < p)
    (eq : v*(2*p+b)=2*c*p+1) (form : 2*c=2*v+(b-1)) :
    Nat.gcd (c*(p-1)) (2*p+b+1) ∣ b^2-9 := by
  have raw : (4*p+2)*c = 2*v*(2*p+b+1)+(b-3) := by
    nlinarith only [eq,form,show b-1=b-3+2 by omega]
  have aux : (b+3)*(b-3) = b^2-9 := by
    have : 9 ≤ b^2 := by nlinarith
    zify [show 3 ≤ b by omega,this]
    ring
  rw [← aux]
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
    (Nat.gcd_dvd_right (c*(p-1)) (2*p+b+1)) ((b+3)*(2*v)))).mpr
  have comb : (b+3)*(2*v)*(2*p+b+1)+(b+3)*(b-3) = (b+3)*((4*p+2)*c) := by
    rw [raw]
    ring
  rw [comb]
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
    (Nat.gcd_dvd_left (c*(p-1)) (2*p+b+1)) (2*(4*p+2)))).mpr
  rw [show (b+3)*((4*p+2)*c)+2*(4*p+2)*(c*(p-1)) = ((4*p+2)*c)*(2*p+b+1) by
    rw [show 2*p+b+1 = b+3+2*(p-1) by omega]; ring]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

private theorem large_cofactor {b p c v q r : ℕ} (big : 5 ≤ b)
    (eq : v*(2*p+b)=2*c*p+1) (form : 2*c=2*v+(b-1))
    (prodEq : q*r+1=2*c*p) (hq : 1 < q)
    (div : c*(p-1) ∣ (q+r+2*c*p)*(2*p+b+1)) :
    c ≤ (b-3)*(q^2-1) := by
  have raw : (4*p+2)*c = 2*v*(2*p+b+1)+(b-3) := by
    nlinarith only [eq,form,show b-1=b-3+2 by omega]
  have h : c ∣ (q+r+2*c*p)*(b-3) := by
    have dvd : c ∣ (q+r+2*c*p)*(2*p+b+1) := (dvd_mul_right c (p-1)).trans div
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right dvd (2*v))).mpr
    rw [show 2*v*((q+r+2*c*p)*(2*p+b+1))+(q+r+2*c*p)*(b-3) =
        ((q+r+2*c*p)*(4*p+2))*c by rw [mul_assoc _ (4*p+2) c,raw];ring]
    exact dvd_mul_left _ _
  have one : 1 ≤ q^2 := by nlinarith
  have key : q*(q+r+2*c*p) = q^2-1+2*p*(q+1)*c := by
    have undo : q^2-1+1=q^2 := by omega
    nlinarith only [prodEq,undo]
  have final : c ∣ (b-3)*(q^2-1) := by
    have qr := dvd_mul_of_dvd_right h q
    rw [← mul_assoc,key,add_mul,mul_comm (q^2-1)] at qr
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mpr qr
  exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by nlinarith)) final

private theorem obstruction {p c q r : ℕ} (z : ℕ) (hc : 0 < c) (pc : p ≤ 2*c)
    (le : q ≤ r) (prodEq : q*r+1=2*c*p)
    (div : c*(p-1) ∣ (q+r+2*c*p)*z) :
    let g := Nat.gcd (c*(p-1)) z
    12*g+3 < p → q < 3*g := by
  intro g high
  have h : c*(p-1) ∣ (q+r+2*c*p)*g := by
    dsimp only [g]
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) div
  have cut : c*(p-1) ∣ (q+r+2*c)*g := by
    rw [show (q+r+2*c*p)*g = (q+r+2*c)*g+2*g*(c*(p-1)) by
      zify [show 1 ≤ p by omega];ring] at h
    exact (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr h
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hc (by omega))
  have lo := Nat.le_of_dvd (by positivity) cut
  have qle : q < 2*c := by
    by_contra! bad
    nlinarith only [prodEq,Nat.mul_le_mul bad (le_trans bad le),Nat.mul_le_mul_left (2*c) pc]
  by_contra! large
  have less := Nat.mul_le_mul_right r large
  have cap := Nat.mul_lt_mul_of_pos_right qle gp
  have size := Nat.mul_lt_mul_of_pos_left high hc
  have step : c*(p-1)+c=c*p := by rw [← Nat.mul_succ,show (p-1).succ = p by omega]
  nlinarith only [less,cap,size,lo,step,prodEq]

end Companion

namespace Companion

private theorem lower_base {b p v q r : ℕ} (big : 5 ≤ b) (hb : b.Prime) (hq : q.Prime)
    (prodOdd : ¬ 2 ∣ q*r) (db : b ∣ v) (dp : b ∣ p-1)
    (hp : 0 < p) (prodEq : q*r+2 = v*(2*p+b))
    (div : b ∣ (q+1)*(r+1)*(2*p+b+1)) : b+2 ≤ q := by
  have noB : ¬ b ∣ 2*p+b+1 := by
    rw [show 2*p+b+1 = 2*(p-1)+b+3 by omega]
    intro dv
    have three := (Nat.dvd_add_iff_right (dvd_add (dvd_mul_of_dvd_right dp 2) (dvd_refl b))).mpr dv
    have := Nat.le_of_dvd (by decide) three
    omega
  have hne : q ≠ 2 := by rintro rfl; exact prodOdd (dvd_mul_right _ _)
  have oddq := hq.eq_two_or_odd.resolve_left hne
  have oddb := hb.eq_two_or_odd.resolve_left (by omega)
  have qbig := hq.two_le
  rcases hb.dvd_mul.mp ((hb.dvd_mul.mp div).resolve_right noB) with left|right
  · have low := Nat.le_of_dvd (by omega) left
    by_contra! small
    have eq : q+1 = b+1 ∨ q+1 = b+2 := by omega
    rcases eq with e|e
    · have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_iff_right (dvd_refl b)).mpr (e ▸ left) : b ∣ 1)
      omega
    · have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_iff_right (dvd_refl b)).mpr (e ▸ left) : b ∣ 2)
      omega
  · have qtwo : b ∣ q*r+2 := by rw [prodEq]; exact dvd_mul_of_dvd_left db _
    have cut := Nat.dvd_sub (dvd_mul_of_dvd_right right q) qtwo
    rw [show q*(r+1)-(q*r+2) = q-2 by rw [mul_add,mul_one];omega] at cut
    have := Nat.le_of_dvd (by omega) cut
    omega

private theorem bounds_from_geom {p b e c : ℕ} (big : 5 ≤ b) (he : 2 ≤ e)
    (rep : p = ∑ i ∈ range (e+1), b^i) (form : 2*c = 2*b^e+(b-1)) :
    p*(b-1)+1 = b*b^e ∧ b^e ≤ c ∧ p ≤ 2*c ∧ b ∣ p-1 ∧ b ∣ b^e ∧
    b^e*(2*p+b)=2*c*p+1 := by
  have geom := geom_sum_mul_add (b-1) (e+1)
  rw [Nat.sub_add_cancel (by omega),pow_succ,mul_comm (b^e) b,← rep] at geom
  have bp : b^e ≤ c := by omega
  have pc : p ≤ 2*c := by
    have zz := Nat.mul_le_mul_left b bp
    by_contra! large
    nlinarith [show b-1+1=b by omega, Nat.mul_lt_mul_of_pos_left large (by omega : 0 < b-1)]
  have mk : b ∣ p-1 := by
    have t : p+b*b^e = p*b+1 := by nlinarith [show b-1+1=b by omega]
    have u : p*b+1 - b*b^e = p := by omega
    have pos : 0 < p := by
      have : 1 ≤ b^e := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have := Nat.dvd_sub (dvd_mul_left b p) (dvd_mul_right b (b^e))
    rwa [show p*b-b*b^e=p-1 by omega] at this
  refine ⟨geom,bp,pc,mk,dvd_pow_self _ (by omega),?_⟩
  nlinarith [congrArg (fun a => a*p) form]
end Companion

namespace SmallParameters

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem finite_two : ∀ i : Fin 362, let b := i.val
    b < 5 ∨ b%2 = 0 ∨ b%3 = 0 ∨ b=13 ∨ b=23 ∨ (let v := (b^2); let c := v+(b-1)/2; let p := (b*v-1)/(b-1);
      let g := Nat.gcd (c*(p-1)) (2*p+b+1);
      12*g+3 < p ∧ (3*g ≤ b+2 ∨ (b-3)*(3*g)^2 < c)) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2800000 in
private theorem finite_four : ∀ i : Fin 1000, let b := i.val
    b < 5 ∨ b%2 = 0 ∨ b%3 = 0 ∨ b=7 ∨ (let v := (b^4); let c := v+(b-1)/2; let p := (b*v-1)/(b-1);
      let g := Nat.gcd (c*(p-1)) (2*p+b+1);
      12*g+3 < p ∧ (3*g ≤ b+2 ∨ (b-3)*(3*g)^2 < c)) := by decide


private theorem cutoffs {b p c v : ℕ} (hb : b.Prime) (big : 5 ≤ b) (hp : p.Prime)
    (hB : (2*p+b).Prime) (form : 2*c = 2*v+(b-1)) (geom : p*(b-1)+1=b*v)
    (rel : Nat.gcd (c*(p-1)) (2*p+b+1) ∣ b^2-9) (vpos : v ≤ c) (lt : c < p)
    (caseV : v=b^2 ∨ v=b^4 ∨ b^6 ≤ v) :
    let g := Nat.gcd (c*(p-1)) (2*p+b+1)
    12*g+3 < p ∧ (3*g ≤ b+2 ∨ (b-3)*(3*g)^2 < c) := by
  intro g
  have cval : v+(b-1)/2=c := by omega
  have pval : (b*v-1)/(b-1)=p := by
    rw [← geom,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
  have odd := hb.eq_two_or_odd.resolve_left (by omega)
  have no3 : b%3 ≠ 0 := by
    intro z
    rcases (Nat.dvd_prime hb).mp (Nat.dvd_of_mod_eq_zero z) with h|h <;> omega
  have fromTest : (let c := v+(b-1)/2; let p := (b*v-1)/(b-1);
      let g := Nat.gcd (c*(p-1)) (2*p+b+1);
      12*g+3 < p ∧ (3*g ≤ b+2 ∨ (b-3)*(3*g)^2 < c)) → 12*g+3 < p ∧ (3*g ≤ b+2 ∨ (b-3)*(3*g)^2 < c) := by
    dsimp only
    rw [cval,pval]
    exact fun h => h
  have gb : g ∣ 2*p+b+1 := Nat.gcd_dvd_right _ _
  have sq : 9 ≤ b^2 := by nlinarith
  have gl : g ≤ b^2-9 := Nat.le_of_dvd (Nat.sub_pos_of_lt (by nlinarith)) rel
  have cap : 12*g+3 < b^4 := by
    have : 25 ≤ b^2 := by nlinarith
    have little : g ≤ b^2 := by omega
    nlinarith only [little,this,Nat.mul_le_mul_right (b^2) this]
  rcases caseV with eq|eq|hi
  · by_cases bound : b < 362
    · have t := finite_two ⟨b,bound⟩
      change b < 5 ∨ b%2 = 0 ∨ b%3 = 0 ∨ b=13 ∨ b=23 ∨ (let v := (b^2); let c := v+(b-1)/2; let p := (b*v-1)/(b-1);
      let g := Nat.gcd (c*(p-1)) (2*p+b+1);
      12*g+3 < p ∧ (3*g ≤ b+2 ∨ (b-3)*(3*g)^2 < c)) at t
      rcases t with small|even|three|e|e|yes
      · omega
      · omega
      · omega
      · subst b
        rw [← pval,eq] at hp
        have three : 3 ∣ ((13*13^2-1)/(13-1)) := by decide
        rcases (Nat.dvd_prime hp).mp three with z|z <;> norm_num at z
      · subst b
        rw [← pval,eq] at hp
        have seven : 7 ∣ ((23*23^2-1)/(23-1)) := by decide
        rcases (Nat.dvd_prime hp).mp seven with z|z <;> norm_num at z
      · exact fromTest (eq.symm ▸ yes)
    have p2 : p=b^2+b+1 := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < b-1)
      rw [eq] at geom
      have id : (b^2+b+1)*(b-1)+1=b*b^2 := by zify [show 1 ≤ b by omega]; ring
      omega
    have aux : 2*p+b+1 = 2*(b^2-9)+3*(b+7) := by omega
    have al : g ∣ 3*(b+7) := by
      rw [aux] at gb
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right rel 2)).mpr gb
    have raw : 3*(b^2-9) = (b-7)*(3*(b+7))+120 := by
      zify [show 7 ≤ b by omega,sq]; ring
    have ag := dvd_mul_of_dvd_right rel 3
    rw [raw] at ag
    have g120 : g ∣ 120 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right al _)).mpr ag
    have gl' := Nat.le_of_dvd (by decide) g120
    have b2 : 362^2 ≤ b^2 := Nat.pow_le_pow_left (by omega) _
    omega
  · have cc : b^4 ≤ c := by omega
    by_cases bound : b < 1000
    · have t := finite_four ⟨b,bound⟩
      change b < 5 ∨ b%2 = 0 ∨ b%3 = 0 ∨ b=7 ∨ (let v := (b^4); let c := v+(b-1)/2; let p := (b*v-1)/(b-1);
      let g := Nat.gcd (c*(p-1)) (2*p+b+1);
      12*g+3 < p ∧ (3*g ≤ b+2 ∨ (b-3)*(3*g)^2 < c)) at t
      rcases t with small|even|three|e|yes
      · omega
      · omega
      · omega
      · subst b
        rw [← pval,eq] at hB
        have sev : 71 ∣ 2*((7*7^4-1)/(7-1))+7 := by decide
        rcases (Nat.dvd_prime hB).mp sev with z|z <;> norm_num at z
      · exact fromTest (eq.symm ▸ yes)
    have p4 : p=b^4+b^3+b^2+b+1 := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < b-1)
      rw [eq] at geom
      have id : (b^4+b^3+b^2+b+1)*(b-1)+1=b*b^4 := by zify [show 1 ≤ b by omega]; ring
      omega
    have aux : 2*p+b+1 = (2*b^2+2*b+20)*(b^2-9)+3*(7*b+61) := by
      rw [p4]; zify [sq]; ring
    have al : g ∣ 3*(7*b+61) := by
      rw [aux] at gb
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right rel _)).mpr gb
    have raw : 147*(b^2-9) = (7*b-61)*(3*(7*b+61))+9840 := by
      zify [show 61 ≤ 7*b by omega,sq]; ring
    have ag := dvd_mul_of_dvd_right rel 147
    rw [raw] at ag
    have g9840 : g ∣ 9840 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right al _)).mpr ag
    have gl' := Nat.le_of_dvd (by decide) g9840
    have g2 : (3*g)^2 < b^3 := lt_of_le_of_lt (Nat.pow_le_pow_left
        (by omega : 3*g ≤ 3*9840) 2)
      (lt_of_lt_of_le (by decide : (3*9840)^2 < (1000:ℕ)^3) (Nat.pow_le_pow_left (by omega) _))
    refine ⟨by omega,Or.inr ?_⟩
    calc
      _ ≤ b*(3*g)^2 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < b*b^3 := Nat.mul_lt_mul_of_pos_left g2 hb.pos
      _ = b^4 := by ring
      _ ≤ c := cc
  · have b4 := Nat.pow_le_pow_right hb.pos (by decide : 4 ≤ 6)
    refine ⟨by omega,Or.inr ?_⟩
    have nine : 9*(b-3)<b^2 := by
      nlinarith [show b-3+3=b by omega,sq_nonneg ((b : ℤ)-5)]
    have first := Nat.mul_le_mul_left (b-3) (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3
      (le_trans gl (Nat.sub_le _ _))) 2)
    have second := Nat.mul_lt_mul_of_pos_right nine (by positivity : 0 < b^4)
    nlinarith only [vpos,hi,first,second]
end SmallParameters

open ArithmeticFunction
open Companion

theorem excludes_two_primes :
    ∀ c p b e q r : ℕ, 0 < c → c < p → p.Prime → b.Prime → 5 ≤ b → 2 ≤ e →
    (e+1).Prime → p = ∑ i ∈ range (e+1), b^i → 2*c = 2*b^e+(b-1) →
    (2*p+b).Prime → q.Prime → r.Prime → q ≤ r → q*r+1 = 2*c*p →
    c*(p-1) ∣ (∑ d ∈ (q*r).divisors, d)*(2*p+b+1) → False := by
  intro c p b e q r hc cp hp hb big he he1 rep form hB hq hr le prodEq div
  obtain ⟨geom,bp,pc,dp,db,eq⟩ := bounds_from_geom big he rep form
  have bsmall := Nat.pow_le_pow_right hb.pos he
  have odd : ¬ 2 ∣ q*r := by
    have u : 2 ∣ 2*c*p := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    omega
  by_cases same : q=r
  · subst r
    have primeSq : (∑ d ∈ (q*q).divisors, d) = q+2*c*p := by
      rw [← sigma_one_apply,← pow_two,sigma_one_apply_prime_pow hq]
      simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add]
      nlinarith
    rw [primeSq] at div
    have u : c ∣ q*(2*p+b+1) := by
      have t := (dvd_mul_right c (p-1)).trans div
      rw [add_mul] at t
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left c 2) p) _)).mpr t
    have nq : ¬ q ∣ c := by
      intro qc
      have pr := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right qc 2) p
      rw [← prodEq] at pr
      exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_right q q)).mpr pr)
    have cc := (hq.coprime_iff_not_dvd.mpr nq).symm.dvd_of_dvd_mul_left u
    have raw : (4*p+2)*c = 2*b^e*(2*p+b+1)+(b-3) := by
      nlinarith only [eq,form,show b-1=b-3+2 by omega]
    have d := dvd_mul_left c (4*p+2)
    rw [raw] at d
    have small := Nat.le_of_dvd (by omega : 0 < b-3)
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right cc _)).mpr d)
    nlinarith [Nat.sub_le b 3]
  have fact : (∑ d ∈ (q*r).divisors, d) = (q+1)*(r+1) := by
    rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_primes hq hr).mpr same),sigma_one_apply,sigma_one_apply,
      hq.sum_divisors (f := fun x => x),hr.sum_divisors (f := fun x => x)]
  rw [fact] at div
  have low := lower_base big hb hq odd db dp hp.pos (show q*r+2 = b^e*(2*p+b) by omega)
    ((dvd_mul_of_dvd_right dp c).trans div)
  rw [show (q+1)*(r+1) = q+r+2*c*p by nlinarith] at div
  have rel := resultant big hp.pos eq form
  have cases : b^e = b^2 ∨ b^e = b^4 ∨ b^6 ≤ b^e := by
    have oddExp := he1.eq_two_or_odd.resolve_left (by omega)
    by_cases h : e=2
    · left; rw [h]
    by_cases j : e=4
    · right; left; rw [j]
    exact Or.inr (Or.inr (Nat.pow_le_pow_right hb.pos (by omega)))
  obtain ⟨hi,alt⟩ := SmallParameters.cutoffs hb big hp hB form geom rel bp cp cases
  have cap := obstruction _ hc pc le prodEq div hi
  rcases alt with a|a
  · omega
  have lower := large_cofactor big eq form prodEq hq.one_lt div
  have ch := Nat.mul_le_mul_left (b-3) (le_trans (Nat.sub_le (q^2) 1)
    (Nat.pow_le_pow_left cap.le 2))
  omega

set_option maxHeartbeats 600000 in
/-- Under the weaker divisor condition even a single prime power is impossible. -/
theorem excludes_power (c p b e q j : ℕ) (hc : 0 < c) (cp : c < p) (hp : p.Prime)
    (hb : b.Prime) (big : 5 ≤ b) (he : 2 ≤ e) (he1 : (e+1).Prime)
    (rep : p = ∑ i ∈ range (e+1), b^i) (form : 2*c = 2*b^e+(b-1))
    (hB : (2*p+b).Prime) (hq : q.Prime) (prodEq : q^j+1 = 2*c*p)
    (div : c*(p-1) ∣ (∑ d ∈ (q^j).divisors, d)*(2*p+b+1)) : False := by
  obtain ⟨geom,bp,_,_,_,eq⟩ := bounds_from_geom big he rep form
  have bl : b^2 ≤ c := le_trans (Nat.pow_le_pow_right hb.pos he) bp
  have rel := resultant big hp.pos eq form
  have cases : b^e = b^2 ∨ b^e = b^4 ∨ b^6 ≤ b^e := by
    have parity := he1.eq_two_or_odd.resolve_left (by omega)
    by_cases h : e=2
    · left; rw [h]
    by_cases j : e=4
    · right; left; rw [j]
    exact Or.inr (Or.inr (Nat.pow_le_pow_right hb.pos (by omega)))
  let g := Nat.gcd (c*(p-1)) (2*p+b+1)
  obtain ⟨high,alt⟩ := SmallParameters.cutoffs hb big hp hB form geom rel bp cp cases
  have hi : 12*g+3 < p := high
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hc (by omega))
  rw [← sigma_one_apply,sigma_one_apply_prime_pow hq] at div
  let s := ∑ i ∈ range (j+1), q^i
  change c*(p-1) ∣ s*(2*p+b+1) at div
  have hs : s*(q-1)+1 = q^j*q := by
    have key := geom_sum_mul_add (q-1) (j+1)
    rw [Nat.sub_add_cancel hq.one_lt.le,pow_succ] at key
    exact key
  have raw : (4*p+2)*c = 2*b^e*(2*p+b+1)+(b-3) := by
    nlinarith only [eq,form,show b-1=b-3+2 by omega]
  have dc : c ∣ s*(b-3) := by
    have u := (dvd_mul_right c (p-1)).trans div
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right u (2*b^e))).mpr
    rw [show 2*b^e*(s*(2*p+b+1))+s*(b-3) = (s*(4*p+2))*c by
      rw [mul_assoc _ (4*p+2) c,raw];ring]
    exact dvd_mul_left _ _
  have small : c ≤ (b-3)*(q+1) := by
    have right : (q-1)*(s*(b-3))+(b-3)*(q+1) = (2*p*q*(b-3))*c := by
      have u : s*(q-1)+1+q = 2*c*p*q := by nlinarith [congrArg (fun x => x*q) prodEq]
      rw [show (q-1)*(s*(b-3))+(b-3)*(q+1) = (b-3)*(s*(q-1)+1+q) by ring,u]; ring
    have t := dvd_mul_left c (2*p*q*(b-3))
    rw [← right] at t
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right dc _)).mpr t)
  have base : b+2 < q := by
    by_contra! bad
    have off : (b-3)*(b+3)+9=b^2 := by zify [show 3 ≤ b by omega];ring
    have mono := Nat.mul_le_mul_left (b-3) (by omega : q+1 ≤ b+3)
    omega
  have gl : 3*g < q := by
    by_contra! bad
    rcases alt with a|a
    · change 3*g ≤ b+2 at a
      omega
    change (b-3)*(3*g)^2 < c at a
    have est : q+1 ≤ (3*g)^2 := by nlinarith
    have more := Nat.mul_le_mul_left (b-3) est
    omega
  have hdiv : c*(p-1) ∣ s*g := by
    dsimp only [g]
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) div
  have mq : 0 < q-1 := by omega
  have prod : s*(q-1)+q+1 = 2*c*p*q := by
    nlinarith [congrArg (fun x => x*q) prodEq]
  have lower : 2*c*(p-1) < s := by
    by_contra! bad
    have test := Nat.mul_le_mul_right (q-1) bad
    have pos : q+1 < 2*c*q := by nlinarith
    have e1 : 2*c*(p-1)*(q-1)+2*c*q+2*c*(p-1) = 2*c*p*q := by
      zify [show 1 ≤ q by omega,show 1 ≤ p by omega];ring
    omega
  let d := s-2*c*(p-1)
  have dp : 0 < d := Nat.sub_pos_of_lt lower
  have ds : d+2*c*(p-1)=s := Nat.sub_add_cancel lower.le
  have dh : c*(p-1) ∣ d*g := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_refl (c*(p-1))) (2*g))).mpr
    rw [show d*g+2*g*(c*(p-1))=s*g by rw [← ds];ring]
    exact hdiv
  have ch := Nat.le_of_dvd (Nat.mul_pos dp gp) dh
  have smallProd : d*(q-1)+q+1=2*c*(p-1)+2*c*q := by
    have e1 : 2*c*(p-1)*(q-1)+2*c*q+2*c*(p-1) = 2*c*p*q := by
      zify [show 1 ≤ q by omega,show 1 ≤ p by omega];ring
    nlinarith only [prod,e1,congrArg (fun t => t*(q-1)) ds]
  have lead := Nat.mul_le_mul_right d (by omega : 3*g ≤ q-1)
  have long := Nat.mul_lt_mul_of_pos_left hi hc
  have move : c*(p-1)+c=c*p := by rw [← Nat.mul_succ,show (p-1).succ=p by omega]
  have large : 12*c < d := by
    by_contra! bad
    nlinarith only [ch,long,move,Nat.mul_le_mul_right g bad]
  have mid := Nat.mul_lt_mul_of_pos_right large mq
  have qm : q ≤ 2*(q-1) := by omega
  have cmp := Nat.mul_le_mul_left (6*c) qm
  nlinarith only [lead,mid,cmp,smallProd,ch]

theorem main : H1 → H2 → OMA.R_mo_461219_R3_H3_R1.H2 := by
  intro tail multi c p b e hc cp hp hb h3 he he1 rep form div
  by_cases h : b=3 ∨ ¬ (2*p+b).Prime
  · exact tail c p b e hc cp hp hb h3 he he1 rep form h div
  push Not at h
  have h5 : 5 ≤ b := by have := hb.eq_two_or_odd; omega
  have gt : 2 < p := by
    have := Nat.pow_le_pow_right hb.pos he
    nlinarith
  have hcop : p.Coprime (2*c) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    rcases hp.dvd_mul.mp d with two|other
    · exact (not_le_of_gt gt) (Nat.le_of_dvd (by decide) two)
    · exact (not_le_of_gt cp) (Nat.le_of_dvd hc other)
  rw [← mul_assoc 2 c p, Nat.totient_mul hcop.symm, Nat.totient_prime hp,
    ← mul_assoc c, h.2.sum_divisors (f := fun d => d)] at div
  have basic := (show c*(p-1) ∣ c*Nat.totient (2*c)*(p-1) by
    rw [mul_assoc];exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)).trans div
  rw [mul_assoc 2 c p] at div basic
  exfalso
  refine multi c p b e hc cp hp hb h5 he he1 rep form h.2 ?_ ?_ div
  · intro q j hq eq
    rw [show 2*(c*p)-1 = q^j by rw [← mul_assoc,← eq];omega] at basic
    exact excludes_power c p b e q j hc cp hp hb h5 he he1 rep form h.2 hq eq basic
  · intro q r hq hr le eq
    rw [show 2*(c*p)-1 = q*r by rw [← mul_assoc,← eq];omega] at basic
    exact excludes_two_primes c p b e q r hc cp hp hb h5 he he1 rep form h.2 hq hr le eq basic
end OMA.R_mo_461219_R3_H3_R1_H2_R1
