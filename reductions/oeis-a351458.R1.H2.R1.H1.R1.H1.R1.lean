import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1
import Mathlib

/-!
Separate the unique prime power which supplies a three. Its exponent
is 3j+2 with j positive. Divisor pairing rules out an inert base.
The first block of three powers forces the coprime cofactor to be
a multiple of (p^2+p+1)/3, which then cancels from the final test.
-/

namespace OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ h : ℕ, 0 < h → h%6 = 1 → (∀ p ∈ h.primeFactors, h.factorization p ≠ 2) →
    3 ∣ sigma 1 h → ¬ 9 ∣ sigma 1 h →
    ∃ p j u : ℕ, p.Prime ∧ p%3 = 1 ∧ 0 < j ∧ 0 < u ∧ p.Coprime u ∧
      h = p^(3*j+2)*u ∧ ¬ 3 ∣ sigma 1 u

def H2 : Prop :=
  ∀ p j : ℕ, p.Prime → p%3=1 →
    let L := (p^2+p+1)/3
    0 < L ∧ sigma 1 (p^(3*j+2)) = 3*L*(∑ i ∈ range (j+1), p^(3*i))

def H3 : Prop :=
  ∀ p t : ℕ, p.Prime → p%3=1 → 0 < t → (∀ q ∈ t.primeFactors, q%3=2) →
    ((p^2+p+1)/3).Coprime (2*p*t)

def H4 : Prop :=
  ∀ k p j w : ℕ, 2696 ≤ k → p.Prime → p%3=1 → 0 < j → 0 < w →
    let L := (p^2+p+1)/3
    let u := L*w
    let P := p^(3*j+2)
    let h := P*u
    let D := ∑ i ∈ range (j+1), p^(3*i)
    let C := L*D*sigma 1 u
    let t := Nat.sqrt (C / Nat.gcd C (2*h))
    p.Coprime u → ¬ 3 ∣ sigma 1 u → h%6=1 →
    h ≤ (6*k+1)^(2^(2*k)) → (∀ q ∈ h.primeFactors, h.factorization q ≠ 2) →
    Squarefree t → h.Coprime t → (∀ q ∈ t.primeFactors, q%3=2) →
    (h*t^2).primeFactors.card = k → D*sigma 1 u*sigma 1 (t^2) ≠ 2*P*w*t^2

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a351458_R1_H2_R1_H1_R1.H1 := by
  intro pick block cop test k hk h hh hr size core hd C t ht hc inert rank eq
  have nt : ¬ 3 ∣ t := by
    intro bad
    have m := inert 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,bad,ht.ne_zero⟩)
    norm_num at m
  have nC : ¬ 3 ∣ C := by
    intro bad
    have dx := dvd_mul_of_dvd_left bad (sigma 1 (t^2))
    rw [eq] at dx
    rcases Nat.prime_three.dvd_mul.mp dx with d | d
    · omega
    · exact nt (Nat.prime_three.dvd_of_dvd_pow d)
  have ce : 3*C = sigma 1 h := Nat.mul_div_cancel' hd
  have no : ¬ 9 ∣ sigma 1 h := by omega
  obtain ⟨p,j,u,pr,r,hj,hu,cp,id,good⟩ := pick h hh hr core hd no
  let L := (p^2+p+1)/3
  let D := ∑ i ∈ range (j+1), p^(3*i)
  obtain ⟨lp,prod⟩ := block p j pr r
  have cval : C = L*D*sigma 1 u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [ce,id,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left _),prod]
    unfold D L
    ring
  have dl : L ∣ 2*h*t^2 := by
    rw [← eq,cval,mul_assoc L,mul_assoc L]
    exact dvd_mul_right _ _
  have rel : L ∣ u := by
    have c := cop p t pr r (Nat.pos_of_ne_zero ht.ne_zero) inert
    have c2 := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp c).1)
    have ct := (Nat.coprime_mul_iff_right.mp c).2
    rw [id] at dl
    exact (c2.2.pow_right (3*j+2)).dvd_of_dvd_mul_left
      (c2.1.dvd_of_dvd_mul_left ((ct.pow_right 2).dvd_of_dvd_mul_right dl))
  obtain ⟨w,hw⟩ := rel
  have wp : 0 < w := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq L hw.symm) hu
  have goal := test k p j w hk pr r hj wp
  dsimp only at goal
  change u = (p^2+p+1)/3*w at hw
  rw [← hw,← id,← cval] at goal
  apply goal cp good hr size core ht hc inert rank
  apply Nat.eq_of_mul_eq_mul_left lp
  change L*(D*sigma 1 u*sigma 1 (t^2)) = L*(2*p^(3*j+2)*w*t^2)
  calc
    _ = C*sigma 1 (t^2) := by rw [cval]; ring
    _ = 2*h*t^2 := eq
    _ = _ := by rw [id,hw]; unfold L; ring

end OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1
