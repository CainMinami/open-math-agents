import OMAReductions.R_oeis_a099118_R2

/-!
# A restriction on Pell sequences for common indices with a cofactor

The critical powers are at least squares. The squarefree part d of the
product of the two neighbors gives a Pell equation in which the second
coordinate is divisible by twice the product of the two primes.
It remains to exclude terms in the fundamental Pell sequence that
pass both the smoothness test and the two oriented divisibility tests.
-/
namespace OMA.R_oeis_a099118_R2_H2_R1

def H1 : Prop := ∀ p t : ℕ, p.Prime → 0 < t →
  ((p*t-1).factorial.factorization p + 1) = (t-1).factorial.factorization p + t

def H2 : Prop := ∀ n p q : ℕ, 0 < n → p.Prime → q.Prime → p ≠ q →
  p^2 ∣ n → q^2 ∣ n+1 →
  ∃ d y : ℕ, 1 < d ∧ Squarefree d ∧ 0 < y ∧ p*q ∣ y ∧
    d*y^2 = n*(n+1) ∧ (2*n+1)^2 = 1 + d*(2*y)^2

def H3 : Prop := ∀ p q h d : ℕ, p.Prime → q.Prime → p ≠ q → 2 ≤ h →
  1 < d → Squarefree d → ∀ a : Pell.Solution₁ (d:ℤ), Pell.IsFundamental a →
  ∀ i : ℕ, 0 < i →
    let x := (a^i).x.toNat
    let y := (a^i).y.toNat
    2*(p*q) ∣ y → d*y^2 ∣ 4*(p*q*h).factorial →
    2*p^((q*h-1).factorial.factorization p + q*h) ∣ x-1 →
    ¬ 2*q^((p*h-1).factorial.factorization q + p*h) ∣ x+1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a099118_R2.H2 := by
  intro h₁ h₂ h₃ n m p q h hn hp hq hne hh hm _ hd hP hQ
  subst m
  have hph : 2 ≤ p*h := by nlinarith [hp.two_le]
  have hqh : 2 ≤ q*h := by nlinarith [hq.two_le]
  rw [mul_assoc p q h,h₁ p (q*h) hp (by omega)] at hP
  rw [mul_comm p q,mul_assoc q p h,h₁ q (p*h) hq (by omega)] at hQ
  have hp2 : p^2 ∣ n := dvd_trans (pow_dvd_pow _ (by omega)) hP
  have hq2 : q^2 ∣ n+1 := dvd_trans (pow_dvd_pow _ (by omega)) hQ
  obtain ⟨d,y,hd1,hf,hy,hdiv,he,hs⟩ := h₂ n p q hn hp hq hne hp2 hq2
  have hde : (0:ℤ) < d := by omega
  have pell : (↑(2*n+1) : ℤ)^2 - (d:ℤ)*(↑(2*y) : ℤ)^2 = 1 := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast hs
  have hns : ¬ IsSquare (d:ℤ) :=
    (Pell.exists_iff_not_isSquare hde).mp ⟨_,_,pell,by omega⟩
  obtain ⟨a,ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hde hns
  let b := Pell.Solution₁.mk _ _ pell
  obtain ⟨i,hi⟩ := ha.eq_pow_of_nonneg (a := b)
    (by change (0:ℤ) < ↑(2*n+1); omega) (by change (0:ℤ) ≤ ↑(2*y); omega)
  have hi0 : 0 < i := by
    by_contra! h
    rw [show i=0 by omega,pow_zero] at hi
    have ht := congrArg Pell.Solution₁.y hi
    change (↑(2*y) : ℤ) = 0 at ht
    omega
  have hc := h₃ p q h d hp hq hne hh hd1 hf a ha i hi0
  rw [← hi] at hc
  change 2*(p*q) ∣ 2*y → d*(2*y)^2 ∣ 4*(p*q*h).factorial →
    2*p^((q*h-1).factorial.factorization p + q*h) ∣ 2*n+1-1 →
    ¬ 2*q^((p*h-1).factorial.factorization q + p*h) ∣ 2*n+1+1 at hc
  rw [Nat.add_sub_cancel,show 2*n+1+1=2*(n+1) by ring] at hc
  apply hc (Nat.mul_dvd_mul_left _ hdiv) _ (Nat.mul_dvd_mul_left _ hP) (Nat.mul_dvd_mul_left _ hQ)
  rw [show d*(2*y)^2 = 4*(d*y^2) by ring,he]
  exact Nat.mul_dvd_mul_left _ hd

end OMA.R_oeis_a099118_R2_H2_R1
