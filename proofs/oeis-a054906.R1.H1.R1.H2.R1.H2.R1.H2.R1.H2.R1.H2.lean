import OMAReductions.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- The multiple bound and least-factor setup are adapted from
A054906.R2 by @rongou. -/
private theorem totient_multiple_le (d m : ℕ) : (m * d).totient ≤ m * d.totient := by
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    rw [mul_assoc, mul_assoc]
    by_cases h : p ∣ a * d
    · rw [Nat.totient_mul_of_prime_of_dvd hp h]
      exact Nat.mul_le_mul_left _ ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

theorem OMA.solution : OMA.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro y hlarge hcomp
  have hy : 1 < y := by omega
  let p := y.minFac
  let b := y / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 := hp.two_le
  have hpy : p < y := (Nat.not_prime_iff_minFac_lt hy).mp hcomp
  have hd : p ∣ y := Nat.minFac_dvd y
  have hform : p * b = y := Nat.mul_div_cancel' hd
  have hb2 : 1 < b := by
    by_contra! hh
    interval_cases b <;> simp_all
    omega
  have hbdiv : b ∣ y := hform ▸ dvd_mul_left _ _
  have hbp : p ≤ b := Nat.minFac_le_of_dvd hb2 hbdiv
  have ht := totient_multiple_le p b
  rw [Nat.mul_comm b p, hform, Nat.totient_prime hp] at ht
  have hp' : p - 1 + 1 = p := by omega
  have hpb : b * (p - 1) + b = y := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, hp', Nat.mul_comm b p, hform]
  have hb : b ≤ y - y.totient := by omega
  dsimp only
  refine ⟨?_,fun _ => ?_,?_⟩
  · intro he
    have hp' : p = 2 := (Nat.minFac_eq_two_iff y).mpr he.two_dvd
    rw [hp'] at hform
    omega
  · calc
      y = p*b := hform.symm
      _ ≤ b*b := Nat.mul_le_mul_right _ hbp
      _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_left hb _
  intro hns
  by_cases h : p ∣ b
  · obtain ⟨c,hc⟩ := h
    have hc1 : 1 < c := by
      rcases le_or_gt c 1 with h₁|h₁
      · interval_cases c
        · simp at hc
          omega
        · exact False.elim (hns ⟨p,by rw [← hform,hc,mul_one]⟩)
      exact h₁
    have hd' : c ∣ y := dvd_trans (show c ∣ b from ⟨p,by rw [hc,mul_comm]⟩) hbdiv
    have hpc : p ≤ c := Nat.minFac_le_of_dvd hc1 hd'
    have hc4 : 4 ≤ c := by
      by_contra! hh
      have hb9 : b ≤ 3*3 := hc.le.trans (Nat.mul_le_mul (by omega) (by omega))
      have hy27 := hform.ge.trans (Nat.mul_le_mul (by omega : p ≤ 3) hb9)
      omega
    have h4 : 4*p ≤ b := by rw [hc,mul_comm 4]; exact Nat.mul_le_mul_left _ hc4
    calc
      4*y = 4*p*b := by rw [mul_assoc,hform]
      _ ≤ b*b := Nat.mul_le_mul_right _ h4
      _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_left (by omega) _
  · have hphi : y.totient = (p-1)*b.totient := by
      rw [← hform,Nat.totient_mul_of_prime_of_not_dvd hp h]
    have htb := Nat.totient_lt b hb2
    have hmul := Nat.mul_le_mul_left (p-1) (show b.totient+1 ≤ b from htb)
    rw [Nat.mul_add,Nat.mul_one,← hphi, mul_comm (p-1) b] at hmul
    have hsum : p+b ≤ y-y.totient+1 := by omega
    apply le_trans _ (Nat.pow_le_pow_left hsum 2)
    zify at hform ⊢
    nlinarith only [hform,sq_nonneg ((p:ℤ)-b)]
