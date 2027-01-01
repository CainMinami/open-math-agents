import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction

private lemma cycle {b m t : ℕ} (h : b^t ≡ 1 [MOD m]) (k : ℕ) :
    b^k ≡ b^(k%t) [MOD m] := by
  calc
    b^k = b^(k%t) * (b^t)^(k/t) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ b^(k%t) * 1^(k/t) [MOD m] := (h.pow _).mul_left _
    _ = _ := by simp

private lemma core (u : ℕ) (hu : 1 < u) 
    (s : ℕ) (he : s^5+1 = 2^u) : False := by
  have h2 : 2 ∣ 2^u := dvd_pow_self _ (by omega)
  rw [← he] at h2
  have hs : ¬ 2 ∣ s := by
    intro h
    have ht := show 2 ∣ s^5 from h.trans (dvd_pow_self _ (by decide))
    omega
  obtain ⟨v,hv⟩ : ∃ v, s = 2*v+1 := ⟨s/2,by omega⟩
  let Q := 16*v^4+24*v^3+16*v^2+4*v+1
  have hq : Q ∣ 2^u := by
    refine ⟨2*v+2,?_⟩
    rw [← he,hv]
    unfold Q
    ring
  have hc : Nat.Coprime 2 Q := Nat.prime_two.coprime_iff_not_dvd.mpr (by unfold Q; omega)
  have h1 := Nat.eq_one_of_dvd_coprimes (hc.pow_left u) hq (dvd_refl Q)
  have hz : v = 0 := by unfold Q at h1; omega
  rw [hz] at hv
  rw [hv] at he
  have h4 : 2^2 ≤ (2:ℕ)^u := Nat.pow_le_pow_right (by decide) hu
  omega

private lemma quotient (D k : ℕ) :
    ∃ C, (D+1)^k = D*C+1 ∧ C ≡ k [MOD D] := by
  induction k with
  | zero => exact ⟨0,by simp,Nat.ModEq.refl _⟩
  | succ k ih =>
    obtain ⟨C,he,hc⟩ := ih
    refine ⟨D*C+(C+1),by rw [pow_succ,he]; ring,?_⟩
    exact Nat.ModEq.modulus_mul_add.trans (hc.add_right 1)

private lemma no_core {u a b s : ℕ} (hu : 1 < u) (ho : ¬2 ∣ u) (hf : ¬5 ∣ u)
    (he : 31*s^5+1 = (2^u)^(2^a*5^b)) : False := by
  let D := 2^u-1
  have eD : 2^u = D+1 := by
    have : 0 < (2:ℕ)^u := by positivity
    unfold D
    omega
  have h2 : D.Coprime 2 := by
    have hd : 2 ∣ 2^u := dvd_pow_self _ (by omega)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ D)).symm
  have h5 : D.Coprime 5 := by
    refine ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have h := cycle (by decide : 2^4 ≡ 1 [MOD 5]) u
    unfold Nat.ModEq at h
    rcases (show u%4=1 ∨ u%4=3 by omega) with t|t <;> rw [t,eD] at h <;> norm_num at h <;> omega
  have h31 : D.Coprime 31 := by
    refine ((show Nat.Prime 31 by decide).coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have h := cycle (by decide : 2^5 ≡ 1 [MOD 31]) u
    unfold Nat.ModEq at h
    rcases (show u%5=1 ∨ u%5=2 ∨ u%5=3 ∨ u%5=4 by omega) with t|t|t|t <;>
      rw [t,eD] at h <;> norm_num at h <;> omega
  obtain ⟨C,hC,hm⟩ := quotient D (2^a*5^b)
  rw [eD,hC] at he
  have hprod : D*C = 31*s^5 := by omega
  have hc : D.Coprime C := by
    have hk := (h2.pow_right a).mul_right (h5.pow_right b)
    rw [Nat.Coprime,Nat.gcd_comm,hm.gcd_eq,Nat.gcd_comm]
    exact hk
  have hdiv : D ∣ s^5 := h31.dvd_of_dvd_mul_left ⟨C,hprod.symm⟩
  obtain ⟨w,hw⟩ := hdiv
  have hDp : 0 < D := by
    have : 2^2 ≤ (2:ℕ)^u := Nat.pow_le_pow_right (by decide) hu
    omega
  have hwc : C = 31*w := by
    apply Nat.eq_of_mul_eq_mul_left hDp
    rw [hprod,hw]
    ring
  have hdw : D.Coprime w := hc.of_dvd_right ⟨31,by rw [hwc,mul_comm]⟩
  obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd D w) from Nat.isUnit_iff.mpr hdw) hw.symm
  exact core u hu x (by omega)

private lemma smooth_case (h s a b : ℕ) (hh : 2 ≤ h) (hs : h = 2^a*5^b)
    (he : 31*s^5+1 = 32^h) : False := by
  by_cases ev : 2 ∣ h
  · have hn : ¬ 3 ∣ h := by
      rw [hs]
      intro hd
      rcases Nat.prime_three.dvd_mul.mp hd with ht | ht
      · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow ht)
      · exact (by decide : ¬ 3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow ht)
    have cert : ∀ i : Fin 6, ∀ j : Fin 9, (i.val=2 ∨ i.val=4) →
        (31*j.val^5+1)%9 ≠ 32^i.val%9 := by decide +kernel
    apply cert ⟨h%6,by omega⟩ ⟨s%9,by omega⟩ (by change h%6=2 ∨ h%6=4; omega)
    have hv := (((Nat.mod_modEq s 9).pow 5).mul_left 31).add_right 1
    rw [he] at hv
    exact hv.trans (cycle (by decide : 32^6 ≡ 1 [MOD 9]) h)
  have hd : 5 ∣ h := by
    have h0 : a = 0 := by
      by_contra ha
      exact ev (hs.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha) (5^b))
    rw [h0,pow_zero,one_mul] at hs
    have hb : b ≠ 0 := by intro h0'; rw [h0',pow_zero] at hs; omega
    rw [hs]
    exact dvd_pow_self _ hb
  have cert : ∀ i : Fin 20, ∀ j : Fin 101, (i.val=5 ∨ i.val=15) →
      (31*j.val^5+1)%101 ≠ 32^i.val%101 := by decide +kernel
  apply cert ⟨h%20,by omega⟩ ⟨s%101,by omega⟩ (by change h%20=5 ∨ h%20=15; omega)
  have hv := (((Nat.mod_modEq s 101).pow 5).mul_left 31).add_right 1
  rw [he] at hv
  exact hv.trans (cycle (by decide : 32^20 ≡ 1 [MOD 101]) h)

theorem OMA.solution : OMA.R_oeis_a297844_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro e s heq h
  have ht : 31*s^5+1 = 32^(e+1) := by
    have hs : (∑ i ∈ Finset.range (e+1), 32^i) = s^5 := by
      rw [← h, sigma_apply_prime_pow Nat.prime_two]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm i, pow_mul]
      rfl
    have hu := geom_sum_mul_of_one_le (by decide : 1 ≤ (32:ℕ)) (e+1)
    rw [hs] at hu
    norm_num at hu
    have hp : 0 < (32:ℕ)^(e+1) := by positivity
    omega
  obtain ⟨a,m,hm,ha⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : e+1 ≠ 0) 2 (by decide)
  have hmp : m ≠ 0 := by intro hz; rw [hz,mul_zero] at ha; omega
  obtain ⟨b,u,hf,hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hmp 5 (by decide)
  have ho : ¬ 2 ∣ u := fun h2 => hm (hb.symm ▸ dvd_mul_of_dvd_right h2 _)
  have hup : u ≠ 0 := by intro h0; rw [h0,mul_zero] at hb; omega
  by_cases h1 : u = 1
  · rw [h1,mul_one] at hb
    rw [hb] at ha
    exact smooth_case (e+1) s a b (by omega) ha ht
  apply no_core (a:=a) (b:=b+1) (s:=s) (by omega : 1 < u) ho hf
  rw [ht,show (32:ℕ) = 2^5 by decide,← pow_mul,← pow_mul]
  rw [ha,hb,pow_succ]
  congr 1
  ring
