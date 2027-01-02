import OMAReductions.R_oeis_a212490_R1_H2_R1
import Mathlib

open ArithmeticFunction

private lemma sigCoprime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p^a).Coprime (sigma 1 (p^a)) := by
  apply Nat.Coprime.pow_left
  rw [hp.coprime_iff_not_dvd,sigma_apply_prime_pow hp,Finset.sum_range_succ']
  simp only [mul_one,pow_succ',← Finset.mul_sum,pow_zero]
  intro hd
  have h := (Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr hd
  exact hp.not_dvd_one h

private lemma pairDivides {p : ℕ} (hp : p.Prime) (t : ℕ) :
    p+1 ∣ sigma 1 (p^(2*t+1)) := by
  rw [sigma_apply_prime_pow hp]
  simp only [mul_one]
  induction t with
  | zero => simp [Finset.sum_range_succ,add_comm]
  | succ t ih =>
    rw [show 2*(t+1)+1+1 = (2*t+1+1)+1+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ,add_assoc]
    apply dvd_add ih
    refine ⟨p^(2*t+1+1),?_⟩
    ring

private lemma systemOfPerfect (p k m : ℕ) (hp : p.Prime) (hr : p%4 = 1)
    (hc : p.Coprime m) (ho : Odd m) (h : Nat.Perfect (p^(4*k+1)*m^2)) :
    ∃ c : ℕ, Odd c ∧ c ∣ m^2 ∧ (p+1)*c ∣ 2*m^2 ∧
      sigma 1 (m^2) = p^(4*k+1)*c ∧
      (p^(4*k+2)-1)*c = 2*(p-1)*m^2 := by
  let e := 4*k+1
  have hp0 := hp.pos
  have hm0 : 0 < m := by have := Nat.odd_iff.mp ho; omega
  have hd : sigma 1 (p^e)*sigma 1 (m^2) = 2*(p^e*m^2) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left e).pow_right 2),
      sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul (by positivity)).mp h
  have hdvd : p^e ∣ sigma 1 (m^2) := by
    apply (sigCoprime hp e).dvd_of_dvd_mul_left
    rw [hd]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨c,hc'⟩ := hdvd
  have hmul : sigma 1 (p^e)*c = 2*m^2 := by
    apply mul_left_cancel₀ (show p^e ≠ 0 by positivity)
    rw [hc'] at hd
    linear_combination hd
  have hpair : p+1 ∣ sigma 1 (p^e) := by
    rw [show e = 2*(2*k)+1 by unfold e; omega]
    exact pairDivides hp _
  have ht : (p+1)*c ∣ 2*m^2 := by
    rw [← hmul]
    exact mul_dvd_mul hpair (dvd_refl c)
  have hp2 : 2 ∣ sigma 1 (p^e) := dvd_trans (by omega : 2 ∣ p+1) hpair
  obtain ⟨u,hu⟩ := hp2
  have huc : u*c = m^2 := by rw [hu] at hmul; nlinarith
  have hodd := (Nat.odd_mul.mp (show Odd (u*c) by rw [huc]; exact ho.pow)).2
  refine ⟨c,hodd,⟨u,by rw [mul_comm,huc]⟩,ht,hc',?_⟩
  have hs : (p-1)*sigma 1 (p^e) = p^(4*k+2)-1 := by
    rw [sigma_apply_prime_pow hp]
    simp only [mul_one]
    have aux (a : ℕ) : (p-1) * (∑ j ∈ Finset.range a, p^j) + 1 = p^a := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Finset.sum_range_succ,mul_add,pow_succ,Nat.sub_mul p 1 (p^a),one_mul]
        have hb := Nat.le_mul_of_pos_left (p^a) hp0
        rw [mul_comm p (p^a)]
        rw [mul_comm p (p^a)] at hb
        omega
    have hu := aux (e+1)
    change _ = p^(e+1)-1
    omega
  rw [← hs,mul_assoc,hmul]
  ring

theorem OMA.solution : OMA.R_oeis_a212490_R1_H2_R1.H2 := systemOfPerfect
