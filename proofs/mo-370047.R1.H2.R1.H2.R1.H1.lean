import OMAReductions.R_mo_370047_R1_H2_R1_H2_R1

-- Step mo-370047.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-370047.R1.H2.R1.H2.R1
-- Credit: @CainMinami
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/reductions/mo-370047.R1.H2.R2.lean#L522-L611 (via LTS Wiki)

section

open ArithmeticFunction Finset

private lemma pow_one_of_geom {p t q : ℕ} (h : q ∣ ∑ i ∈ range t, p ^ i) :
    (p : ZMod q) ^ t = 1 := by
  have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at h0
  apply sub_eq_zero.mp
  rw [← geom_sum_mul, h0, zero_mul]

private lemma odd_mod_gap {p r q : ℕ} (hp : Odd p) (hr : Odd r) (hq : Odd q)
    (hm : q ≡ r [MOD p]) (hlt : q < r) : q + 2 * p ≤ r := by
  have hd := (Nat.modEq_iff_dvd' hlt.le).mp hm
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra! hh
    interval_cases k
    · simp at hk; omega
    · rw [mul_one] at hk
      obtain ⟨a, ha⟩ := hr
      obtain ⟨b, hb⟩ := hq
      obtain ⟨c, hc⟩ := hp
      omega
  have := Nat.mul_le_mul_left p hk2
  omega

private lemma geometric_lt_twice {q : ℕ} (hq : 2 ≤ q) (e : ℕ) :
    ∑ i ∈ range (e + 1), q ^ i < 2 * q ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, pow_succ]
    have := Nat.mul_le_mul_left (q ^ e) hq
    omega

private lemma prime_impossible {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ¬ p ∣ sigma 1 (sigma 1 (p ^ 2)) := by
  intro hd
  let y := sigma 1 (p ^ 2)
  have hy : y = p ^ 2 + p + 1 := by
    dsimp only [y]
    rw [sigma_one_apply_prime_pow hp]
    norm_num [sum_range_succ]
    ring
  have hyo : Odd y := OMA.R_mo_370047_R1.sigma_sq_odd ho
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨z, hz⟩ := ho; omega
  change p ∣ sigma 1 y at hd
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hyo.pos.ne'] at hd
  simp only [mul_one] at hd
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqo : Odd q := hyo.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hq3 : 3 ≤ q := by have := hqp.two_le; obtain ⟨z, hz⟩ := hqo; omega
  let e := y.factorization q
  have he : 1 ≤ e :=
    Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hqp hyo.pos.ne'
      (Nat.dvd_of_mem_primeFactors hq))
  have hd' : q ^ e ∣ y := Nat.ordProj_dvd y q
  obtain ⟨r, hr⟩ := hd'
  have hr0 : 0 < r := by
    by_contra! h
    have := hyo.pos
    rw [hr, show r = 0 by omega, mul_zero] at this
    omega
  have hro : Odd r := hyo.of_dvd_nat (show r ∣ y from ⟨q ^ e, hr.trans (mul_comm _ _)⟩)
  have hmul : q ^ e * r = p ^ 2 + p + 1 := hr.symm.trans hy
  have hne : q ≠ r := by
    intro hh
    apply Nat.pow_succ_factorization_not_dvd hyo.pos.ne' hqp
    rw [pow_succ]
    exact dvd_of_eq (by change q ^ e * q = y; rw [hr, ← hh])
  let : Fact p.Prime := ⟨hp⟩
  have hm : q ≡ r [MOD p] := by
    have hqr : (q : ZMod p) ^ e * r = 1 := by
      have aux := congrArg (fun n : ℕ => (n : ZMod p)) hmul
      push_cast at aux
      simpa using aux
    have hqq : (q : ZMod p) ^ e * q = 1 := by
      rw [← pow_succ]
      exact pow_one_of_geom hdq
    apply (ZMod.natCast_eq_natCast_iff q r p).mp
    have hne0 : (q : ZMod p) ^ e ≠ 0 := by
      intro h
      rw [h, zero_mul] at hqq
      exact zero_ne_one hqq
    exact mul_left_cancel₀ hne0 (hqq.trans hqr.symm)
  have hg : 0 < ∑ i ∈ range (e + 1), q ^ i :=
    sum_pos (fun _ _ => Nat.pow_pos (by omega)) (nonempty_range_iff.mpr (by omega))
  have hlt := (Nat.le_of_dvd hg hdq).trans_lt (geometric_lt_twice (by omega : 2 ≤ q) e)
  rcases lt_or_gt_of_ne hne with hqr | hrq
  · have hgap := odd_mod_gap ho hro hqo hm hqr
    have h1 := Nat.mul_lt_mul_of_pos_right hlt hr0
    have h2 := Nat.mul_le_mul_left p hgap
    nlinarith
  · have hgap := odd_mod_gap ho hqo hro hm.symm hrq
    have he1 : e = 1 := by
      by_contra! hn
      have hsq := Nat.pow_le_pow_right (by omega : 0 < q) (show 2 ≤ e by omega)
      have hle := Nat.le_mul_of_pos_right (q ^ e) hr0
      nlinarith
    change p ∣ ∑ i ∈ range (e + 1), q ^ i at hdq
    rw [he1] at hdq hmul
    norm_num [sum_range_succ] at hdq
    have hdr : p ∣ r + 1 := ((hm.add_right 1).dvd_iff (dvd_refl p)).mp (by simpa [add_comm] using hdq)
    have hpr := Nat.le_of_dvd (by omega : 0 < r + 1) hdr
    rw [pow_one] at hmul
    nlinarith

end

theorem OMA.solution : OMA.R_mo_370047_R1_H2_R1_H2_R1.H1 := by
  intro x hx200 hxprime _ _ _ heq
  have hxo : Odd x := hxprime.odd_of_ne_two (by omega)
  apply prime_impossible hxprime hxo
  rw [heq]
  exact dvd_mul_of_dvd_left (dvd_mul_left x 2) _
