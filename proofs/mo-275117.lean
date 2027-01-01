import OMAStatements.S_mo_275117

namespace OMA.S_mo_275117_Proof

-- Credit: @chocomoonc (#324722) for the totient classification and reciprocity argument.
-- Joint residue obstruction modulo 2520 by @sashaMSU.
private lemma totient_ne_68 (m : ℕ) : m.totient ≠ 68 := by
  intro hm
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h17 : 17 ∣ m.totient := ⟨4, hm⟩
  rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod,
    (by decide : Nat.Prime 17).prime.dvd_finsetProd_iff] at h17
  obtain ⟨p, hpS, h17p⟩ := h17
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hpS)
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors (Nat.support_factorization m ▸ hpS)
  rcases (by decide : Nat.Prime 17).dvd_mul.mp h17p with hpow | hsub
  · have hp17 : p = 17 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
      ((by decide : Nat.Prime 17).dvd_of_dvd_pow hpow)).symm
    subst hp17
    have hk2 : 2 ≤ m.factorization 17 := by
      by_contra h
      have h0 : m.factorization 17 - 1 = 0 := by omega
      rw [h0, pow_zero] at hpow; omega
    have hsq : (17 ^ 2).totient ∣ m.totient :=
      Nat.totient_dvd_of_dvd ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hm0).mpr hk2)
    rw [Nat.totient_prime_pow (by decide) (by decide : 0 < 2), hm] at hsq
    norm_num at hsq
  · have hdvd : p - 1 ∣ 68 := by
      rw [← hm, ← Nat.totient_prime hp]; exact Nat.totient_dvd_of_dvd hpm
    obtain ⟨t, ht⟩ := hsub
    have ht4 : t ∣ 4 := (mul_dvd_mul_iff_left (by decide : 17 ≠ 0)).mp (by simpa [ht] using hdvd)
    have htle : t ≤ 4 := Nat.le_of_dvd (by decide) ht4
    have hp2 : 2 ≤ p := hp.two_le
    have hpc : p = 18 ∨ p = 35 ∨ p = 52 ∨ p = 69 := by omega
    rcases hpc with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)

private lemma totient_mod4_eq_two {m : ℕ} (hmod : m.totient % 4 = 2) (hgt : 2 < m.totient) :
    ∃ p e : ℕ, p.Prime ∧ p ≠ 2 ∧ m.totient = p ^ e * (p - 1) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmod
  set S := m.primeFactors.erase 2
  have h2S : 2 ^ S.card ∣ ∏ p ∈ S, p ^ (m.factorization p - 1) * (p - 1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpm : p ∈ m.primeFactors := Finset.mem_of_mem_erase hp
    have hodd : p % 2 = 1 := (Nat.prime_of_mem_primeFactors hpm).eq_two_or_odd.resolve_left
      (Finset.ne_of_mem_erase hp)
    exact dvd_mul_of_dvd_right (by omega : 2 ∣ p - 1) _
  have hfac : m.totient = (if 2 ∈ m.primeFactors then 2 ^ (m.factorization 2 - 1) else 1) *
      ∏ p ∈ S, p ^ (m.factorization p - 1) * (p - 1) := by
    rw [Nat.totient_eq_prod_factorization hm0, Finsupp.prod, Nat.support_factorization]
    by_cases h2 : 2 ∈ m.primeFactors
    · rw [if_pos h2, ← Finset.mul_prod_erase _ _ h2]; simp [S]
    · rw [if_neg h2, one_mul, show S = m.primeFactors from Finset.erase_eq_of_notMem h2]
  have hcard : S.card = 1 := by
    have hle : S.card ≤ 1 := by
      by_contra h
      have h4 : 4 ∣ m.totient := by
        rw [hfac]
        exact dvd_mul_of_dvd_right (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ S.card)) h2S) _
      omega
    have hne : S.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero.mp h0, Finset.prod_empty, mul_one] at hfac
      split_ifs at hfac with h2
      · have : m.factorization 2 - 1 < 2 := by
          by_contra hg
          have : 4 ∣ m.totient := hfac ▸ Nat.pow_dvd_pow 2 (by omega : 2 ≤ m.factorization 2 - 1)
          omega
        interval_cases (m.factorization 2 - 1) <;> simp_all
      · omega
    omega
  obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp hcard
  have hp_mem : p ∈ S := hpS ▸ Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem)
  have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp_mem
  have h2fac : (if 2 ∈ m.primeFactors then 2 ^ (m.factorization 2 - 1) else 1) = 1 := by
    split_ifs with h2
    · have : m.factorization 2 - 1 = 0 := by
        by_contra hne
        have h4 : 4 ∣ m.totient := by
          rw [hfac, if_pos h2]
          exact Nat.mul_dvd_mul (dvd_pow_self 2 hne) (by simpa [hcard] using h2S)
        omega
      simp [this]
    · rfl
  refine ⟨p, m.factorization p - 1, hp, hp2, ?_⟩
  rw [hfac, h2fac, one_mul, hpS, Finset.prod_singleton]


-- The period holds also at nonunits, after the first three powers.
private lemma reduceExp (x : ZMod 2520) (e : ℕ) (h : e ≠ 0) :
    ∃ r : Fin 14, x^e = x^(r.val+1) := by
  have cycle : ∀ y : ZMod 2520, y^15 = y^3 := by decide +kernel
  induction e with
  | zero => exact (h rfl).elim
  | succ e ih =>
    by_cases hz : e = 0
    · exact ⟨0,by simp [hz]⟩
    obtain ⟨r, hr⟩ := ih hz
    rw [pow_succ,hr,← pow_succ]
    by_cases hb : r.val+1 < 14
    · exact ⟨⟨_,hb⟩,rfl⟩
    · rw [show r.val+1+1 = 15 by omega]
      exact ⟨2,cycle x⟩

private lemma residues : ∀ (x : ZMod 2520) (r : Fin 14), x.val % 2 = 1 →
    let t := x^(r.val+1)*(x-1)+2
    (t = 700 → 26 < x.val) ∧ (t = 1960 → x.val = 1067 ∨ x.val = 1307) := by
  decide +kernel

private lemma five : ∀ a : ZMod 5, a * a ≠ 2 := by decide
private lemma seven : ∀ a : ZMod 7, (3 : ZMod 7) ≠ a*a ∧ (5 : ZMod 7) ≠ a*a := by decide

set_option maxHeartbeats 800000 in
lemma main_proof : ∀ l m : ℕ, Nat.totient m ≠ 7 * 10 ^ (l + 1) - 2 := by
  intro l m hm
  rcases l with _ | l
  · exact totient_ne_68 m (by simpa using hm)
  have hm0 : m.totient = 7 * 10 ^ (l + 2) - 2 := by simpa [Nat.add_assoc] using hm
  have h10 : 100 ≤ 10 ^ (l + 2) := le_trans (by norm_num : 100 ≤ 10 ^ 2)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm' : m.totient + 2 = 7 * 10 ^ (l + 2) := by omega
  obtain ⟨k4, hk4⟩ : 4 ∣ 7 * 10 ^ (l + 2) := dvd_mul_of_dvd_right
    (dvd_trans (by decide : 4 ∣ 10 ^ 2) (Nat.pow_dvd_pow 10 (by omega))) 7
  obtain ⟨p, e, hp, hp2, hpe⟩ := totient_mod4_eq_two (m := m) (by omega) (by omega)
  have heq : p ^ e * (p - 1) + 2 = 7 * 10 ^ (l + 2) := hpe ▸ hm'
  have hcast (M : ℕ) : (p : ZMod M) ^ e * ((p : ZMod M) - 1) + 2 = 7 * (10 : ZMod M) ^ (l + 2) := by
    simpa [Nat.cast_sub hp.one_le] using congrArg (Nat.cast (R := ZMod M)) heq
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have he : e ≠ 0 := by
    intro h
    rw [h,pow_zero,one_mul] at heq
    have d : 3 ∣ p := by
      have hh := hcast 3
      rw [h,pow_zero,one_mul,show (10 : ZMod 3) = 1 by decide,one_pow,mul_one] at hh
      rw [← ZMod.natCast_eq_zero_iff]
      calc
        (p : ZMod 3) = 7 - 1 := by linear_combination hh
        _ = 0 := by decide
    have := (hp.eq_one_or_self_of_dvd 3 d).resolve_left (by decide)
    omega
  obtain ⟨r, hr⟩ := reduceExp p e he
  have hc := hcast 2520
  rw [hr] at hc
  have ht := residues p r (by simp [ZMod.val_natCast]; omega)
  rcases l with _|l
  · have hsmall := ht.1 (hc.trans (by decide))
    rw [ZMod.val_natCast] at hsmall
    have hle : p ≤ p^e := (pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos (by omega))
    have hu := Nat.mul_le_mul_right (p-1) hle
    have hm : p * (p-1) ≤ 698 := by norm_num at heq; omega
    have hp27 : 27 ≤ p := by omega
    have := Nat.mul_le_mul hp27 (show 26 ≤ p-1 by omega)
    omega
  have periodic (j : ℕ) : 7 * (10 : ZMod 2520)^(j+1+2) = 1960 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ,← mul_assoc,ih]
      decide
  have hd := ht.2 (hc.trans (periodic l))
  rw [ZMod.val_natCast] at hd
  have hp4 : p % 4 = 3 := by omega
  have hp8 : p % 8 = 3 := by omega
  have hp5m : p % 5 = 2 := by omega
  have hp7 : p % 7 = 3 ∨ p % 7 = 5 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hleg2 : legendreSym p 2 = -1 := by
    rw [legendreSym.eq_neg_one_iff p]; norm_cast; rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have hleg5 : legendreSym p 5 = -1 := by
    change legendreSym p (5 : ℕ) = -1
    rw [legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2,
      legendreSym.mod 5 (p : ℤ), show (p : ℤ) % (5 : ℕ) = 2 by exact_mod_cast hp5m,
      legendreSym.eq_neg_one_iff 5]
    rintro ⟨y, hy⟩; exact five y hy.symm
  have hleg7p : legendreSym 7 p = 1 := by
    have hcp : ((7 * (10 : ℤ) ^ (l + 3) : ℤ) : ZMod p) = ((2 : ℤ) : ZMod p) := by
      have := hcast p
      rw [CharP.cast_eq_zero (ZMod p) p, zero_pow (by omega), zero_mul, zero_add] at this
      push_cast; exact this.symm
    have hleg_eq : legendreSym p (7 * (10 : ℤ) ^ (l + 3)) = legendreSym p 2 := by
      simp only [legendreSym, hcp]
    have hleg10 : legendreSym p (10 : ℤ) = 1 := by
      rw [show (10 : ℤ) = 2 * 5 by norm_num, legendreSym.mul, hleg2, hleg5]; norm_num
    have hleg7 : legendreSym p 7 = -1 := by
      rw [legendreSym.mul, show legendreSym p ((10 : ℤ) ^ (l + 3)) = (legendreSym p 10) ^ (l + 3)
        from map_pow (legendreSym.hom p) 10 (l + 3), hleg10, one_pow, mul_one, hleg2] at hleg_eq
      exact hleg_eq
    rw [legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 7) hp4 (by decide)]
    change -legendreSym p 7 = 1; rw [hleg7]; norm_num
  have hp7_ne : (p : ZMod 7) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; omega
  obtain ⟨y,hy⟩ : IsSquare (p : ZMod 7) := by
    have := (legendreSym.eq_one_iff 7 (by exact_mod_cast hp7_ne : ((p : ℤ) : ZMod 7) ≠ 0)).mp hleg7p
    exact_mod_cast this
  rw [← ZMod.natCast_mod p 7] at hy
  rcases hp7 with h | h <;> rw [h] at hy
  · exact (seven y).1 hy
  · exact (seven y).2 hy

end OMA.S_mo_275117_Proof

theorem OMA.solution : type_of% @OMA.S_mo_275117.main :=
  OMA.S_mo_275117_Proof.main_proof

