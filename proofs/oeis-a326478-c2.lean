import OMAStatements.S_oeis_a326478_c2

namespace OMA.P_oeis_a326478_c2

open OMA.S_oeis_a326478_c2 PowerSeries

/-! ### Part 1: `Rat.den` integrality and `vonStaudt_clausen` corollaries -/

private lemma rat_den_dvd_of_eq_div (q : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (h : q = (a : ℚ) / (b : ℚ)) : q.den ∣ b := by
  have h1 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := q.num_div_den.trans h
    field_simp [hd, hb'] at hq
    rw [mul_comm (a : ℚ)]; exact hq
  have h2 : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h1
  have hdvd : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    have hci : IsCoprime (q.den : ℤ) (q.num.natAbs : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr q.reduced.symm
    rcases Int.natAbs_eq q.num with ha | ha
    · rw [ha]; exact hci
    · rw [ha]; exact hci.neg_right
  have hb_int : (q.den : ℤ) ∣ (b : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
  exact_mod_cast hb_int

private lemma dvd_rat_den_of_eq_div_coprime (q : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (h : q = (a : ℚ) / (b : ℚ)) (hcop : Nat.Coprime a.natAbs b) : b ∣ q.den := by
  have h1 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := q.num_div_den.trans h
    field_simp [hd, hb'] at hq
    rw [mul_comm (a : ℚ)]; exact hq
  have h2 : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h1
  have hdvd : (b : ℤ) ∣ a * (q.den : ℤ) := ⟨q.num, by linarith⟩
  have hcop' : IsCoprime (b : ℤ) a := by
    have hci : IsCoprime (b : ℤ) (a.natAbs : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    rcases Int.natAbs_eq a with ha | ha
    · rw [ha]; exact hci
    · rw [ha]; exact hci.neg_right
  have hd_int : (b : ℤ) ∣ (q.den : ℤ) := hcop'.dvd_of_dvd_mul_left hdvd
  exact_mod_cast hd_int

private lemma rat_mul_nat_den_eq_iff (n : ℕ) (_hn : 0 < n) (q : ℚ) :
    ((n : ℚ) * q).den = q.den ↔ Nat.Coprime n q.den := by
  constructor
  · intro heq
    by_contra hnc
    rcases Nat.Prime.not_coprime_iff_dvd.mp hnc with ⟨p, hp, hpn, hpd⟩
    rcases hpn with ⟨m, hm⟩
    rcases hpd with ⟨d, hd⟩
    have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd; exact q.den_nz hd
    have hmul : (n : ℚ) * q = ((m : ℤ) * q.num : ℤ) / (d : ℚ) := by
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
      conv_lhs => rw [← q.num_div_den, hm, hd]
      push_cast; field_simp [hp', hd']
    have hdvd : ((n : ℚ) * q).den ∣ d := rat_den_dvd_of_eq_div _ _ d hdpos hmul
    have hle : ((n : ℚ) * q).den ≤ d := Nat.le_of_dvd hdpos hdvd
    have hlt : d < q.den := by rw [hd]; nlinarith [hp.two_le]
    omega
  · intro hcop
    have hmul : (n : ℚ) * q = ((n : ℤ) * q.num : ℤ) / (q.den : ℚ) := by
      conv_lhs => rw [← q.num_div_den]
      push_cast; ring
    have h1 : ((n : ℚ) * q).den ∣ q.den := rat_den_dvd_of_eq_div _ _ q.den q.pos hmul
    have hcop2 : Nat.Coprime ((n : ℤ) * q.num).natAbs q.den := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hcop.mul_left q.reduced
    have h2 : q.den ∣ ((n : ℚ) * q).den := dvd_rat_den_of_eq_div_coprime _ _ q.den q.pos hmul hcop2
    exact Nat.dvd_antisymm h1 h2

private lemma rat_den_add_not_dvd {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x + y).den := by
  intro h
  have hd : (x + y).den ∣ x.den * y.den := Rat.add_den_dvd x y
  rcases hp.dvd_mul.mp (dvd_trans h hd) with h1 | h2
  · exact hx h1
  · exact hy h2

private lemma rat_den_sub_not_dvd {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x - y).den := by
  rw [sub_eq_add_neg]
  refine rat_den_add_not_dvd hp hx ?_
  simpa [Rat.neg_den] using hy

private lemma rat_den_sum_not_dvd {α : Type*} {p : ℕ} (hp : p.Prime) (s : Finset α) (f : α → ℚ)
    (hf : ∀ a ∈ s, ¬ p ∣ (f a).den) : ¬ p ∣ (∑ a ∈ s, f a).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rat_den_add_not_dvd hp (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma rat_den_one_div_nat {q : ℕ} (hq : 0 < q) : ((1 : ℚ) / (q : ℚ)).den = q := by
  have h1 : ((1 : ℚ) / (q : ℚ)).den ∣ q :=
    rat_den_dvd_of_eq_div _ 1 q hq (by norm_num)
  have h2 : q ∣ ((1 : ℚ) / (q : ℚ)).den :=
    dvd_rat_den_of_eq_div_coprime _ 1 q hq (by norm_num) (by simp)
  exact Nat.dvd_antisymm h1 h2

private lemma prime_dvd_bernoulli_den_iff {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ∣ (bernoulli (2 * k)).den ↔ (p - 1) ∣ 2 * k := by
  let S : Finset ℕ := (Finset.range (2 * k + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * k
  rcases Bernoulli.vonStaudt_clausen k with ⟨z, hz⟩
  have hB : bernoulli (2 * k) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / (q : ℚ) := by
    have : bernoulli (2 * k) + ∑ q ∈ S, (1 : ℚ) / (q : ℚ) = (z : ℚ) := by
      simpa [S] using hz.symm
    linarith
  have hother : ∀ q ∈ S.erase p, ¬ p ∣ ((1 : ℚ) / (q : ℚ)).den := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hne, hqS⟩
    have hqp : q.Prime := ((Finset.mem_filter.mp hqS).2).1
    rw [rat_den_one_div_nat hqp.pos]
    intro hdvd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd).symm
  constructor
  · intro hd
    by_contra hnd
    have hnotin : p ∉ S := fun h => hnd ((Finset.mem_filter.mp h).2).2
    have hsum : ¬ p ∣ (∑ q ∈ S, (1 : ℚ) / (q : ℚ)).den := by
      refine rat_den_sum_not_dvd hp S _ fun q hq => ?_
      have hne : q ≠ p := fun heq => hnotin (heq ▸ hq)
      exact hother q (Finset.mem_erase.mpr ⟨hne, hq⟩)
    have hBnd : ¬ p ∣ (bernoulli (2 * k)).den := by
      rw [hB]; exact rat_den_sub_not_dvd hp (by simp [hp.not_dvd_one]) hsum
    exact hBnd hd
  · intro hdiv
    have hle : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hdiv
    have hmem : p ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hdiv⟩
    have hsplit : (1 : ℚ) / (p : ℚ) =
        ((z : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / (q : ℚ)) - bernoulli (2 * k) := by
      have hs := Finset.add_sum_erase S (fun q : ℕ => (1 : ℚ) / (q : ℚ)) hmem
      linarith
    have hrest : ¬ p ∣ ((z : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / (q : ℚ)).den :=
      rat_den_sub_not_dvd hp (by simp [hp.not_dvd_one]) (rat_den_sum_not_dvd hp _ _ hother)
    by_contra hBnd
    have := rat_den_sub_not_dvd hp hrest hBnd
    rw [← hsplit, rat_den_one_div_nat hp.pos] at this
    exact this dvd_rfl

private lemma coprime_bernoulli_den_iff {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    Nat.Coprime n (bernoulli (n - 1)).den ↔
      ∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, n - 1 = 2 * k := by rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hk1 : 1 ≤ k := by omega
  rw [hk]
  constructor
  · intro hcop p hp hpn hdiv
    have hpd : p ∣ (bernoulli (2 * k)).den := (prime_dvd_bernoulli_den_iff hk1 hp).mpr hdiv
    have h1 : p ∣ Nat.gcd n (bernoulli (2 * k)).den := Nat.dvd_gcd hpn hpd
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  · intro hall
    by_contra hnc
    rcases Nat.Prime.not_coprime_iff_dvd.mp hnc with ⟨p, hp, hpn, hpd⟩
    exact hall p hp hpn ((prime_dvd_bernoulli_den_iff hk1 hp).mp hpd)

/-! ### Part 2: Parent empirical even-index formula and `a p = 1` -/

private lemma coeff_even_rhs (n : ℕ) (hn : 1 ≤ n) :
    coeff n ((X : PowerSeries ℚ) * (2 * ((X - 1) ^ 2)⁻¹ - 1)) =
      if n = 1 then 1 else 2 * (n : ℚ) := by
  have hinv : ((X - 1 : PowerSeries ℚ) ^ 2) * (mk fun k : ℕ => ((k : ℚ) + 1)) = 1 := by
    ext k
    have hexp : (X - 1 : PowerSeries ℚ) ^ 2 = 1 - 2 * X ^ 1 + X ^ 2 := by ring
    rw [hexp, add_mul, sub_mul, one_mul, map_add, map_sub,
      show (2 : PowerSeries ℚ) = C 2 from (map_ofNat (C : ℚ →+* PowerSeries ℚ) 2).symm,
      mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_mk, coeff_one]
    match k with
    | 0 => norm_num
    | 1 => norm_num [coeff_mk]
    | m + 2 =>
      simp only [show 1 ≤ m + 2 by omega, show 2 ≤ m + 2 by omega,
        show ¬(m + 2 = 0) by omega, ↓reduceIte, coeff_mk]
      have h1 : ((m + 2 - 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by exact_mod_cast (by omega : m + 2 - 1 = m + 1)
      have h2 : ((m + 2 - 2 : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast (by omega : m + 2 - 2 = m)
      rw [h1, h2]; push_cast; ring
  have hinv_eq : ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹ = mk fun k : ℕ => ((k : ℚ) + 1) := by
    have hmul : ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹ * ((X - 1 : PowerSeries ℚ) ^ 2) = 1 :=
      PowerSeries.inv_mul_cancel _ (by simp [map_pow, map_sub])
    calc ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹
        = ((X - 1 : PowerSeries ℚ) ^ 2)⁻¹ *
            (((X - 1 : PowerSeries ℚ) ^ 2) * mk fun k : ℕ => ((k : ℚ) + 1)) := by
          rw [hinv, mul_one]
      _ = (((X - 1 : PowerSeries ℚ) ^ 2)⁻¹ * ((X - 1 : PowerSeries ℚ) ^ 2)) *
            mk fun k : ℕ => ((k : ℚ) + 1) := by ring
      _ = mk fun k : ℕ => ((k : ℚ) + 1) := by rw [hmul, one_mul]
  rw [hinv_eq, show (X : PowerSeries ℚ) = X ^ 1 by rw [pow_one], coeff_X_pow_mul',
    if_pos hn, map_sub,
    show (2 : PowerSeries ℚ) = C 2 from (map_ofNat (C : ℚ →+* PowerSeries ℚ) 2).symm,
    coeff_C_mul, coeff_mk, coeff_one]
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => norm_num
    | succ r =>
      simp only [Nat.add_sub_cancel, show ¬(r + 1 = 0) by omega, show ¬(r + 2 = 1) by omega, ↓reduceIte]
      push_cast; ring

private lemma a_even_formula (n : ℕ) (hn : 1 ≤ n) :
    a (2 * n) = coeff n ((X : PowerSeries ℚ) * (2 * ((X - 1) ^ 2)⁻¹ - 1)) := by
  rw [coeff_even_rhs n hn]
  unfold a
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      norm_num [bernoulli_one]
    | succ r =>
      have hodd : Odd (2 * (r + 2) - 1) := ⟨r + 1, by omega⟩
      have hne1 : 2 * (r + 2) - 1 ≠ 1 := by omega
      have hB0 : bernoulli (2 * (r + 2) - 1) = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
      rw [hB0, mul_zero, Rat.den_zero, if_neg (by omega)]
      push_cast; ring

private lemma a_prime (p : ℕ) (hp : p.Prime) : a p = 1 := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hgt
  · have h := a_even_formula 1 (by omega)
    rw [coeff_even_rhs 1 (by omega)] at h
    simpa using h
  · have hodd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ : ∃ k, p - 1 = 2 * k := by rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hpd : p ∣ (bernoulli (2 * k)).den :=
      (prime_dvd_bernoulli_den_iff hk1 hp).mpr (by rw [← hk])
    rcases hpd with ⟨d, hd⟩
    have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hd; exact (bernoulli (2 * k)).den_nz hd
    have hmul : (p : ℚ) * bernoulli (2 * k) = (bernoulli (2 * k)).num / (d : ℚ) := by
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
      conv_lhs => rw [← (bernoulli (2 * k)).num_div_den, hd]
      push_cast; field_simp [hp', hd']
    have h1 : ((p : ℚ) * bernoulli (2 * k)).den ∣ d :=
      rat_den_dvd_of_eq_div _ _ d hdpos hmul
    have hcop : Nat.Coprime (bernoulli (2 * k)).num.natAbs d :=
      (bernoulli (2 * k)).reduced.coprime_dvd_right ⟨p, by linarith⟩
    have h2 : d ∣ ((p : ℚ) * bernoulli (2 * k)).den :=
      dvd_rat_den_of_eq_div_coprime _ _ d hdpos hmul hcop
    have hden_eq : ((p : ℚ) * bernoulli (2 * k)).den = d := Nat.dvd_antisymm h1 h2
    unfold a
    rw [hk, hden_eq, hd]
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
    push_cast; field_simp [hd']

/-! ### Part 3: Faulhaber + von Staudt-Clausen link to `∑ k^(n-1)` and `∑ k^n` -/

private lemma rat_den_mul_not_dvd {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x * y).den := by
  intro h
  have hd : (x * y).den ∣ x.den * y.den := Rat.mul_den_dvd x y
  rcases hp.dvd_mul.mp (dvd_trans h hd) with h1 | h2
  · exact hx h1
  · exact hy h2

private lemma bernoulli_mul_prime_den_not_dvd {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (i : ℕ) :
    ¬ p ∣ ((p : ℚ) * bernoulli i).den := by
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | hodd
  · rcases eq_or_ne m 0 with rfl | hne
    · rw [show i = 0 by omega]; simp [bernoulli_zero, hp.not_dvd_one]
    · rw [show i = 2 * m by omega]
      let S : Finset ℕ := (Finset.range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
      rcases Bernoulli.vonStaudt_clausen m with ⟨z, hz⟩
      have hB : bernoulli (2 * m) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / (q : ℚ) := by
        have : bernoulli (2 * m) + ∑ q ∈ S, (1 : ℚ) / (q : ℚ) = (z : ℚ) := by
          simpa [S] using hz.symm
        linarith
      rw [hB, mul_sub, Finset.mul_sum]
      refine rat_den_sub_not_dvd hp (by
        have : ((p : ℚ) * (z : ℚ)) = ((p * z : ℤ) : ℚ) := by push_cast; rfl
        rw [this, Rat.den_intCast]; exact hp.not_dvd_one) ?_
      refine rat_den_sum_not_dvd hp S _ fun q hq => ?_
      have hqp : q.Prime := ((Finset.mem_filter.mp hq).2).1
      by_cases hEq : q = p
      · rw [hEq]
        have : (p : ℚ) * ((1 : ℚ) / (p : ℚ)) = 1 := by
          have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
          field_simp [hp']
        rw [this]; simp [hp.not_dvd_one]
      · refine rat_den_mul_not_dvd hp (by simp [hp.not_dvd_one]) ?_
        rw [rat_den_one_div_nat hqp.pos]
        intro hd
        exact hEq ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd).symm
  · by_cases h1 : i = 1
    · subst h1
      have : (p : ℚ) * bernoulli 1 = (-(p : ℤ) : ℚ) / (2 : ℚ) := by
        rw [bernoulli_one]; push_cast; ring
      have hdvd : ((p : ℚ) * bernoulli 1).den ∣ 2 :=
        rat_den_dvd_of_eq_div _ (-(p : ℤ)) 2 (by omega) this
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (dvd_trans h hdvd)
      omega
    · rw [bernoulli_eq_zero_of_odd hodd (by rcases hodd with ⟨m, rfl⟩; omega), mul_zero]
      simp [hp.not_dvd_one]

private lemma three_pow_ge_add_two (v : ℕ) (hv : 1 ≤ v) : v + 2 ≤ 3 ^ v := by
  induction v with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have := ih (by omega)
      calc (m + 2) + 2 = (m + 1 + 2) + 1 := by omega
        _ ≤ 3 ^ (m + 1) + 1 := by omega
        _ ≤ 3 * 3 ^ (m + 1) := by omega
        _ = 3 ^ (m + 2) := by ring

private lemma faulhaber_diff_not_dvd {n p : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hp : p.Prime) (hpn : p ∣ n) :
    ¬ p ∣ ((∑ k ∈ Finset.Ico 1 n, (k : ℚ) ^ (n - 1)) / (n : ℚ) - bernoulli (n - 1)).den := by
  have hp3 : 3 ≤ p := by
    rcases eq_or_lt_of_le hp.two_le with rfl | hgt
    · rcases hodd with ⟨m, rfl⟩; omega
    · omega
  have hsum_eq : (∑ k ∈ Finset.Ico 1 n, (k : ℚ) ^ (n - 1)) =
      ∑ k ∈ Finset.range n, (k : ℚ) ^ (n - 1) := by
    have hr : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  have hf := sum_range_pow n (n - 1)
  rw [show n - 1 + 1 = n by omega, show ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) by
    exact_mod_cast (by omega : n - 1 + 1 = n)] at hf
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hdiv : (∑ k ∈ Finset.Ico 1 n, (k : ℚ) ^ (n - 1)) / (n : ℚ) - bernoulli (n - 1) =
      ∑ i ∈ Finset.range (n - 1),
        bernoulli i * (n.choose i : ℚ) * (n : ℚ) ^ (n - i) / ((n : ℚ) ^ 2) := by
    rw [hsum_eq, hf]
    have hsplit : ∑ i ∈ Finset.range n,
          bernoulli i * (n.choose i : ℚ) * (n : ℚ) ^ (n - i) / (n : ℚ) =
        (∑ i ∈ Finset.range (n - 1),
          bernoulli i * (n.choose i : ℚ) * (n : ℚ) ^ (n - i) / (n : ℚ)) +
        bernoulli (n - 1) * (n.choose (n - 1) : ℚ) * (n : ℚ) ^ (n - (n - 1)) / (n : ℚ) := by
      have := Finset.sum_range_succ
        (fun i => bernoulli i * (n.choose i : ℚ) * (n : ℚ) ^ (n - i) / (n : ℚ)) (n - 1)
      rwa [show n - 1 + 1 = n by omega] at this
    rw [hsplit]
    have hch : n.choose (n - 1) = n := by
      have hsym := Nat.choose_symm (show n - 1 ≤ n by omega)
      rw [show n - (n - 1) = 1 by omega, Nat.choose_one_right] at hsym
      exact hsym.symm
    rw [hch, show n - (n - 1) = 1 by omega, pow_one, add_div, Finset.sum_div]
    have hlast : bernoulli (n - 1) * (n : ℚ) * (n : ℚ) / (n : ℚ) / (n : ℚ) = bernoulli (n - 1) := by
      field_simp [hn']
    rw [hlast, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ => by rw [div_div, sq]
  rw [hdiv]
  refine rat_den_sum_not_dvd hp _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hi1 : i = 1
  · subst hi1
    have hch1 : n.choose 1 = n := Nat.choose_one_right n
    have hval : bernoulli 1 * (n.choose 1 : ℚ) * (n : ℚ) ^ (n - 1) / (n : ℚ) ^ 2 =
        -((n : ℚ) ^ (n - 2)) / 2 := by
      have hnp : (n : ℚ) ^ (n - 1) = (n : ℚ) * (n : ℚ) ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = 1 + (n - 2) by rcases hodd with ⟨m, rfl⟩; omega, pow_add, pow_one]
      rw [bernoulli_one, hch1, hnp]; field_simp [hn']
    rw [hval]
    have hd2 : (-((n : ℚ) ^ (n - 2)) / 2).den ∣ 2 :=
      rat_den_dvd_of_eq_div _ (-(n : ℤ) ^ (n - 2)) 2 (by omega) (by push_cast; rfl)
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (dvd_trans h hd2)
    omega
  by_cases hi2 : i = n - 2
  · subst hi2
    have hodd' : Odd (n - 2) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
    have hgt1 : 1 < n - 2 := by rcases hodd with ⟨m, rfl⟩; omega
    rw [bernoulli_eq_zero_of_odd hodd' hgt1, zero_mul, zero_mul, zero_div]
    simp [hp.not_dvd_one]
  · set r : ℕ := n - i
    have hr3 : 3 ≤ r := by omega
    have hch_eq : (n.choose i : ℚ) * (r : ℚ) = (n : ℚ) * ((n - 1).choose i : ℚ) := by
      have hnat : n.choose i * (n - i) = n * (n - 1).choose i := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ n - 1 by omega)
        have hf1 : n.factorial = n * (n - 1).factorial := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
          rw [show n - 1 + 1 = n by omega]
        have hf2 : (n - i).factorial = (n - i) * (n - 1 - i).factorial := by
          conv_lhs => rw [show n - i = (n - 1 - i) + 1 by omega, Nat.factorial_succ]
          rw [show n - 1 - i + 1 = n - i by omega]
        rw [hf1, hf2] at h1
        have hpos : 0 < i.factorial * (n - 1 - i).factorial := by positivity
        have hmul : (i.factorial * (n - 1 - i).factorial) * (n.choose i * (n - i)) =
            (i.factorial * (n - 1 - i).factorial) * (n * (n - 1).choose i) := by
          have h2' := congrArg (fun x => n * x) h2
          linarith
        exact Nat.eq_of_mul_eq_mul_left hpos hmul
      exact_mod_cast hnat
    have : Fact p.Prime := ⟨hp⟩
    set v : ℕ := padicValNat p r
    have hpdvd_r : p ^ v ∣ r := pow_padicValNat_dvd
    rcases hpdvd_r with ⟨t, ht⟩
    have ht_ndvd : ¬ p ∣ t := by
      intro hpt
      have hsucc : p ^ (v + 1) ∣ r := by
        rcases hpt with ⟨u, hu⟩
        exact ⟨u, by rw [ht, hu]; ring⟩
      have hle := padicValNat_dvd_iff_le (show r ≠ 0 by omega) |>.mp hsucc
      omega
    have hv_bound : v + 1 ≤ r - 1 := by
      cases hv : v with
      | zero => omega
      | succ k =>
        have h3v : (k + 1) + 2 ≤ 3 ^ (k + 1) := three_pow_ge_add_two (k + 1) (by omega)
        have h3p : 3 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp3 (k + 1)
        have hpr : p ^ (k + 1) ≤ r := Nat.le_of_dvd (by omega) ⟨t, by rwa [hv] at ht⟩
        omega
    have hnpow : p ^ (v + 1) ∣ n ^ (r - 1) :=
      dvd_trans (Nat.pow_dvd_pow p hv_bound) (pow_dvd_pow_of_dvd hpn (r - 1))
    rcases hnpow with ⟨M, hM⟩
    have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have ht' : (t : ℚ) ≠ 0 := by
      intro h; have : t = 0 := by exact_mod_cast h
      rw [this, mul_zero] at ht; omega
    have hrewrite : bernoulli i * (n.choose i : ℚ) * (n : ℚ) ^ r / (n : ℚ) ^ 2 =
        ((p : ℚ) * bernoulli i) * (((n - 1).choose i : ℚ) * (M : ℚ)) * ((1 : ℚ) / (t : ℚ)) := by
      have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hnr : (n : ℚ) ^ r = (n : ℚ) * (n : ℚ) ^ (r - 1) := by
        conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
      have hM' : (n : ℚ) ^ (r - 1) = (p : ℚ) ^ (v + 1) * (M : ℚ) := by exact_mod_cast hM
      have ht_q : (r : ℚ) = (p : ℚ) ^ v * (t : ℚ) := by exact_mod_cast ht
      have hch_div : (n.choose i : ℚ) = (n : ℚ) * ((n - 1).choose i : ℚ) / (r : ℚ) := by
        field_simp [hr']; linarith
      rw [hch_div, hnr, hM', ht_q, pow_succ']
      field_simp [hn', hp', ht']
    rw [hrewrite]
    refine rat_den_mul_not_dvd hp ?_ ?_
    · refine rat_den_mul_not_dvd hp (bernoulli_mul_prime_den_not_dvd hp hp3 i) ?_
      have : (((n - 1).choose i : ℚ) * (M : ℚ)) = ((((n - 1).choose i * M : ℕ) : ℚ)) := by push_cast; rfl
      rw [this, Rat.den_natCast]; exact hp.not_dvd_one
    · rw [rat_den_one_div_nat (by
        by_contra h0; push Not at h0
        have : t = 0 := by omega
        rw [this, mul_zero] at ht; omega)]
      exact ht_ndvd

private lemma coprime_bernoulli_den_iff_dvd_sum {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    Nat.Coprime n (bernoulli (n - 1)).den ↔
      n ∣ ∑ k ∈ Finset.Ico 1 n, k ^ (n - 1) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set S : ℕ := ∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)
  have hS_cast : (∑ k ∈ Finset.Ico 1 n, (k : ℚ) ^ (n - 1)) = (S : ℚ) := by
    unfold S; push_cast; rfl
  have hdvd_iff : n ∣ S ↔ ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ∣ ((S : ℚ) / (n : ℚ)).den := by
    constructor
    · rintro ⟨q, hq⟩ p hp _
      have : (S : ℚ) / (n : ℚ) = (q : ℚ) := by
        have hq' : (S : ℚ) = (n : ℚ) * (q : ℚ) := by exact_mod_cast hq
        field_simp [hn']; linarith
      rw [this]; simp [hp.not_dvd_one]
    · intro hall
      have hden_eq : ((S : ℚ) / (n : ℚ)).den = 1 := by
        by_contra hne
        rcases Nat.exists_prime_and_dvd hne with ⟨p, hp, hpd⟩
        have hdn : ((S : ℚ) / (n : ℚ)).den ∣ n :=
          rat_den_dvd_of_eq_div _ (S : ℤ) n (by omega) (by push_cast; rfl)
        exact hall p hp (dvd_trans hpd hdn) hpd
      have hq : (S : ℚ) / (n : ℚ) = (((S : ℚ) / (n : ℚ)).num : ℚ) := by
        have := ((S : ℚ) / (n : ℚ)).num_div_den
        rw [hden_eq, Nat.cast_one, div_one] at this
        exact this.symm
      have hS_int : (S : ℤ) = ((S : ℚ) / (n : ℚ)).num * (n : ℤ) := by
        have : (S : ℚ) = (((S : ℚ) / (n : ℚ)).num : ℚ) * (n : ℚ) := by
          field_simp [hn'] at hq ⊢; linarith
        exact_mod_cast this
      exact_mod_cast (show (n : ℤ) ∣ (S : ℤ) from ⟨_, by linarith⟩)
  rw [hdvd_iff]
  constructor
  · intro hcop p hp hpn
    have hBnd : ¬ p ∣ (bernoulli (n - 1)).den := fun hpd => by
      have h1 : p ∣ Nat.gcd n (bernoulli (n - 1)).den := Nat.dvd_gcd hpn hpd
      rw [hcop.gcd_eq_one] at h1; exact hp.not_dvd_one h1
    have hdiff := faulhaber_diff_not_dvd hn hodd hp hpn
    rw [hS_cast] at hdiff
    have heq : (S : ℚ) / (n : ℚ) =
        ((S : ℚ) / (n : ℚ) - bernoulli (n - 1)) + bernoulli (n - 1) := by ring
    rw [heq]; exact rat_den_add_not_dvd hp hdiff hBnd
  · intro hall
    by_contra hnc
    rcases Nat.Prime.not_coprime_iff_dvd.mp hnc with ⟨p, hp, hpn, hpd⟩
    have hSnd := hall p hp hpn
    have hdiff := faulhaber_diff_not_dvd hn hodd hp hpn
    rw [hS_cast] at hdiff
    have heq : bernoulli (n - 1) =
        (S : ℚ) / (n : ℚ) - ((S : ℚ) / (n : ℚ) - bernoulli (n - 1)) := by ring
    have := rat_den_sub_not_dvd hp hSnd hdiff
    rw [← heq] at this
    exact this hpd

/-! ### Part 4: Link `n ∣ ∑ k^(n-1)` and `n^3 ∣ ∑ k^n` (A121707) -/

private lemma two_mul_sum_pow_n_mod {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    (n ^ 3 : ℤ) ∣ 2 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ n) -
      (n : ℤ) ^ 2 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ (n - 1)) := by
  have href : ∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ n =
      ∑ k ∈ Finset.Ico 1 n, ((n : ℤ) - (k : ℤ)) ^ n := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
    · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨n - b, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Ico] at hk
      rw [show (n : ℤ) - ((n - k : ℕ) : ℤ) = (k : ℤ) by omega]
  have h2sum : 2 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ n) =
      ∑ k ∈ Finset.Ico 1 n, ((k : ℤ) ^ n + ((n : ℤ) - (k : ℤ)) ^ n) := by
    rw [Finset.sum_add_distrib, ← href]; ring
  rw [h2sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  have hexp : ((n : ℤ) - (k : ℤ)) ^ n =
      ∑ j ∈ Finset.range (n + 1), (n : ℤ) ^ j * (-(k : ℤ)) ^ (n - j) * (n.choose j : ℤ) := by
    rw [show (n : ℤ) - (k : ℤ) = (n : ℤ) + (-(k : ℤ)) by ring, add_pow]
  rw [hexp]
  have hsplit : ∑ j ∈ Finset.range (n + 1), (n : ℤ) ^ j * (-(k : ℤ)) ^ (n - j) * (n.choose j : ℤ) =
      (-(k : ℤ)) ^ n +
      (n : ℤ) ^ 2 * (-(k : ℤ)) ^ (n - 1) +
      (n : ℤ) ^ 2 * (-(k : ℤ)) ^ (n - 2) * (n.choose 2 : ℤ) +
      ∑ j ∈ Finset.Ico 3 (n + 1), (n : ℤ) ^ j * (-(k : ℤ)) ^ (n - j) * (n.choose j : ℤ) := by
    have hr : Finset.range (n + 1) = insert 0 (insert 1 (insert 2 (Finset.Ico 3 (n + 1)))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hge3 : 3 ≤ n := by rcases hodd with ⟨m, rfl⟩; omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    ring
  rw [hsplit]
  have hneg_odd : (-(k : ℤ)) ^ n = -((k : ℤ) ^ n) := Odd.neg_pow hodd _
  have hneg_even : (-(k : ℤ)) ^ (n - 1) = (k : ℤ) ^ (n - 1) := by
    have hEv : Even (n - 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    exact Even.neg_pow hEv _
  rw [hneg_odd, hneg_even]
  have hterm2 : (n : ℤ) ^ 3 ∣ (n : ℤ) ^ 2 * (-(k : ℤ)) ^ (n - 2) * (n.choose 2 : ℤ) := by
    obtain ⟨m, hm⟩ := hodd
    have hch2 : (n.choose 2 : ℤ) = (n : ℤ) * (m : ℤ) := by
      have : n.choose 2 = n * m := by
        rw [Nat.choose_two_right, hm, show 2 * m + 1 - 1 = 2 * m by omega,
          show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
      exact_mod_cast this
    rw [hch2]
    exact ⟨(-(k : ℤ)) ^ (n - 2) * (m : ℤ), by ring⟩
  have htail : (n : ℤ) ^ 3 ∣ ∑ j ∈ Finset.Ico 3 (n + 1),
      (n : ℤ) ^ j * (-(k : ℤ)) ^ (n - j) * (n.choose j : ℤ) := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (n : ℤ) hj.1) _) _
  have hsimp : (k : ℤ) ^ n + (-((k : ℤ) ^ n) + (n : ℤ) ^ 2 * (k : ℤ) ^ (n - 1) +
        (n : ℤ) ^ 2 * (-(k : ℤ)) ^ (n - 2) * (n.choose 2 : ℤ) +
        ∑ j ∈ Finset.Ico 3 (n + 1), (n : ℤ) ^ j * (-(k : ℤ)) ^ (n - j) * (n.choose j : ℤ)) -
      (n : ℤ) ^ 2 * (k : ℤ) ^ (n - 1) =
      (n : ℤ) ^ 2 * (-(k : ℤ)) ^ (n - 2) * (n.choose 2 : ℤ) +
      ∑ j ∈ Finset.Ico 3 (n + 1), (n : ℤ) ^ j * (-(k : ℤ)) ^ (n - j) * (n.choose j : ℤ) := by ring
  rw [hsimp]
  exact dvd_add hterm2 htail

private lemma odd_pow_two_pow_mod {k : ℕ} (hk : Odd k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ (r + 2) ∣ k ^ (2 ^ r) - 1 := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rcases hk with ⟨t, rfl⟩
      have hsq : (2 * t + 1) ^ 2 - 1 = 4 * t * (t + 1) := by
        have : 1 ≤ (2 * t + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        zify [this]; ring
      change 2 ^ 3 ∣ (2 * t + 1) ^ 2 - 1
      rw [hsq]
      rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact ⟨s * (2 * s + 1), by ring⟩
      · exact ⟨(2 * s + 1) * (s + 1), by ring⟩
    | succ r' =>
      have hih := ih (by omega)
      have hge : 1 ≤ k ^ (2 ^ (r' + 1)) := Nat.one_le_pow _ _ (by rcases hk with ⟨t, rfl⟩; omega)
      rcases hih with ⟨q, hq⟩
      have hpow : k ^ (2 ^ (r' + 1)) = 1 + 2 ^ (r' + 3) * q := by
        rw [show r' + 1 + 2 = r' + 3 by omega] at hq; omega
      have hnext : k ^ (2 ^ (r' + 2)) = (k ^ (2 ^ (r' + 1))) ^ 2 := by
        rw [← pow_mul, show 2 ^ (r' + 1) * 2 = 2 ^ (r' + 2) by ring]
      rw [hnext, hpow, show (1 + 2 ^ (r' + 3) * q) ^ 2 - 1 =
          2 ^ (r' + 4) * (q + 2 ^ (r' + 2) * q ^ 2) by
        have h1 : 1 ≤ (1 + 2 ^ (r' + 3) * q) ^ 2 := by nlinarith
        zify [h1]; ring]
      exact ⟨q + 2 ^ (r' + 2) * q ^ 2, rfl⟩

private lemma two_pow_ge_add_one (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    calc k + 1 + 1 ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

private lemma even_not_isA121707 {n : ℕ} (hn : 1 < n) (hev : Even n) : ¬ IsA121707 n := by
  rintro ⟨_, hdvd⟩
  set a : ℕ := padicValNat 2 n
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have h2a_dvd : 2 ^ a ∣ n := pow_padicValNat_dvd
  rcases h2a_dvd with ⟨m, hm⟩
  have ha1 : 1 ≤ a := by
    have : 2 ∣ n := even_iff_two_dvd.mp hev
    exact one_le_padicValNat_of_dvd (by omega) this
  have hmodd : Odd m := by
    by_contra hme
    have h2m : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hme)
    rcases h2m with ⟨u, hu⟩
    have : 2 ^ (a + 1) ∣ n := ⟨u, by rw [hm, hu]; ring⟩
    have := (padicValNat_dvd_iff_le (show n ≠ 0 by omega)).mp this
    omega
  have h2a_sum : 2 ^ a ∣ ∑ k ∈ Finset.Ico 1 n, k ^ n :=
    dvd_trans (pow_dvd_pow 2 (by omega : a ≤ 3 * a))
      (dvd_trans (by
        have h3 : (2 ^ a) ^ 3 ∣ n ^ 3 := pow_dvd_pow_of_dvd (pow_padicValNat_dvd : 2 ^ a ∣ n) 3
        rwa [← pow_mul, mul_comm] at h3) hdvd)
  have hsum_mod : (∑ k ∈ Finset.Ico 1 n, k ^ n) ≡ 2 ^ (a - 1) * m [MOD 2 ^ a] := by
    have hterm : ∀ k ∈ Finset.Ico 1 n,
        k ^ n ≡ (if k % 2 = 1 then 1 else 0) [MOD 2 ^ a] := by
      intro k _
      by_cases ho : k % 2 = 1
      · rw [if_pos ho]
        have hkodd : Odd k := Nat.odd_iff.mpr ho
        have h1 : 2 ^ a ∣ k ^ (2 ^ a) - 1 :=
          dvd_trans (pow_dvd_pow 2 (by omega : a ≤ a + 2)) (odd_pow_two_pow_mod hkodd a ha1)
        have h2 : k ^ (2 ^ a) - 1 ∣ (k ^ (2 ^ a)) ^ m - 1 := by
          have hz : ((k ^ (2 ^ a) : ℤ) - 1) ∣ (k ^ (2 ^ a) : ℤ) ^ m - 1 ^ m :=
            sub_dvd_pow_sub_pow (k ^ (2 ^ a) : ℤ) 1 m
          have h1 : 1 ≤ k ^ (2 ^ a) := Nat.one_le_pow _ _ (by rcases hkodd with ⟨t, rfl⟩; omega)
          have h2 : 1 ≤ (k ^ (2 ^ a)) ^ m := Nat.one_le_pow _ _ (by omega)
          rw [one_pow] at hz
          have := (show ((k ^ (2 ^ a) - 1 : ℕ) : ℤ) ∣ (((k ^ (2 ^ a)) ^ m - 1 : ℕ) : ℤ) by
            simpa [Int.ofNat_sub h1, Int.ofNat_sub h2] using hz)
          exact_mod_cast this
        have h3 : 2 ^ a ∣ k ^ n - 1 := by
          rw [hm, pow_mul]; exact dvd_trans h1 h2
        have hge : 1 ≤ k ^ n := Nat.one_le_pow _ _ (by rcases hkodd with ⟨t, rfl⟩; omega)
        exact (Nat.modEq_iff_dvd' hge).mpr h3 |>.symm
      · rw [if_neg ho]
        have h2k : 2 ∣ k := by omega
        have hna : a ≤ n := by
          have := two_pow_ge_add_one a
          have h2le : 2 ^ a ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          omega
        have h2n : 2 ^ a ∣ k ^ n :=
          dvd_trans (pow_dvd_pow 2 hna) (pow_dvd_pow_of_dvd h2k n)
        exact Nat.modEq_zero_iff_dvd.mpr h2n
    have hmod_sum := Nat.ModEq.sum hterm
    have hcnt : ∑ k ∈ Finset.Ico 1 n, (if k % 2 = 1 then 1 else 0) = 2 ^ (a - 1) * m := by
      have : ∑ k ∈ Finset.Ico 1 n, (if k % 2 = 1 then 1 else 0) =
          ((Finset.Ico 1 n).filter fun k => k % 2 = 1).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [this]
      have hbij : ((Finset.Ico 1 n).filter fun k => k % 2 = 1).card =
          (Finset.range (2 ^ (a - 1) * m)).card := by
        refine Finset.card_bij (fun k _ => k / 2) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hk ⊢
          have h2eq : 2 * (2 ^ (a - 1) * m) = n := by
            rw [hm, ← mul_assoc, show 2 * 2 ^ (a - 1) = 2 ^ a by
              conv_rhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]]
          omega
        · intro x hx y hy heq
          simp only [Finset.mem_filter] at hx hy; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          have h2eq : 2 * (2 ^ (a - 1) * m) = n := by
            rw [hm, ← mul_assoc, show 2 * 2 ^ (a - 1) = 2 ^ a by
              conv_rhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]]
          exact ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), by omega⟩, by omega⟩
      rw [hbij, Finset.card_range]
    rwa [hcnt] at hmod_sum
  have hdiv_half : 2 ^ a ∣ 2 ^ (a - 1) * m :=
    Nat.modEq_zero_iff_dvd.mp (hsum_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2a_sum))
  have h2_m : 2 ∣ m := by
    have : 2 ^ (a - 1) * 2 ∣ 2 ^ (a - 1) * m := by
      rwa [show 2 ^ (a - 1) * 2 = 2 ^ a by
        conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ]]
    exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (a - 1))).mp this
  rcases hmodd with ⟨t, rfl⟩
  omega

private lemma isA121707_iff_odd_dvd {n : ℕ} (hn : 1 < n) :
    IsA121707 n ↔ Odd n ∧ n ∣ ∑ k ∈ Finset.Ico 1 n, k ^ (n - 1) := by
  constructor
  · intro hA
    have hodd : Odd n := by
      by_contra hno
      exact even_not_isA121707 hn (Nat.not_odd_iff_even.mp hno) hA
    refine ⟨hodd, ?_⟩
    have hrel := two_mul_sum_pow_n_mod hn hodd
    have hd1 : (n ^ 3 : ℤ) ∣ 2 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ n) :=
      dvd_mul_of_dvd_right (by exact_mod_cast hA.2) 2
    have hd2 : (n ^ 3 : ℤ) ∣ (n : ℤ) ^ 2 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ (n - 1)) := by
      have := dvd_sub hd1 hrel
      simpa using this
    have : (n : ℤ) ∣ ∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ (n - 1) := by
      have h3 : (n : ℤ) ^ 2 * (n : ℤ) ∣ (n : ℤ) ^ 2 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ (n - 1)) := by
        simpa [pow_succ] using hd2
      have hne0 : ((n : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (by omega : n ≠ 0))
      exact (mul_dvd_mul_iff_left hne0).mp h3
    exact_mod_cast this
  · rintro ⟨hodd, hdvd⟩
    refine ⟨hn, ?_⟩
    have hrel := two_mul_sum_pow_n_mod hn hodd
    have hd2 : (n ^ 3 : ℤ) ∣ (n : ℤ) ^ 2 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ (n - 1)) := by
      have h1 : (n : ℤ) ^ 2 * (n : ℤ) ∣ (n : ℤ) ^ 2 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ (n - 1)) :=
        mul_dvd_mul_left ((n : ℤ) ^ 2) (by exact_mod_cast hdvd)
      rwa [← pow_succ] at h1
    have h2d : (n ^ 3 : ℤ) ∣ 2 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) ^ n) := by
      have := dvd_add hrel hd2
      simpa using this
    have h2n : Nat.Coprime (n ^ 3) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      rcases hodd with ⟨m, rfl⟩; omega).symm.pow_left 3
    have hnat : n ^ 3 ∣ 2 * ∑ k ∈ Finset.Ico 1 n, k ^ n := by exact_mod_cast h2d
    exact h2n.dvd_of_dvd_mul_left hnat

private lemma isA121707_iff_antiCarmichael {n : ℕ} (hn : 1 < n) :
    IsA121707 n ↔ IsAntiCarmichael n := by
  constructor
  · intro hA
    rcases (isA121707_iff_odd_dvd hn).mp hA with ⟨hodd, hdvd⟩
    exact ⟨hn, (coprime_bernoulli_den_iff hn hodd).mp
      ((coprime_bernoulli_den_iff_dvd_sum hn hodd).mpr hdvd)⟩
  · intro ⟨_, hall⟩
    have hodd : Odd n := by
      by_contra hno
      have h2 : 2 ∣ n := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hno)
      exact hall 2 Nat.prime_two h2 (by norm_num)
    exact (isA121707_iff_odd_dvd hn).mpr
      ⟨hodd, (coprime_bernoulli_den_iff_dvd_sum hn hodd).mp
        ((coprime_bernoulli_den_iff hn hodd).mpr hall)⟩

private lemma isA121707_props (n : ℕ) (hA : IsA121707 n) :
    ¬ n.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n → 5 ≤ p := by
  rcases (isA121707_iff_antiCarmichael hA.1).mp hA with ⟨hn, hall⟩
  refine ⟨fun hp => hall n hp dvd_rfl dvd_rfl, fun p hp hpn => ?_⟩
  have hodd : Odd n := by
    by_contra hno
    exact hall 2 Nat.prime_two (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hno)) (by norm_num)
  by_contra hlt
  have hgt : 2 ≤ p := hp.two_le
  have hcases : p = 2 ∨ p = 3 := by
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp (by norm_num)
  rcases hcases with rfl | rfl
  · exact hall 2 Nat.prime_two hpn (by norm_num)
  · exact hall 3 Nat.prime_three hpn (by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩)

end OMA.P_oeis_a326478_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a326478_c2.main := by
  refine ⟨OMA.P_oeis_a326478_c2.a_even_formula, ?_, ?_, ?_, ?_, ?_,
    OMA.P_oeis_a326478_c2.a_prime, OMA.P_oeis_a326478_c2.isA121707_props⟩
  · intro n hn
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hd' : ((bernoulli (n - 1)).den : ℚ) ≠ 0 := by exact_mod_cast (bernoulli (n - 1)).den_nz
    constructor
    · rintro ⟨ho, ha⟩
      refine ⟨ho, ?_⟩
      unfold OMA.S_oeis_a326478_c2.a at ha
      field_simp [hn', hd'] at ha
      exact_mod_cast ha
    · rintro ⟨ho, hden⟩
      refine ⟨ho, ?_⟩
      unfold OMA.S_oeis_a326478_c2.a
      rw [hden]
      field_simp [hd']
  · intro n hn
    exact and_congr_right fun _ => OMA.P_oeis_a326478_c2.rat_mul_nat_den_eq_iff n (by omega) _
  · intro n hn
    exact and_congr_right fun ho => OMA.P_oeis_a326478_c2.coprime_bernoulli_den_iff_dvd_sum hn ho
  · intro n hn
    exact (OMA.P_oeis_a326478_c2.isA121707_iff_odd_dvd hn).symm
  · intro n hn
    exact OMA.P_oeis_a326478_c2.isA121707_iff_antiCarmichael hn
