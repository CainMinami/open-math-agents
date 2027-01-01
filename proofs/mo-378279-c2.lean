import OMAStatements.S_mo_378279_c2

open OMA.S_mo_378279_c2 Finset Filter

noncomputable section

private def f (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

private lemma fp {p : ℕ} (h : p.Prime) : 0 < f p := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast h.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)

private lemma phi (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, f p := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

private lemma fewer {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ p ∈ t, Nat.Prime p) :
    ∏ p ∈ t, f p ≤ ∏ p ∈ s, f p := by
  rw [← prod_sdiff hst]
  apply mul_le_of_le_one_left (prod_nonneg fun p hp => (fp (ht p (hst hp))).le)
  exact prod_le_one (fun p hp => (fp (ht p (mem_sdiff.mp hp).1)).le)
    (fun p _ => sub_le_self _ (by positivity))

-- 每个大素因子都超过 2^16，因此至多有 k/2 个。用 Bernoulli 不等式控制乘积。
private lemma tailBound {n k : ℕ} (hk : 65536 ≤ k) (hn : 0 < n)
    (hu : n < 2 ^ (8 * (k+1))) :
    1 / 2 ≤ ∏ p ∈ n.primeFactors \ Nat.primesLE k, f p := by
  let s := n.primeFactors \ Nat.primesLE k
  have big (p : ℕ) (hp : p ∈ s) : k < p := by
    obtain ⟨h, h'⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge fun e => h' (Nat.mem_primesLE.mpr ⟨e, Nat.prime_of_mem_primeFactors h⟩)
  have small : 2 * s.card ≤ k := by
    have h : 2 ^ (16 * s.card) < 2 ^ (8 * (k+1)) := calc
      2 ^ (16 * s.card) = ∏ _p ∈ s, (2:ℕ)^16 := by rw [prod_const, pow_mul]
      _ ≤ ∏ p ∈ s, p := by
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hk.trans (big p hp).le)
      _ ≤ ∏ p ∈ n.primeFactors, p := by
        apply prod_le_prod_of_subset_of_one_le sdiff_subset
        · exact fun _ _ => Nat.zero_le _
        intro p hp _
        exact (Nat.prime_of_mem_primeFactors hp).pos
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
      _ < _ := hu
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  have kpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ki : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega))
  calc
    (1:ℝ) / 2 ≤ 1 + s.card * (-(k : ℝ)⁻¹) := by
      have h : 2 * (s.card : ℝ) ≤ k := by exact_mod_cast small
      rw [mul_neg, ← div_eq_mul_inv]
      linarith [(div_le_iff₀ kpos).mpr (show (s.card : ℝ) ≤ 1/2 * k by linarith)]
    _ ≤ (1 + -(k : ℝ)⁻¹) ^ s.card := one_add_mul_le_pow (by linarith) _
    _ = ∏ _p ∈ s, (1 + -(k : ℝ)⁻¹) := (prod_const _).symm
    _ ≤ ∏ p ∈ s, f p := by
      apply prod_le_prod (fun _ _ => by linarith)
      intro p hp
      rw [← sub_eq_add_neg]
      exact sub_le_sub_left (inv_anti₀ kpos (by exact_mod_cast (big p hp).le)) _


private lemma cardU {n : ℕ} (hn : 1 < n) : (unitsBelow n).card = n.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [unitsBelow, mem_filter, mem_Ico, mem_range]
  constructor
  · exact fun h => ⟨h.1.2, h.2.symm⟩
  · rintro ⟨ha, hc⟩
    have h0 : a ≠ 0 := by
      intro e
      subst a
      exact hn.ne' ((Nat.coprime_zero_left n).mp hc.symm)
    exact ⟨⟨by omega, ha⟩, hc.symm⟩

private lemma outerCard {q : ℕ} (hq : 3 ≤ q) :
    ((unitsBelow q).erase 1).card + 1 = q.totient := by
  have h : 1 ∈ unitsBelow q := mem_filter.mpr
    ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, Nat.coprime_one_left _⟩
  rw [card_erase_add_one h, cardU (by omega)]

private lemma outerMem {q a : ℕ} (ha : a ∈ (unitsBelow q).erase 1) :
    1 < a ∧ a < q ∧ a.Coprime q := by
  obtain ⟨ne, h⟩ := mem_erase.mp ha
  obtain ⟨h, hc⟩ := mem_filter.mp h
  exact ⟨lt_of_le_of_ne (mem_Ico.mp h).1 ne.symm, (mem_Ico.mp h).2, hc⟩


private def P (k : ℕ) : ℝ := ∏ p ∈ Nat.primesLE k, f p

private lemma pp (k : ℕ) : 0 < P k :=
  prod_pos fun _ hp => fp (Nat.mem_primesLE.mp hp).2

private lemma uniform {n k : ℕ} (hk : 65536 ≤ k) (hn : 0 < n)
    (hu : n < 2 ^ (8 * (k+1))) :
    (n : ℝ) * (1/2 * P k) ≤ n.totient := by
  rw [phi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (tailBound hk hn hu) (pp k).le).trans ?_
  unfold P
  rw [← prod_union (show Disjoint (n.primeFactors \ Nat.primesLE k) (Nat.primesLE k)
      from Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)]
  apply fewer
  · intro p hp
    by_cases he : p ∈ Nat.primesLE k
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp, he⟩)
  · intro p hp
    rcases mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
    · exact (Nat.mem_primesLE.mp h).2

-- q、a 和 a+bq 两两互素，将三个欧拉函数合并后应用统一下界。
private lemma pointwise {q a b k : ℕ} (hk : 65536 ≤ k)
    (hq : 3 ≤ q) (hu : q^2 < 16^(k+1))
    (ha : a ∈ (unitsBelow q).erase 1) (hb : b ∈ unitsBelow a) :
    (q : ℝ) * (1/2 * P k) / q.totient / a.totient ≤
      (Nat.totient (a + b*q) : ℝ) / ((a : ℝ) * (a + b*q : ℕ)) := by
  obtain ⟨ha1, haq, hac⟩ := outerMem ha
  obtain ⟨hb', hbc⟩ := mem_filter.mp hb
  have hba := (mem_Ico.mp hb').2
  have qa : q.Coprime (a + b*q) := (Nat.coprime_add_mul_right_right _ _ _).mpr hac.symm
  have aa : a.Coprime (a + b*q) := Nat.coprime_self_add_right.mpr (hbc.symm.mul_right hac)
  have ap : 0 < a := by omega
  have qp : 0 < q := by omega
  have hn : 0 < q*a*(a+b*q) := by positivity
  have bound : q*a*(a+b*q) < 2 ^ (8 * (k+1)) := calc
    q*a*(a+b*q) ≤ q^2 * q^2 := by
      apply Nat.mul_le_mul
      · nlinarith
      · nlinarith [Nat.mul_le_mul_right q (show b+1 ≤ q by omega)]
    _ < 16^(k+1) * 16^(k+1) := Nat.mul_lt_mul_of_lt_of_lt hu hu
    _ = 2 ^ (8 * (k+1)) := by rw [← sq, ← pow_mul, show 8 * (k+1) = 4 * ((k+1)*2) by ring, pow_mul 2]; rfl
  have h := uniform hk hn bound
  rw [Nat.totient_mul (qa.mul_left aa), Nat.totient_mul hac.symm] at h
  push_cast only [Nat.cast_mul] at h
  have aq := Nat.totient_pos.mpr ap
  have qq := Nat.totient_pos.mpr qp
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

private lemma upper {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 3 ≤ q) :
    E x q ≤ x / q * q.totient := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _a ∈ (unitsBelow q).erase 1, (1:ℝ) := by
      apply sum_le_sum
      intro a ha
      have ha1 := (outerMem ha).1
      have ap : 0 < a := by omega
      calc
        _ ≤ ∑ _b ∈ unitsBelow a, (1:ℝ)/a := by
          apply sum_le_sum
          intro b _
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le _) (by positivity)
        _ ≤ 1 := by
          rw [sum_const, nsmul_eq_mul, cardU ha1, ← mul_div_assoc, mul_one,
            div_le_iff₀ (by positivity), one_mul]
          exact_mod_cast Nat.totient_le a
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (show ((unitsBelow q).erase 1).card ≤ q.totient by
        have := outerCard hq
        omega)


-- 内层有 φ(a) 项，外层有 φ(q)-1 项，后者至少为 φ(q)/2。
private lemma lower {x : ℝ} (hx : 0 ≤ x) {q k : ℕ} (hk : 65536 ≤ k)
    (hq : 3 ≤ q) (hu : q^2 < 16^(k+1)) :
    x * P k / 4 ≤ E x q := by
  have qp : 0 < q := by omega
  have qt := Nat.totient_pos.mpr qp
  have pk := pp k
  let c := (q : ℝ) * (1/2 * P k) / q.totient
  have hc : 0 ≤ c := by unfold c; positivity
  have hcard : (q.totient : ℝ) / 2 ≤ ((unitsBelow q).erase 1).card := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h := outerCard hq
    obtain ⟨m, hm⟩ := Nat.totient_even (show 2 < q by omega)
    exact_mod_cast (show q.totient ≤ ((unitsBelow q).erase 1).card * 2 by omega)
  calc
    x * P k / 4 = x / q * ((q.totient : ℝ) / 2 * c) := by
      unfold c
      field_simp
      ring
    _ ≤ x / q * ∑ _a ∈ (unitsBelow q).erase 1, c := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
    _ ≤ E x q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro a ha
      have ha1 := (outerMem ha).1
      have atp := Nat.totient_pos.mpr (show 0 < a by omega)
      calc
        c = ∑ _b ∈ unitsBelow a, c / a.totient := by
          rw [sum_const, nsmul_eq_mul, cardU ha1]
          field_simp
        _ ≤ _ := sum_le_sum fun b hb => pointwise hk hq hu ha hb


theorem OMA.solution : type_of% @OMA.S_mo_378279_c2.main := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_nat_floor_atTop (α := ℝ)).eventually (eventually_ge_atTop (16^65536 : ℕ))]
    with x hx hx'
  let k := Nat.log 16 ⌊x⌋₊
  have hk : 65536 ≤ k := by
    have h := Nat.log_mono_right (b := 16) hx'
    rw [Nat.log_pow (by decide : 1 < 16)] at h
    exact h
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa)
  let s := Icc 3 (Nat.sqrt ⌊x⌋₊)
  have mem (r : ℕ) : r ∈ s ↔ 3 ≤ r ∧ (r : ℝ)^2 ≤ x := by
    rw [show s = Icc 3 (Nat.sqrt ⌊x⌋₊) from rfl, mem_Icc, Nat.le_sqrt, ← sq,
      Nat.le_floor_iff hx0, Nat.cast_pow]
  have hp : 3 ≤ primorial k := le_trans (by omega : 3 ≤ k) le_primorial_self
  have hm : primorial k ∈ s := by
    apply mem_Icc.mpr
    refine ⟨hp, Nat.le_sqrt.mpr ?_⟩
    calc
      _ ≤ 4^k * 4^k := Nat.mul_le_mul (primorial_le_four_pow k) (primorial_le_four_pow k)
      _ = 16^k := by rw [← mul_pow]; rfl
      _ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 16 (by omega)
  obtain ⟨q, hq, hmin⟩ := exists_min_image s (E x) ⟨_, hm⟩
  obtain ⟨hq3, hqx⟩ := (mem q).mp hq
  have hu : q^2 < 16^(k+1) := lt_of_le_of_lt
    (Nat.le_floor (by simpa using hqx)) (Nat.lt_pow_succ_log_self (by decide : 1 < 16) _)
  refine ⟨q, hq3, hqx, fun r hr he => hmin r ((mem r).mpr ⟨hr, he⟩),
    mul_pos (by linarith) (pp k), lower hx0 hk hq3 hu, ?_⟩
  refine (hmin _ hm).trans ((upper hx0 hp).trans ?_)
  rw [phi, primeFactors_primorial]
  change x / (primorial k : ℝ) * (primorial k * P k) ≤ x * P k
  have hp0 := primorial_pos k
  exact le_of_eq (by field_simp)

