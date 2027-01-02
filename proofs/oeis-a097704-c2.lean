import OMAStatements.S_oeis_a097704_c2

open Finset OMA.S_oeis_a097704_c2

private lemma avoids_eleven (n : ℕ) (hn : 5 ≤ n) (hd : 5 ∣ n) :
    ¬ 11 ∣ (bernoulli (2*n)).num.natAbs := by
  have hp : Nat.Prime 11 := by decide
  let s := (range (2*n+2)).filter fun q => Nat.Prime q ∧ q - 1 ∣ 2*n
  have hm : 11 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by omega⟩
  let f := fun q : ℕ => (1 : ℚ) / q
  let r := ∑ q ∈ s.erase 11, f q
  have hc : r.den.Coprime 11 := by
    apply Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den (s.erase 11) f)
    refine Nat.Coprime.prod_left fun q hq => ?_
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    have hq' := (mem_filter.mp hq).2.1
    simpa [f, hq'.ne_zero] using (Nat.coprime_primes hq' hp).mpr hne
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen n
  change (z : ℚ) = bernoulli (2*n) + ∑ q ∈ s, f q at hz
  rw [← add_sum_erase s f hm] at hz
  have he : (z : ℚ) - r - bernoulli (2*n) = (1 : ℚ)/11 := by
    rw [hz]
    change _ + (f 11 + r) - r - _ = _
    simp [f]
    ring
  have hzr : ((z : ℚ) - r).den.Coprime 11 :=
    Nat.Coprime.of_dvd_left (Rat.sub_den_dvd _ _) (by simpa using hc)
  have h := Rat.sub_den_dvd ((z : ℚ) - r) (bernoulli (2*n))
  rw [he, show ((1 : ℚ)/11).den = 11 by decide +kernel] at h
  have hd' := hzr.symm.dvd_of_dvd_mul_left h
  exact hp.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left hd' (bernoulli (2*n)).reduced.symm)

private lemma splitProd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b)
    (f : ℕ → ℕ → ℕ) :
    (a*b).factorization.prod f = a.factorization.prod f * b.factorization.prod f := by
  rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index_of_disjoint hc.disjoint_primeFactors]

private lemma constProd (f : ℕ → ℕ → ℕ) :
    (Nat.factorization 65340).prod f = f 2 2 * f 3 3 * f 5 1 * f 11 2 := by
  have aux (p e : ℕ) (hp : p.Prime) (he : e ≠ 0) :
      (p^e).factorization.prod f = f p e := by
    rw [hp.factorization_pow]
    simp [Finsupp.prod, Finsupp.support_single p he]
  rw [show 65340 = 2^2 * 3^3 * 5^1 * 11^2 by decide,
    splitProd (by decide) (by decide) (by decide),
    splitProd (by decide) (by decide) (by decide),
    splitProd (by decide) (by decide) (by decide),
    aux 2 2 (by decide) (by decide), aux 3 3 (by decide) (by decide),
    aux 5 1 (by decide) (by decide), aux 11 2 (by decide) (by decide)]

private lemma unequal (t : ℕ) (ht : Squarefree t) (hc : Nat.Coprime 330 t) :
    sigma (65340*t) ≠ 2 * usigma (65340*t) := by
  have hct : Nat.Coprime 65340 t :=
    Nat.Coprime.of_dvd_left (show 65340 ∣ 330^3 by decide) (hc.pow_left 3)
  have hs : sigma t = usigma t := by
    unfold sigma usigma
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree ht hpr hd]
    simp [sum_range_succ]
  have hu : 0 < usigma t := by
    unfold usigma Finsupp.prod
    apply Finset.prod_pos
    intro p _
    exact Nat.add_pos_left (by decide) _
  unfold sigma usigma at *
  rw [splitProd (by decide) ht.ne_zero hct, splitProd (by decide) ht.ne_zero hct,
    constProd, constProd, hs]
  norm_num [sum_range_succ]
  omega

private def idx (t : ℕ) := 605*t/2

private lemma exception (t : ℕ) (hc : Nat.Coprime 330 t) (hs : Squarefree t) :
    InA097704 (idx t) ∧ ¬ SatisfiesBernoulliCondition (idx t) := by
  have h2 := (Nat.prime_two.coprime_iff_not_dvd).mp
    (Nat.Coprime.of_dvd_left (show 2 ∣ 330 by decide) hc)
  have h3 := (Nat.prime_three.coprime_iff_not_dvd).mp
    (Nat.Coprime.of_dvd_left (show 3 ∣ 330 by decide) hc)
  have he : 2 * idx t + 1 = 605*t := by unfold idx; omega
  constructor
  · constructor
    · unfold InA097703
      rw [show 216 * idx t + 108 = 65340*t by omega]
      exact unequal t hs hc
    · omega
  · unfold SatisfiesBernoulliCondition
    apply not_not.mpr
    rw [show 4 * idx t + 2 = 2 * (605*t) by omega, he]
    have h11 := (show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr
      (avoids_eleven (605*t) (by omega) (by omega))
    rw [show 605*t = 11^2 * (5*t) by ring] at *
    rw [(h11.pow_left 2).gcd_mul_left_cancel]
    apply Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
    exact (Nat.squarefree_mul (Nat.Coprime.of_dvd_left (show 5 ∣ 330 by decide) hc)).mpr
      ⟨(show Nat.Prime 5 by decide).prime.squarefree, hs⟩

private lemma coprimeCount (n : ℕ) :
    #((range (330*n)).filter (Nat.Coprime 330)) = 80*n := by
  have ht : Nat.totient 330 = 80 := by
    rw [show 330 = 2*3*5*11 by decide, Nat.totient_mul (by decide),
      Nat.totient_mul (by decide), Nat.totient_mul (by decide)]
    decide
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.Ico_zero_eq_range,
      ← Ico_union_Ico_eq_Ico (Nat.zero_le (330*n)) (by omega : 330*n ≤ 330*n+330),
      filter_union, card_union_of_disjoint, Nat.Ico_zero_eq_range, ih,
      Nat.filter_coprime_Ico_eq_totient, ht, Nat.mul_succ]
    apply disjoint_filter_filter
    exact Ico_disjoint_Ico_consecutive _ _ _

-- 用相邻整数商之差控制平方倍数个数。
private lemma tailBound (N b : ℕ) (hb : 7 ≤ b) :
    (∑ p ∈ Ico 7 b, N / (p*p)) + N/(b-1) ≤ N/6 := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have h : N/(b*b) * (b-1) ≤ N/b := by
      rw [← Nat.div_div_eq_div_mul]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le b 1)).trans (Nat.div_mul_le_self _ _)
    have h' : N/(b*b) + N/b ≤ N/(b-1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < b-1)).mpr
      rw [add_mul]
      calc
        _ ≤ N/b + N/b*(b-1) := Nat.add_le_add_right h _
        _ = N/b*b := by rw [← mul_one_add, Nat.add_sub_of_le (by omega : 1 ≤ b)]
        _ ≤ N := Nat.div_mul_le_self _ _
    rw [sum_Ico_succ_top hb, Nat.add_sub_cancel]
    omega


private lemma many (n : ℕ) :
    25*n ≤ #(((range (330*n)).filter (Nat.Coprime 330)).filter Squarefree) := by
  let N := 330*n
  let s := (range N).filter (Nat.Coprime 330)
  let mult := fun p : ℕ => (range N.succ).filter fun t => t ≠ 0 ∧ p*p ∣ t
  have hsub : s.filter (fun t => ¬ Squarefree t) ⊆ (Ico 7 (N+7)).biUnion mult := by
    intro t ht
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    obtain ⟨hr, hc⟩ := mem_filter.mp ht
    have htN := mem_range.mp hr
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact (by decide : ¬ Nat.Coprime 330 0) hc
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hd⟩ := hs
    have hpt := dvd_trans (dvd_mul_right p p) hd
    have hpn := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hpt
    have h7 : 7 ≤ p := by
      by_contra! h
      have hd' : p ∣ 330 := by interval_cases p <;> first | decide | norm_num at hp
      exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd' hc) hpt
    exact mem_biUnion.mpr ⟨p, mem_Ico.mpr ⟨h7, by omega⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), ht0, hd⟩⟩
  have hb : #(s.filter fun t => ¬ Squarefree t) ≤ N/6 := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    simp only [mult, Nat.card_multiples']
    exact (Nat.le_add_right _ _).trans (tailBound N (N+7) (by omega))
  have ha := card_filter_add_card_filter_not (s := s) Squarefree
  have he : #s = 80*n := coprimeCount n
  change 25*n ≤ #(s.filter Squarefree)
  unfold N at hb
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a097704_c2.main) := by
  intro h
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (h 5000 (by decide))
  let n := B+1
  let N := 100000*n
  let s := ((range (330*n)).filter (Nat.Coprime 330)).filter Squarefree
  let A := {k : ℕ | k < N ∧ InA097704 k}
  let E := {k : ℕ | k < N ∧ InA097704 k ∧ ¬ SatisfiesBernoulliCondition k}
  have ha : A ⊆ ↑(range N) := fun _ hk => mem_range.mpr hk.1
  have he : E ⊆ A := fun _ hk => ⟨hk.1, hk.2.1⟩
  have hf := (range N).finite_toSet.subset ha
  have hupper : A.ncard ≤ N := by
    simpa using Set.ncard_le_ncard ha (range N).finite_toSet
  have hsub : ↑(s.image idx) ⊆ E := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    obtain ⟨ht, hc⟩ := mem_filter.mp ht
    have htn := mem_range.mp ht
    exact ⟨by unfold idx N; omega, exception t hc hs⟩
  have hi : Function.Injective idx := by
    intro x y hxy
    unfold idx at hxy
    omega
  have hl := Set.ncard_le_ncard hsub (hf.subset he)
  rw [Set.ncard_coe_finset, card_image_of_injective _ hi] at hl
  have hlo : 25*n ≤ E.ncard := (many n).trans hl
  have hm : 5000 * E.ncard ≤ A.ncard := hB N (by unfold N n; omega)
  unfold N at hupper
  have hn : 0 < n := Nat.succ_pos _
  omega
