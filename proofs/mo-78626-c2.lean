import OMAStatements.S_mo_78626_c2

open Finset OMA.S_mo_78626_c2

private theorem same_multiple {x z p : ℕ} (hx : p ∣ x) (hz : p ∣ z)
    (h₁ : x < z + p) (h₂ : z < x + p) : x = z := by
  rcases lt_trichotomy x z with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hz hx)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hx hz)
    omega

private theorem distinct_witnesses {n k y : ℕ} (hkn : k ≤ n) (hky : k ≤ y) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(largeOffsets n k y) ∧
      ∀ i ∈ largeOffsets n k y, (f i).Prime ∧ y < f i ∧ f i ∣ n - i := by
  have hex : ∀ i ∈ largeOffsets n k y, ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ n - i := by
    intro i hi
    obtain ⟨p, hp, hy⟩ := (mem_filter.mp hi).2
    exact ⟨p, Nat.prime_of_mem_primeFactors hp, hy, Nat.dvd_of_mem_primeFactors hp⟩
  choose! f hf using hex
  refine ⟨f, ?_, hf⟩
  intro i hi j hj he
  have hi' := mem_range.mp (mem_filter.mp hi).1
  have hj' := mem_range.mp (mem_filter.mp hj).1
  obtain ⟨_, hbig, hd⟩ := hf i hi
  rw [he] at hd hbig
  have := same_multiple hd (hf j hj).2.2 (by omega) (by omega)
  omega

private theorem choose_dvd_block {n k : ℕ} :
    n.choose k ∣ ∏ i ∈ range k, (n - i) := by
  rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  exact dvd_mul_left _ _

/-- 一个小素数的倍数若离整个邻区都不足一个周期，则它不能整除邻区的乘积。 -/
private theorem excluded {a b n k y p : ℕ} (hkn : k ≤ n)
    (hadj : b = n - k ∨ a = n + 1) (hp : p ∈ closeHits a b n k y) :
    ¬p ∣ n.choose k := by
  obtain ⟨hpy, x, hx, hd, h₁, h₂⟩ := mem_filter.mp hp
  obtain ⟨hax, hxb⟩ := mem_Icc.mp hx
  have hprime := Nat.prime_of_mem_primesLE hpy
  intro h
  obtain ⟨i, hi, hdi⟩ := (hprime.prime.dvd_finsetProd_iff (fun i => n - i)).mp
    (h.trans choose_dvd_block)
  have hik := mem_range.mp hi
  have := same_multiple hd hdi (by omega) (by omega)
  omega

/-- 所有大素数幂都由含有大素因子的那些项提供。 -/
private theorem large_power {n k y p e : ℕ} (hkn : k ≤ n) (hp : p.Prime)
    (hy : y < p) (hd : p ^ e ∣ n.choose k) :
    p ^ e ∣ ∏ i ∈ largeOffsets n k y, (n - i) := by
  let P := fun i : ℕ => ∃ q ∈ (n - i).primeFactors, y < q
  have hc : p.Coprime (∏ i ∈ (range k).filter (fun i => ¬ P i), (n - i)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    obtain ⟨hik, hnot⟩ := mem_filter.mp hi
    have := mem_range.mp hik
    exact hp.coprime_iff_not_dvd.mpr fun h =>
      hnot ⟨p, hp.mem_primeFactors h (by omega), hy⟩
  apply (hc.pow_left e).dvd_of_dvd_mul_right
  change p ^ e ∣ (∏ i ∈ (range k).filter P, (n - i)) * _
  rw [prod_filter_mul_prod_filter_not]
  exact hd.trans choose_dvd_block

/-- 将二项式系数的素数幂分给尚可用的小素数和有大素因子的邻数。 -/
private theorem count_bound {a b n k y : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hadj : b = n - k ∨ a = n + 1) :
    Nat.clog n (n.choose k) + (closeHits a b n k y).card ≤
      (Nat.primesLE y).card + (largeOffsets n k y).card := by
  let S := Nat.primesLE y \ closeHits a b n k y
  let G := largeOffsets n k y
  let u := fun p : ℕ => p ^ (n.choose k).factorization p
  have hn : 0 < n := hk.trans_le hkn
  have hs : ∀ p ∈ S, 0 < u p := by
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).pos _
  have hg : ∀ i ∈ G, 0 < n - i := by
    intro i hi
    exact Nat.sub_pos_of_lt ((mem_range.mp (mem_filter.mp hi).1).trans_le hkn)
  have hdiv : n.choose k ∣ (∏ p ∈ S, u p) * ∏ i ∈ G, (n - i) := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hd
    by_cases hpy : y < p
    · exact dvd_mul_of_dvd_right (large_power hkn hp hpy hd) _
    by_cases he : e = 0
    · simp [he]
    have hm : p ∈ S := by
      refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_of_not_gt hpy, hp⟩, ?_⟩
      intro h
      exact excluded hkn hadj h ((dvd_pow_self p he).trans hd)
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hkn).ne').mp hd
    exact dvd_mul_of_dvd_left ((pow_dvd_pow p hle).trans (dvd_prod_of_mem u hm)) _
  have hbound : n.choose k ≤ n ^ (S.card + G.card) := by
    calc
      _ ≤ (∏ p ∈ S, u p) * ∏ i ∈ G, (n - i) :=
        Nat.le_of_dvd (Nat.mul_pos (prod_pos hs) (prod_pos hg)) hdiv
      _ ≤ (∏ _p ∈ S, n) * ∏ _i ∈ G, n :=
        Nat.mul_le_mul (prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hn)
          (prod_le_prod' fun i _ => Nat.sub_le n i)
      _ = _ := by rw [prod_const, prod_const, pow_add]
  have hh : closeHits a b n k y ⊆ Nat.primesLE y := filter_subset _ _
  have hcard : S.card + (closeHits a b n k y).card = (Nat.primesLE y).card :=
    card_sdiff_add_card_eq_card hh
  have hc := Nat.clog_le_of_le_pow hbound
  change Nat.clog n (n.choose k) + _ ≤ _ + G.card
  omega

theorem OMA.solution : type_of% @OMA.S_mo_78626_c2.main := by
  intro a b n k y ha hab hk hkn hadj
  have bound := count_bound (y := y) hk hkn hadj
  refine ⟨bound, ?_, distinct_witnesses hkn⟩
  have sub : smallHits a b y ⊆ closeHits a b n k y ∪ Nat.primesLE (k + b - a) := by
    intro p hp
    obtain ⟨hpy, x, hx, hd⟩ := mem_filter.mp hp
    obtain ⟨hax, hxb⟩ := mem_Icc.mp hx
    by_cases h : p ≤ k + b - a
    · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hpy⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hpy, x, hx, hd, by omega, by omega⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega
