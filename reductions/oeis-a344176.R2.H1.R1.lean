import OMAReductions.R_oeis_a344176_R2

-- Reduction oeis-a344176.R2.H1.R1 of step oeis-a344176.R2.H1
-- Credit: @PythonProgrammer77

/-!
# Odd candidates in the alternating Yellowstone sequence

At a first odd multiple of p consider a prime r shared with the odd anchor.
The transitions counted below start at odd multiples of r and end at an
odd term at least p. A missing candidate y below p divisible by r forces
an additional odd prime in the intervening term. A family of k transitions
with pairwise disjoint odd prime factors in those intervening terms gives
y ≥ r·3^k. This removes all reference to y from the two remaining questions.
For p ≤ 3r no hypothesis is needed. For p ≤ 9r only the second is needed.

Source: https://oeis.org/A344176
-/

namespace OMA.R_oeis_a344176_R2_H1_R1

open Finset OMA.S_oeis_a344176


lemma odd_divisor {r x : ℕ} (hr : r.Prime) (hd : r ∣ x) (ho : x % 2 = 1) :
    Odd r := by
  apply hr.odd_of_ne_two
  intro he
  rw [he] at hd
  have := Nat.mod_eq_zero_of_dvd hd
  omega

/-- If r is shared with the odd anchor and p divides the current value,
the least power of r strictly above p has already appeared. It too
follows an odd anchor divisible by r. -/
lemma power_position {A : ℕ → ℕ} (ha : IsSeq A) {n p r : ℕ}
    (hn : 4 ≤ n) (ho : A n % 2 = 1) (hp : p.Prime) (hl : 5 ≤ p)
    (hd : p ∣ A n) (hr : r.Prime) (hrp : r < p)
    (hrn : r ∣ A n) (hra : r ∣ A (n-2)) :
    ∃ i, 4 ≤ i ∧ i < n ∧ A i = r ^ (Nat.log r p + 1) ∧
      p < A i ∧ A i % 2 = 1 ∧ r ∣ A (i-2) := by
  let m := Nat.log r p
  let x := r ^ (m+1)
  have hxp : p < x := Nat.lt_pow_succ_log_self hr.one_lt p
  have hpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hrp.ne'
  have hpow : r ^ m < p := by
    refine lt_of_le_of_ne (Nat.pow_log_le_self r hp.ne_zero) ?_
    intro e
    exact hp.ne_one (hpr.eq_one_of_dvd (hp.dvd_of_dvd_pow (dvd_of_eq e.symm)))
  have hxn : x < A n := by
    have hle := Nat.le_of_dvd (show 0 < A n by omega) (hpr.mul_dvd_of_dvd_of_dvd hd hrn)
    exact lt_of_lt_of_le (by unfold x; rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right hpow hr.pos) hle
  have hxodd : x % 2 = 1 := Nat.odd_iff.mp ((odd_divisor hr hrn ho).pow)
  have hdv : r ∣ x := dvd_pow_self r (by omega : m+1 ≠ 0)
  have hprev : ∃ i, 1 ≤ i ∧ i < n ∧ A i = x := by
    by_contra! h
    have hmin := ha.2.2.2 n hn
    apply hxn.not_ge
    apply hmin.2
    refine ⟨h, ?_, (hmin.1.2.2.1.of_dvd_left hrn).pow_left _, ?_⟩
    · exact hr.one_lt.trans_le (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ (show 0 < x by omega)) (Nat.dvd_gcd hdv hra))
    · rw [hxodd.trans ho.symm]
      exact hmin.1.2.2.2
  obtain ⟨i, hi, hin, he⟩ := hprev
  have hi4 : 4 ≤ i := by
    by_contra! h
    have hsmall : A i = i := by
      interval_cases i <;> simp [ha.1, ha.2.1, ha.2.2.1]
    omega
  refine ⟨i, hi4, hin, he, he.symm ▸ hxp, he.symm ▸ hxodd, ?_⟩
  have hg := (ha.2.2.2 i hi4).1.2.1
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hqr := (Nat.prime_dvd_prime_iff_eq hq hr).mp
    (hq.dvd_of_dvd_pow (show q ∣ r ^ (m+1) by change q ∣ x; rw [← he]; exact hqg.trans (Nat.gcd_dvd_left _ _)))
  exact hqr ▸ hqg.trans (Nat.gcd_dvd_right _ _)

/-- An absent y divisible by r forces an additional prime factor at each
transition from an odd multiple of r to an odd value at least p. -/
lemma forces_factor {A : ℕ → ℕ} (ha : IsSeq A) {n p r y i : ℕ}
    (hr : Nat.Prime r) (hy : y % 2 = 1) (hlt : y < p) (hyr : r ∣ y)
    (hm : ∀ j, 1 ≤ j → j < n → A j ≠ y)
    (hi : 4 ≤ i) (hin : i ≤ n) (ho : A i % 2 = 1) (hle : p ≤ A i)
    (ha' : r ∣ A (i-2)) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ≠ r ∧ q ∣ y ∧ q ∣ A (i-1) := by
  have hc : ¬ Nat.Coprime y (A (i-1)) := by
    intro hc
    have least := ha.2.2.2 i hi
    apply (hlt.trans_le hle).not_ge
    apply least.2
    refine ⟨fun j hj hji => hm j hj (by omega), ?_, hc, ?_⟩
    · exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
        (Nat.dvd_gcd hyr ha'))
    · rw [hy.trans ho.symm]
      exact least.1.2.2.2
  obtain ⟨q, hq, hqy, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hqodd := Nat.odd_iff.mp (odd_divisor hq hqy hy)
  have hq1 := hq.one_lt
  refine ⟨q, hq, by omega, ?_, hqy, hqb⟩
  have h5 : 5 ≤ i := by
    by_contra! h
    have e : i = 4 := by omega
    subst i
    have ht := (ha.2.2.2 4 le_rfl).1.2.2.2
    rw [show 4 - 1 = (3 : ℕ) by decide, ha.2.2.1, ho] at ht
    exact ht rfl
  have hcop := (ha.2.2.2 (i-1) (by omega)).1.2.2.1
  rw [show i-1-1 = i-2 by omega] at hcop
  intro e
  subst q
  exact hr.ne_one ((hcop.of_dvd_left hqb).eq_one_of_dvd ha')

/-- A family of distinct blockers gives a multiplicative lower bound. -/
lemma blockers_bound {A : ℕ → ℕ} (ha : IsSeq A) {n p r y : ℕ}
    (hr : Nat.Prime r) (hy : y % 2 = 1) (hlt : y < p) (hyr : r ∣ y)
    (hm : ∀ j, 1 ≤ j → j < n → A j ≠ y)
    (T : Finset ℕ)
    (ht : ∀ i ∈ T, 4 ≤ i ∧ i ≤ n ∧ A i % 2 = 1 ∧ p ≤ A i ∧ r ∣ A (i-2))
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ q : ℕ, q.Prime → 3 ≤ q →
      q ∣ A (i-1) → ¬q ∣ A (j-1)) : r * 3 ^ T.card ≤ y := by
  have hex (i : ℕ) (h : i ∈ T) :
      ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ q ≠ r ∧ q ∣ y ∧ q ∣ A (i-1) := by
    obtain ⟨hi, hin, ho, hle, hd⟩ := ht i h
    exact forces_factor ha hr hy hlt hyr hm hi hin ho hle hd
  choose! f hf using hex
  have hinj : Set.InjOn f T := by
    intro i hi j hj e
    obtain ⟨h₁, h₂, _, _, h₃⟩ := hf i hi
    by_contra hne
    exact hsep i hi j hj hne _ h₁ h₂ h₃ (e.symm ▸ (hf j hj).2.2.2.2)
  have hout : r ∉ T.image f := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    exact (hf i hi).2.2.1 he
  have hy0 : 0 < y := by omega
  have hsub : insert r (T.image f) ⊆ y.primeFactors := by
    intro q h
    rcases mem_insert.mp h with e | h
    · exact e.symm ▸ hr.mem_primeFactors hyr hy0.ne'
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact (hf i hi).1.mem_primeFactors (hf i hi).2.2.2.1 hy0.ne'
  have hd := (prod_dvd_prod_of_subset _ _ (fun q => q) hsub).trans
    (Nat.prod_primeFactors_dvd y)
  rw [prod_insert hout, prod_image hinj] at hd
  have hprod : 3 ^ T.card ≤ ∏ i ∈ T, f i := by
    simpa only [prod_const] using (prod_le_prod' (s := T) fun i hi => (hf i hi).2.1)
  exact (Nat.mul_le_mul_left r hprod).trans (Nat.le_of_dvd hy0 hd)

/-- A count of large transitions above the two-transition regime. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, IsSeq A → ∀ n p r : ℕ, 4 ≤ n → A n % 2 = 1 →
    p.Prime → 5 ≤ p → p ∣ A n →
    (∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬p ∣ A i) →
    r.Prime → r ∣ A n → r ∣ A (n-2) → r * 9 < p →
    let U := (Icc 4 n).filter (fun i => A i % 2 = 1 ∧ p ≤ A i ∧ r ∣ A (i-2))
    ∃ k : ℕ, p ≤ r * 3 ^ k ∧ k * (k-1) ≤ U.card

/-- Among at least k(k−1) large transitions one can select k whose
intervening even entries share no odd prime in pairs. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, IsSeq A → ∀ n p r : ℕ, 4 ≤ n → A n % 2 = 1 →
    p.Prime → 5 ≤ p → p ∣ A n →
    (∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬p ∣ A i) →
    r.Prime → r ∣ A n → r ∣ A (n-2) → r * 3 < p →
    let U := (Icc 4 n).filter (fun i => A i % 2 = 1 ∧ p ≤ A i ∧ r ∣ A (i-2))
    ∀ k : ℕ, k * (k-1) ≤ U.card → p > r * 3 ^ (k-1) →
      ∃ T ⊆ U, k ≤ T.card ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ q : ℕ, q.Prime → 3 ≤ q →
          q ∣ A (i-1) → ¬q ∣ A (j-1)

theorem main : H1 → H2 → OMA.R_oeis_a344176_R2.H1 := by
  intro h₁ h₂ A ha n p hn ho hp hl hd hfresh y hy hlt hg _
  by_contra! hm
  obtain ⟨r, hr, hr'⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hyr := hr'.trans (Nat.gcd_dvd_left _ _)
  have hrg := hr'.trans (Nat.gcd_dvd_right _ _)
  have hrn := hrg.trans (Nat.gcd_dvd_left _ _)
  have hra := hrg.trans (Nat.gcd_dvd_right _ _)
  have hrp := lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < y) hyr) hlt
  have hnp : p ≤ A n := Nat.le_of_dvd (by omega) hd
  have hsmall : r * 3 < p := by
    have h := blockers_bound ha hr hy hlt hyr hm {n}
      (by intro i hi; rw [mem_singleton] at hi; subst i; exact ⟨hn, le_rfl, ho, hnp, hra⟩)
      (by intro i hi j hj hne; simp only [mem_singleton] at hi hj; exact (hne (hi.trans hj.symm)).elim)
    simpa using h.trans_lt hlt
  obtain ⟨j, hj, hjn, _, hjp, hjo, hjr⟩ :=
    power_position ha hn ho hp hl hd hr hrp hrn hra
  let U := (Icc 4 n).filter (fun i => A i % 2 = 1 ∧ p ≤ A i ∧ r ∣ A (i-2))
  have hnu : n ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, le_rfl⟩, ho, hnp, hra⟩
  have hju : j ∈ U.erase n := mem_erase.mpr ⟨hjn.ne,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hj, hjn.le⟩, hjo, hjp.le, hjr⟩⟩
  have hcount : ∃ k : ℕ, p ≤ r * 3 ^ k ∧ k * (k-1) ≤ U.card := by
    by_cases hlarge : r * 9 < p
    · exact h₁ A ha n p r hn ho hp hl hd hfresh hr hrn hra hlarge
    · have h₃ := card_erase_add_one hju
      have h₄ := card_erase_add_one hnu
      exact ⟨2, by norm_num; omega, by norm_num; omega⟩
  obtain ⟨m, hm', hc⟩ := hcount
  have hex : ∃ k : ℕ, p ≤ r * 3 ^ k := ⟨m, hm'⟩
  let k := Nat.find hex
  have hk : p ≤ r * 3 ^ k := Nat.find_spec hex
  have hkm : k ≤ m := Nat.find_min' hex hm'
  have hk' : k * (k-1) ≤ U.card := (Nat.mul_le_mul hkm (Nat.sub_le_sub_right hkm 1)).trans hc
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, pow_zero, mul_one] at hk
    omega
  have hlt' : r * 3 ^ (k-1) < p :=
    lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))
  obtain ⟨T, hs, ht, hsep⟩ := h₂ A ha n p r hn ho hp hl hd hfresh hr hrn hra hsmall k hk' hlt'
  have hmem (i) (hi : i ∈ T) : 4 ≤ i ∧ i ≤ n ∧ A i % 2 = 1 ∧ p ≤ A i ∧ r ∣ A (i-2) := by
    obtain ⟨hi', hrest⟩ := mem_filter.mp (hs hi)
    exact ⟨(mem_Icc.mp hi').1, (mem_Icc.mp hi').2, hrest⟩
  have hy' := blockers_bound ha hr hy hlt hyr hm T hmem hsep
  exact hlt.not_ge (hk.trans ((Nat.mul_le_mul_left r (pow_right_mono₀
    (by decide : 1 ≤ (3 : ℕ)) ht)).trans hy'))

end OMA.R_oeis_a344176_R2_H1_R1
