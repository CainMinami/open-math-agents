import OMAStatements.S_oeis_a328960

/-!
Both conditions are determined by three part-multiplicity patterns: four distinct
types, three distinct types with a repeated type, or two repeated types.
The counting side uses bounded count vectors for submultisets. The partition
side uses two crossed splits of the multiset and excludes the smaller patterns
by considering the support of each block.

Source: https://oeis.org/A328960
-/

namespace OMA.A328960

open OMA.S_oeis_a328960 Finset Multiset

/-- The three multiplicity patterns that admit incomparable multiset partitions. -/
def Good (m : Multiset ℕ) : Prop :=
  4 ≤ m.toFinset.card ∨
    (3 ≤ m.toFinset.card ∧ ∃ a, 2 ≤ m.count a) ∨
    ∃ a b, a ≠ b ∧ 2 ≤ m.count a ∧ 2 ≤ m.count b

theorem repeated_iff (m : Multiset ℕ) :
    (∃ a, 2 ≤ m.count a) ↔ m.toFinset.card < m.card := by
  simp [(toFinset_card_le m).lt_iff_ne, toFinset_card_eq_card_iff_nodup, nodup_iff_count_le_one,
    Nat.lt_iff_add_one_le]

private theorem distinct_submultisets (m : Multiset ℕ) :
    m.powerset.toFinset.card = ∏ i ∈ m.toFinset, (m.count i + 1) := by
  rw [← card_Iic]
  congr 1
  ext
  simp

private theorem prod_ge (s : Finset ℕ) (e : ℕ → ℕ) :
    2 ^ s.card * (2 + ∑ a ∈ s, e a) ≤ 2 * ∏ a ∈ s, (2 + e a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha, prod_insert ha, sum_insert ha, pow_succ]
    nlinarith [Nat.mul_le_mul_left (2 + e a) ih, Nat.zero_le (2 ^ s.card * e a * ∑ b ∈ s, e b)]

private theorem power_bounds (d : ℕ) (hd : 4 ≤ d) :
    d * d + 3 ≤ 2 ^ d + d ∧ 2 * d ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    constructor <;> nlinarith

private theorem count_bound (m : Multiset ℕ) :
    2 ^ m.toFinset.card * (2 + (m.card - m.toFinset.card)) ≤ 2 * m.powerset.toFinset.card := by
  have h : ∀ i ∈ m.toFinset, 1 ≤ m.count i := fun i hi => count_pos.2 (mem_toFinset.1 hi)
  have := prod_ge m.toFinset (m.count · - 1)
  rw [sum_tsub_distrib _ h, toFinset_sum_count_eq, ← card_eq_sum_ones] at this
  rwa [distinct_submultisets, prod_congr rfl fun i hi =>
    show m.count i + 1 = 2 + (m.count i - 1) by have := h i hi; omega]

theorem many_iff_good {m : Multiset ℕ} (hm : m ≠ 0) : ManySub m ↔ Good m := by
  have hdpos : 0 < m.toFinset.card := card_pos.2 (by simpa using hm)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (toFinset_card_le m)
  have hh := count_bound m
  rw [hk, add_tsub_cancel_left] at hh
  unfold ManySub
  by_cases h4 : 4 ≤ m.toFinset.card
  · refine iff_of_true ?_ (.inl h4)
    obtain ⟨hp, hp'⟩ := power_bounds _ h4
    have := Nat.mul_le_mul_left k hp'
    rw [hk]
    zify at *
    nlinarith
  by_cases h3 : m.toFinset.card = 3
  · have hG : Good m ↔ 3 < m.card := by
      rw [← h3, ← repeated_iff]
      exact ⟨fun h => h.elim (by omega) (·.elim (·.2) fun ⟨a, _, _, h, _⟩ => ⟨a, h⟩),
        fun h => .inr (.inl ⟨h3.ge, h⟩)⟩
    rw [hG]
    rcases k.eq_zero_or_pos with hk0 | hk0
    · have hnd : m.Nodup := toFinset_card_eq_card_iff_nodup.1 (by omega)
      rw [toFinset_card_of_nodup (nodup_powerset.2 hnd), Multiset.card_powerset, hk, h3, hk0]
      norm_num
    · norm_num [h3] at hh
      rw [hk, h3]
      push_cast
      omega
  have hsum := toFinset_sum_count_eq m
  have mem2 (u) (hu : 2 ≤ m.count u) : u ∈ m.toFinset := mem_toFinset.2 (count_pos.1 (by omega))
  by_cases h2 : m.toFinset.card = 2
  · obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.1 h2
    rw [hs, Finset.sum_pair hab] at hsum
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le'
      (count_pos.2 (mem_toFinset.1 (by simp [hs] : a ∈ m.toFinset)))
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le'
      (count_pos.2 (mem_toFinset.1 (by simp [hs] : b ∈ m.toFinset)))
    have hG : Good m ↔ 0 < x * y := by
      rw [CanonicallyOrderedAdd.mul_pos]
      refine ⟨?_, fun h => .inr (.inr ⟨a, b, hab, by omega, by omega⟩)⟩
      rintro (h | ⟨h, _⟩ | ⟨u, v, huv, hu, hv⟩)
      · omega
      · omega
      · have hum := mem2 u hu
        have hvm := mem2 v hv
        simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hum hvm
        rcases hum with rfl|rfl <;> rcases hvm with rfl|rfl <;> omega
    rw [hG, distinct_submultisets, h2, hs, Finset.prod_pair hab, ← hsum, hx, hy]
    zify
    constructor <;> intro <;> linarith
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show m.toFinset.card = 1 by omega)
    rw [ha, Finset.sum_singleton] at hsum
    refine iff_of_false ?_ ?_
    · rw [distinct_submultisets, ha, Finset.prod_singleton, hsum, Finset.card_singleton]
      omega
    rintro (h | ⟨h, _⟩ | ⟨u, v, huv, hu, hv⟩)
    · omega
    · omega
    · have := one_lt_card.2 ⟨u, mem2 u hu, v, mem2 v hv, huv⟩
      omega

/-- Four count witnesses are enough to certify the two crossed partitions. -/
private theorem two_splits {m A C : Multiset ℕ} (hA : A ≤ m) (hC : C ≤ m) (i j k l : ℕ)
    (hi : C.count i < A.count i) (hj : m.count j < A.count j + C.count j)
    (hk : A.count k + C.count k < m.count k) (hl : A.count l < C.count l) :
    HasIncomparablePair m := by
  have := count_le_of_le i hA
  have := count_le_of_le j hA
  have := count_le_of_le j hC
  have := count_le_of_le l hC
  have nle {x y : Multiset ℕ} (i) (h : y.count i < x.count i) : ¬ x ≤ y :=
    fun H => h.not_ge (count_le_of_le i H)
  have h : ∀ x ∈ ({A, m - A} : Multiset _), ∀ y ∈ ({C, m - C} : Multiset _),
      ¬x ≤ y ∧ ¬y ≤ x := by
    simp only [Multiset.insert_eq_cons, Multiset.forall_mem_cons, Multiset.mem_singleton, forall_eq]
    refine ⟨⟨⟨nle i hi, nle l hl⟩, nle j ?_, nle k ?_⟩, ⟨nle k ?_, nle j ?_⟩, nle l ?_, nle i ?_⟩ <;>
      simp only [count_sub] <;> omega
  exact ⟨_, _, ⟨fun x hx h0 => (h x hx C (mem_cons_self _ _)).1 (h0 ▸ zero_le _), by simp [hA]⟩,
    ⟨fun y hy h0 => (h A (mem_cons_self _ _) y hy).2 (h0 ▸ zero_le _), by simp [hC]⟩, h⟩

private theorem split_pair {m : Multiset ℕ} {a b c : ℕ} (hab : a ≠ b) (ha : 2 ≤ m.count a)
    (hb : b ∈ m) (h : ({a, b} : Multiset ℕ).count c + (m.filter (· = a)).count c < m.count c) :
    HasIncomparablePair m := by
  have hm : a ∈ m := count_pos.1 (by omega)
  refine two_splits ((le_iff_subset (by simp [hab])).2 (by simp [*]))
    (filter_le (· = a) m) b a c a ?_ ?_ h ?_ <;> simp [hab, hab.symm] <;> omega

theorem good_incomparable {m : Multiset ℕ} (h : Good m) : HasIncomparablePair m := by
  rcases h with h | ⟨h, a, ha⟩ | ⟨a,b,hab,ha,hb⟩
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ := three_lt_card.1 h
    rw [mem_toFinset, ← count_pos] at ha hb hc hd
    refine two_splits (filter_le (fun i => i=a ∨ i=b) m) (filter_le (fun i => i=a ∨ i=c) m)
      b a d c ?_ ?_ ?_ ?_ <;>
      simp [hab.symm, hac.symm, had.symm, hbc, hbc.symm, hbd.symm, hcd.symm] <;> omega
  · obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.1 (show 1 < (m.toFinset.erase a).card by
      have := pred_card_le_card_erase (a := a) (s := m.toFinset); omega)
    rw [mem_erase, mem_toFinset] at hb hc
    exact split_pair hb.1.symm ha hb.2 (c := c) (by simp [hbc.symm, hc, count_pos])
  · exact split_pair hab ha (count_pos.1 (by omega)) (c := b) (by simp [hab.symm]; omega)

private theorem mul_le {m : Multiset ℕ} {P : Multiset (Multiset ℕ)} (f : Multiset ℕ →+ ℕ) {n : ℕ}
    (hs : P.sum = m) (h : ∀ x ∈ P, n ≤ f x) : P.card * n ≤ f m := by
  rw [← hs, map_multiset_sum]
  simpa using card_nsmul_le_sum (s := P.map f) (by simpa using h)

private theorem large_parts {m : Multiset ℕ} (hm : m ≠ 0)
    {P Q : Multiset (Multiset ℕ)} (hP : IsMultisetPartition m P) (hQ : IsMultisetPartition m Q)
    (h : ∀ x ∈ P, ∀ y ∈ Q, ¬ x ≤ y ∧ ¬ y ≤ x) :
    2 ≤ P.card ∧ ∀ x ∈ P, 2 ≤ x.card := by
  refine ⟨?_, fun x hx => ?_⟩
  · by_contra! hh
    obtain ⟨y, hy⟩ := exists_mem_of_ne_zero (show Q ≠ 0 from fun h0 => hm (by simp [← hQ.2, h0]))
    obtain ⟨x, hx⟩ := card_eq_one.1 (show P.card = 1 by
      have := card_pos.2 (show P ≠ 0 from fun h0 => hm (by simp [← hP.2, h0])); omega)
    have := le_sum_of_mem hy
    rw [hQ.2, ← hP.2, hx, Multiset.sum_singleton] at this
    exact (h x (by simp [hx]) y hy).2 this
  · by_contra! hh
    obtain ⟨a, rfl⟩ := card_eq_one.1 (show x.card = 1 by have := card_pos.2 (hP.1 x hx); omega)
    obtain ⟨y, hy, hay⟩ := mem_join.1 (show a ∈ Q.sum by
      rw [hQ.2, ← hP.2]; exact mem_of_le (le_sum_of_mem hx) (by simp))
    exact (h _ hx y hy).1 (singleton_le.2 hay)

private theorem impossible_rare {m : Multiset ℕ} {P Q : Multiset (Multiset ℕ)} {a b : ℕ}
    (hs : P.sum = m) (ht : Q.sum = m) (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card)
    (h : ∀ x ∈ P, ∀ y ∈ Q, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hab : ∀ i ∈ m, i = a ∨ i = b) (hb : m.count b ≤ 1) : False := by
  have key (R : Multiset (Multiset ℕ)) (hR : R.sum = m) (h2 : 2 ≤ R.card) :
      ∃ x ∈ R, ∀ i ∈ x, i = a := by
    by_contra! hn
    have := mul_le (countAddMonoidHom b) hR (n := 1) fun x hx => by
      obtain ⟨i, hi, hia⟩ := hn x hx
      exact count_pos.2 ((hab i (mem_of_le (hR ▸ le_sum_of_mem hx) hi)).resolve_left hia ▸ hi)
    simp at this
    omega
  obtain ⟨x, hx, hX⟩ := key P hs hp
  obtain ⟨y, hy, hY⟩ := key Q ht hq
  have := h x hx y hy
  rw [eq_replicate_card.2 hX, eq_replicate_card.2 hY] at this
  simp only [replicate_le_replicate] at this
  omega

theorem incomparable_good {m : Multiset ℕ} (hm : m ≠ 0) (h : HasIncomparablePair m) : Good m := by
  obtain ⟨P, Q, hP, hQ, hcross⟩ := h
  obtain ⟨hp, hpsize⟩ := large_parts hm hP hQ hcross
  have hq := (large_parts hm hQ hP (fun y hy x hx => (hcross x hx y hy).symm)).1
  have hsize := mul_le cardHom hP.2 hpsize
  simp at hsize
  by_contra hGood
  simp only [Good, not_or, not_and, not_exists] at hGood
  obtain ⟨h4, h3, h2⟩ := hGood
  have hd : m.toFinset.card ≤ 2 := by
    by_contra! h'
    obtain ⟨a, ha⟩ := (repeated_iff m).2 (by omega)
    exact h3 h' a ha
  obtain ⟨t, hmt, ht⟩ := Infinite.exists_superset_card_eq m.toFinset 2 hd
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 ht
  have htypes : ∀ i ∈ m, i = a ∨ i = b := fun i hi => by simpa using hmt (mem_toFinset.2 hi)
  rcases le_or_gt (m.count a) 1 with ha | ha
  · exact impossible_rare hP.2 hQ.2 hp hq hcross (fun i hi => (htypes i hi).symm) ha
  · exact impossible_rare hP.2 hQ.2 hp hq hcross htypes (by have := h2 a b hab ha; omega)

end OMA.A328960

theorem OMA.solution : type_of% @OMA.S_oeis_a328960.main := by
  intro m hm _
  exact OMA.A328960.many_iff_good hm |>.trans ⟨OMA.A328960.good_incomparable,
    OMA.A328960.incomparable_good hm⟩
