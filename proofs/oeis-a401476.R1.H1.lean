import OMAReductions.R_oeis_a401476_R1

theorem OMA.solution : OMA.R_oeis_a401476_R1.H1 := by
  intro n hn H
  have key : ∀ x ≤ ∑ d ∈ n.divisors, d, ∃ s ⊆ n.divisors, ∑ d ∈ s, d = x := by
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    intro x hx
    rcases eq_or_ne n 1 with rfl | h1
    · simp at hx
      interval_cases x
      exacts [⟨∅, by simp⟩, ⟨{1}, by simp⟩]
    obtain ⟨p, hpm, hmax⟩ := n.primeFactors.exists_max_image id (Nat.nonempty_primeFactors.2 (by omega))
    obtain ⟨hp, ⟨m, hm⟩, -⟩ := Nat.mem_primeFactors.1 hpm
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn)
    let k := ordCompl[p] n
    have hk0 : k ≠ 0 := (Nat.ordCompl_pos p hn.ne').ne'
    have hkm : k ∣ m := (Nat.coprime_ordCompl hp hn.ne').symm.dvd_of_dvd_mul_left
      ((Nat.ordCompl_dvd n p).trans hm.dvd)
    have hsub : ∀ l ≠ 0, k ∣ l → ∀ q ≤ p, {d ∈ n.divisors | ∀ r ∈ d.primeFactors, r < q} ⊆
        {d ∈ l.divisors | ∀ r ∈ d.primeFactors, r < q} := fun l hl h q hq d hd => by
      rw [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      exact ⟨⟨(Nat.dvd_ordCompl_of_dvd_not_dvd hd.1.1 fun hpd => (hd.2 p
        (hp.mem_primeFactors hpd (ne_zero_of_dvd_ne_zero hn.ne' hd.1.1))).not_ge hq).trans h, hl⟩, hd.2⟩
    have IH (l) (h1 : k ∣ l) (h2 : l ∣ m) :=
      have hl := Nat.pos_of_dvd_of_pos h2 hm0
      ih l ((Nat.le_of_dvd hm0 h2).trans_lt (hm ▸ lt_mul_of_one_lt_left hm0 hp.one_lt)) hl fun q hq =>
        have hq' := Nat.primeFactors_mono (h2.trans (Dvd.intro_left _ hm.symm)) hn.ne' hq
        (H q hq').trans (Nat.succ_le_succ
          (Finset.sum_le_sum_of_subset (hsub l hl.ne' h1 q (hmax q hq'))))
    have hpk : p ≤ (∑ d ∈ k.divisors, d) + 1 := (H p hpm).trans <| Nat.succ_le_succ
      (Finset.sum_le_sum_of_subset ((hsub k hk0 dvd_rfl p le_rfl).trans (Finset.filter_subset _ _)))
    have hsum : ∀ s ⊆ k.divisors, ∀ t : Finset ℕ,
        ∑ d ∈ s ∪ t.image (p * ·), d = ∑ d ∈ s, d + p * ∑ d ∈ t, d := fun s hs t => by
      rw [Finset.sum_union, Finset.sum_image (by simp [Set.InjOn, hp.ne_zero]), Finset.mul_sum]
      exact Finset.disjoint_right.2 <| Finset.forall_mem_image.2 fun e _ ha =>
        Nat.not_dvd_ordCompl hp hn.ne' ((dvd_mul_right p e).trans (Nat.dvd_of_mem_divisors (hs ha)))
    have hx' := (hx.trans (Finset.sum_le_sum_of_subset
      (show n.divisors ⊆ k.divisors ∪ m.divisors.image (p * ·) from fun d hd => by
        rw [Finset.mem_union, Finset.mem_image]
        have hd := Nat.dvd_of_mem_divisors hd
        by_cases h : p ∣ d
        · obtain ⟨e, rfl⟩ := h
          exact .inr ⟨e, Nat.mem_divisors.2
            ⟨(mul_dvd_mul_iff_left hp.ne_zero).1 (hm ▸ hd), hm0.ne'⟩, rfl⟩
        · exact .inl (Nat.mem_divisors.2 ⟨Nat.dvd_ordCompl_of_dvd_not_dvd hd h, hk0⟩)))).trans_eq
      (hsum _ subset_rfl _)
    obtain ⟨y, hy, r, hr, rfl⟩ :
        ∃ y ≤ ∑ d ∈ m.divisors, d, ∃ r ≤ ∑ d ∈ k.divisors, d, r + p * y = x := by
      obtain h | h := le_total (x / p) (∑ d ∈ m.divisors, d)
      · exact ⟨_, h, x % p, by have := x.mod_lt hp.pos; omega, x.mod_add_div p⟩
      · have := (Nat.mul_le_mul_left p h).trans (Nat.mul_div_le x p)
        exact ⟨_, le_rfl, x - p * ∑ d ∈ m.divisors, d, by omega, by omega⟩
    obtain ⟨s, hs, rfl⟩ := IH k dvd_rfl hkm r hr
    obtain ⟨t, ht, rfl⟩ := IH m hkm dvd_rfl y hy
    refine ⟨_, Finset.union_subset
      (hs.trans (Nat.divisors_subset_of_dvd hn.ne' (Nat.ordCompl_dvd n p)))
      (Finset.image_subset_iff.2 fun e he => Nat.mem_divisors.2
        ⟨hm ▸ mul_dvd_mul_left p (Nat.dvd_of_mem_divisors (ht he)), hn.ne'⟩), hsum s hs t⟩
  exact ⟨hn, fun x _ hx => key x
    (hx.trans (Finset.single_le_sum (f := id) (by simp) (n.mem_divisors_self hn.ne')))⟩
