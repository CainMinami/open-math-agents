import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
-- Credit: @Qwert-ly

/-! Sophie Germain's auxiliary prime argument for the first case, for 600 < p ≤ 900. -/

namespace Germain600

private def Auxiliary (p : ℕ) : Prop :=
  ∃ n q : ℕ, q.Prime ∧ p * n = q - 1 ∧ 0 < n ∧
    (p : ZMod q) ^ n ≠ 1 ∧ ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1

/- Modular arithmetic for the certificates. -/

private theorem castMod (q a : ℕ) : ((a % q : ℕ) : ZMod q) = (a : ZMod q) := by
  have h := congrArg (fun x : ℕ => (x : ZMod q)) (Nat.mod_add_div a q)
  have hz : (q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl q)
  simpa only [Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero] using h

private theorem castOne {q : ℕ} [NeZero q] (hq : 1 < q) (a : ℕ) :
    (a : ZMod q) = 1 ↔ a % q = 1 := by
  constructor
  · intro h
    have h' : (a : ZMod q) = ((1 : ℕ) : ZMod q) := h.trans Nat.cast_one.symm
    have hv := congrArg (fun x : ZMod q => x.val) h'
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hq] using hv
  · intro h
    rw [← castMod q a, h, Nat.cast_one]

-- Each step consumes one low bit and makes a single recursive call.
private def checkPowMod (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    checkPowMod q k (b ^ 2 % q) (e / 2) (acc * b ^ (e % 2) % q)

private theorem checkPowMod_spec (q k b e acc : ℕ) (he : e < 2 ^ k) :
    (checkPowMod q k b e acc : ZMod q) = (acc : ZMod q) * (b : ZMod q) ^ e := by
  induction k generalizing b e acc with
  | zero =>
    rw [pow_zero] at he
    have h : e = 0 := by omega
    rw [checkPowMod, h, pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ] at he
    have h : e / 2 < 2 ^ k := by omega
    rw [checkPowMod, ih _ _ _ h, castMod, castMod, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow, mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem lucasStep {q : ℕ} [NeZero q] (hq : 1 < q) (hs : q < 2 ^ 16) (b : ℕ)
    (h : checkPowMod q 16 b (q - 1) 1 % q = 1)
    (hd : ∀ r : ℕ, r.Prime → r ∣ q - 1 →
      checkPowMod q 16 b ((q - 1) / r) 1 % q ≠ 1) : q.Prime := by
  have test (e : ℕ) (he : e ≤ q) :
      (b : ZMod q) ^ e = 1 ↔ checkPowMod q 16 b e 1 % q = 1 := by
    rw [← castOne hq, checkPowMod_spec q 16 b e 1 (lt_of_le_of_lt he hs),
      Nat.cast_one, one_mul]
  have ha : (b : ZMod q) ^ (q - 1) = 1 := (test _ (Nat.sub_le q 1)).mpr h
  have hb : ∀ r : ℕ, r.Prime → r ∣ q - 1 → (b : ZMod q) ^ ((q - 1) / r) ≠ 1 := by
    intro r hr hdv he
    exact hd r hr hdv ((test _ ((Nat.div_le_self _ _).trans (Nat.sub_le q 1))).mp he)
  apply lucas_primality
  all_goals
    first
    | exact ha
    | exact hb

private theorem prime20639 : Nat.Prime 20639 := by
  refine lucasStep (by decide) (by decide) 11 (by decide) ?_
  intro r hr hd
  have hf : 20639 - 1 = 2 * 17 * 607 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 17 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 607 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime10289 : Nat.Prime 10289 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 10289 - 1 = 2 * 2 * 2 * 2 * 643 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 643 by norm_num)] at hd
  rcases hd with ((((h | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime14543 : Nat.Prime 14543 := by
  refine lucasStep (by decide) (by decide) 5 (by decide) ?_
  intro r hr hd
  have hf : 14543 - 1 = 2 * 11 * 661 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 11 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 661 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime22433 : Nat.Prime 22433 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 22433 - 1 = 2 * 2 * 2 * 2 * 2 * 701 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 701 by norm_num)] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime52571 : Nat.Prime 52571 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 52571 - 1 = 2 * 5 * 7 * 751 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 5 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 7 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 751 by norm_num)] at hd
  rcases hd with (((h | h) | h) | h) <;> subst r <;> decide

private theorem prime12113 : Nat.Prime 12113 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 12113 - 1 = 2 * 2 * 2 * 2 * 757 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 757 by norm_num)] at hd
  rcases hd with ((((h | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime15461 : Nat.Prime 15461 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 15461 - 1 = 2 * 2 * 5 * 773 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 5 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 773 by norm_num)] at hd
  rcases hd with (((h | h) | h) | h) <;> subst r <;> decide

private theorem prime22037 : Nat.Prime 22037 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 22037 - 1 = 2 * 2 * 7 * 787 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 7 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 787 by norm_num)] at hd
  rcases hd with (((h | h) | h) | h) <;> subst r <;> decide

private theorem prime11159 : Nat.Prime 11159 := by
  refine lucasStep (by decide) (by decide) 7 (by decide) ?_
  intro r hr hd
  have hf : 11159 - 1 = 2 * 7 * 797 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 7 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 797 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime11579 : Nat.Prime 11579 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 11579 - 1 = 2 * 7 * 827 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 7 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 827 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime26849 : Nat.Prime 26849 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 26849 - 1 = 2 * 2 * 2 * 2 * 2 * 839 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 839 by norm_num)] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime18899 : Nat.Prime 18899 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 18899 - 1 = 2 * 11 * 859 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 11 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 859 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime27617 : Nat.Prime 27617 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 27617 - 1 = 2 * 2 * 2 * 2 * 2 * 863 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 863 by norm_num)] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime14033 : Nat.Prime 14033 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 14033 - 1 = 2 * 2 * 2 * 2 * 877 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 877 by norm_num)] at hd
  rcases hd with ((((h | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime22907 : Nat.Prime 22907 := by
  refine lucasStep (by decide) (by decide) 5 (by decide) ?_
  intro r hr hd
  have hf : 22907 - 1 = 2 * 13 * 881 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 13 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 881 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime23063 : Nat.Prime 23063 := by
  refine lucasStep (by decide) (by decide) 5 (by decide) ?_
  intro r hr hd
  have hf : 23063 - 1 = 2 * 13 * 887 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 13 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 887 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

/- Seven bits suffice for the exponents in the root tests. -/

private def checkGenerator (p n q r : ℕ) : Bool :=
  decide (checkPowMod q 7 r n 1 % q = 1 ∧ checkPowMod q 7 p n 1 % q ≠ 1) &&
    (List.range n).all fun i =>
      let t := checkPowMod q 7 r i 1
      decide ((i = 0 ∨ t % q ≠ 1) ∧ checkPowMod q 7 (t + 1) n 1 % q ≠ 1)

-- Distinct powers of the generator account for every root by the degree bound.
private theorem rootGap {q n : ℕ} [Fact q.Prime] (hn : 0 < n) (g : ZMod q)
    (hg : g ^ n = 1)
    (tests : ∀ i : ℕ, i < n → (i = 0 ∨ g ^ i ≠ 1) ∧ (g ^ i + 1) ^ n ≠ 1) :
    ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1 := by
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hg
    exact zero_ne_one hg
  have distinct (i j : ℕ) (hij : i < j) (hj : j < n) (e : g ^ i = g ^ j) : False := by
    have hd := (tests (j - i) (lt_of_le_of_lt (Nat.sub_le j i) hj)).1
    apply hd.resolve_left (Nat.sub_pos_of_lt hij).ne'
    apply mul_left_cancel₀ (pow_ne_zero i hg0)
    rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, e]
  let f : ℕ → ZMod q := fun i => g ^ i
  let s := (Finset.range n).image f
  let u := (Polynomial.nthRoots n (1 : ZMod q)).toFinset
  have mem (t : ZMod q) : t ∈ u ↔ t ^ n = 1 := by
    simp only [u, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
  have inj : Set.InjOn f (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct i j h (Finset.mem_range.mp hj) e).elim
    · exact h
    · exact (distinct j i h (Finset.mem_range.mp hi) e.symm).elim
  have hs : s.card = n := by
    rw [Finset.card_image_iff.mpr inj, Finset.card_range]
  have hu : u.card ≤ n := by
    calc
      u.card ≤ (Polynomial.nthRoots n (1 : ZMod q)).card := by
        apply Multiset.toFinset_card_le
      _ ≤ n := by apply Polynomial.card_nthRoots
  have sub : s ⊆ u := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    apply (mem _).mpr
    change (g ^ i) ^ n = 1
    rw [← pow_mul, mul_comm i n, pow_mul, hg, one_pow]
  have eq : s = u := Finset.eq_of_subset_of_card_le sub (hu.trans hs.ge)
  intro t ht
  have hts : t ∈ s := by rwa [eq, mem]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hts
  exact (tests i (Finset.mem_range.mp hi)).2

private theorem certify (p n q r : ℕ) (hq : q.Prime)
    (hm : p * n = q - 1) (hn : 0 < n) (hs : n < 2 ^ 7)
    (hc : checkGenerator p n q r = true) : Auxiliary p := by
  let : Fact q.Prime := ⟨hq⟩
  have test (x e : ℕ) (he : e ≤ n) :
      (x : ZMod q) ^ e = 1 ↔ checkPowMod q 7 x e 1 % q = 1 := by
    rw [← castOne hq.one_lt, checkPowMod_spec q 7 x e 1 (lt_of_le_of_lt he hs),
      Nat.cast_one, one_mul]
  rw [checkGenerator, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hr, hp⟩, hall⟩ := hc
  refine ⟨n, q, hq, hm, hn, fun h => hp ((test p n le_rfl).mp h), ?_⟩
  apply rootGap hn (r : ZMod q) ((test r n le_rfl).mpr hr)
  intro i hi
  have h := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  obtain ⟨hord, hgap⟩ := of_decide_eq_true h
  constructor
  · rcases hord with h0 | hne
    · exact Or.inl h0
    · exact Or.inr fun he => hne ((test r i hi.le).mp he)
  · intro he
    apply hgap
    apply (test (checkPowMod q 7 r i 1 + 1) n le_rfl).mp
    rw [Nat.cast_add, Nat.cast_one, checkPowMod_spec q 7 r i 1 (lt_trans hi hs),
      Nat.cast_one, one_mul]
    exact he

private theorem aux601 : Auxiliary 601 := by
  exact certify 601 10 6011 672 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux607 : Auxiliary 607 := by
  exact certify 607 34 20639 15695 prime20639
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux613 : Auxiliary 613 := by
  exact certify 613 10 6131 5472 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux617 : Auxiliary 617 := by
  exact certify 617 8 4937 95 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux619 : Auxiliary 619 := by
  exact certify 619 4 2477 915 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux631 : Auxiliary 631 := by
  exact certify 631 10 6311 1654 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux641 : Auxiliary 641 := by
  exact certify 641 2 1283 1282 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux643 : Auxiliary 643 := by
  exact certify 643 16 10289 10172 prime10289
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux647 : Auxiliary 647 := by
  exact certify 647 14 9059 7332 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux653 : Auxiliary 653 := by
  exact certify 653 2 1307 1306 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux659 : Auxiliary 659 := by
  exact certify 659 2 1319 1318 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux661 : Auxiliary 661 := by
  exact certify 661 22 14543 4835 prime14543
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux673 : Auxiliary 673 := by
  exact certify 673 4 2693 1834 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux677 : Auxiliary 677 := by
  exact certify 677 8 5417 979 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux683 : Auxiliary 683 := by
  exact certify 683 2 1367 1366 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux691 : Auxiliary 691 := by
  exact certify 691 10 6911 761 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux701 : Auxiliary 701 := by
  exact certify 701 32 22433 4329 prime22433
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux709 : Auxiliary 709 := by
  exact certify 709 4 2837 416 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux719 : Auxiliary 719 := by
  exact certify 719 2 1439 1438 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux727 : Auxiliary 727 := by
  exact certify 727 4 2909 2031 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux733 : Auxiliary 733 := by
  exact certify 733 10 7331 6488 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux739 : Auxiliary 739 := by
  exact certify 739 4 2957 1222 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux743 : Auxiliary 743 := by
  exact certify 743 2 1487 1486 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux751 : Auxiliary 751 := by
  exact certify 751 70 52571 2317 prime52571
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux757 : Auxiliary 757 := by
  exact certify 757 16 12113 5269 prime12113
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux761 : Auxiliary 761 := by
  exact certify 761 2 1523 1522 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux769 : Auxiliary 769 := by
  exact certify 769 10 7691 6688 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux773 : Auxiliary 773 := by
  exact certify 773 20 15461 9161 prime15461
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux787 : Auxiliary 787 := by
  exact certify 787 28 22037 10628 prime22037
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux797 : Auxiliary 797 := by
  exact certify 797 14 11159 1591 prime11159
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux809 : Auxiliary 809 := by
  exact certify 809 2 1619 1618 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux811 : Auxiliary 811 := by
  exact certify 811 10 8111 837 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux821 : Auxiliary 821 := by
  exact certify 821 8 6569 736 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux823 : Auxiliary 823 := by
  exact certify 823 10 8231 3857 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux827 : Auxiliary 827 := by
  exact certify 827 14 11579 2182 prime11579
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux829 : Auxiliary 829 := by
  exact certify 829 10 8291 4181 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux839 : Auxiliary 839 := by
  exact certify 839 32 26849 23191 prime26849
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux853 : Auxiliary 853 := by
  exact certify 853 4 3413 1942 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux857 : Auxiliary 857 := by
  exact certify 857 8 6857 6261 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux859 : Auxiliary 859 := by
  exact certify 859 22 18899 5238 prime18899
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux863 : Auxiliary 863 := by
  exact certify 863 32 27617 808 prime27617
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux877 : Auxiliary 877 := by
  exact certify 877 16 14033 8500 prime14033
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux881 : Auxiliary 881 := by
  exact certify 881 26 22907 10551 prime22907
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux883 : Auxiliary 883 := by
  exact certify 883 4 3533 548 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux887 : Auxiliary 887 := by
  exact certify 887 26 23063 3368 prime23063
    (by decide) (by decide) (by decide) (by decide +kernel)

/- Each interval has five primes. Every omitted number has a proper divisor. -/

private def covered (ps : List ℕ) (k : ℕ) : Bool :=
  decide (k ∈ ps) ||
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29].any (fun d => decide (1 < d ∧ d < k ∧ d ∣ k))

private theorem cover {p : ℕ} (a len : ℕ) (ps : List ℕ)
    (lo : a < p) (hi : p ≤ a + len) (hp : p.Prime)
    (h : (List.range len).all (fun i => covered ps (i + (a + 1))) = true) :
    p ∈ ps := by
  have hm : p - (a + 1) ∈ List.range len := List.mem_range.mpr (by omega)
  have ht : covered ps (p - (a + 1) + (a + 1)) = true := List.all_eq_true.mp h _ hm
  rw [Nat.sub_add_cancel lo] at ht
  unfold covered at ht
  rcases Bool.or_eq_true_iff.mp ht with hmem | hd
  · exact of_decide_eq_true hmem
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hd
    obtain ⟨hd1, hdp, hdv⟩ := of_decide_eq_true hd
    exact (((Nat.dvd_prime hp).mp hdv).elim hd1.ne' hdp.ne).elim

private theorem band600 {p : ℕ} (lo : 600 < p) (hi : p ≤ 620) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 600 20 [601, 607, 613, 617, 619] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux601
  · exact aux607
  · exact aux613
  · exact aux617
  · exact aux619

private theorem band620 {p : ℕ} (lo : 620 < p) (hi : p ≤ 655) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 620 35 [631, 641, 643, 647, 653] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux631
  · exact aux641
  · exact aux643
  · exact aux647
  · exact aux653

private theorem band655 {p : ℕ} (lo : 655 < p) (hi : p ≤ 685) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 655 30 [659, 661, 673, 677, 683] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux659
  · exact aux661
  · exact aux673
  · exact aux677
  · exact aux683

private theorem band685 {p : ℕ} (lo : 685 < p) (hi : p ≤ 730) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 685 45 [691, 701, 709, 719, 727] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux691
  · exact aux701
  · exact aux709
  · exact aux719
  · exact aux727

private theorem band730 {p : ℕ} (lo : 730 < p) (hi : p ≤ 760) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 730 30 [733, 739, 743, 751, 757] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux733
  · exact aux739
  · exact aux743
  · exact aux751
  · exact aux757

private theorem band760 {p : ℕ} (lo : 760 < p) (hi : p ≤ 800) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 760 40 [761, 769, 773, 787, 797] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux761
  · exact aux769
  · exact aux773
  · exact aux787
  · exact aux797

private theorem band800 {p : ℕ} (lo : 800 < p) (hi : p ≤ 828) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 800 28 [809, 811, 821, 823, 827] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux809
  · exact aux811
  · exact aux821
  · exact aux823
  · exact aux827

private theorem band828 {p : ℕ} (lo : 828 < p) (hi : p ≤ 860) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 828 32 [829, 839, 853, 857, 859] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux829
  · exact aux839
  · exact aux853
  · exact aux857
  · exact aux859

private theorem band860 {p : ℕ} (lo : 860 < p) (hi : p ≤ 900) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 860 40 [863, 877, 881, 883, 887] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux863
  · exact aux877
  · exact aux881
  · exact aux883
  · exact aux887

private theorem inBand {p : ℕ} (lo : 600 < p) (hi : p ≤ 900) (hp : p.Prime) :
    Auxiliary p := by
  by_cases h620 : p ≤ 620
  · exact band600 lo h620 hp
  by_cases h655 : p ≤ 655
  · exact band620 (Nat.lt_of_not_ge h620) h655 hp
  by_cases h685 : p ≤ 685
  · exact band655 (Nat.lt_of_not_ge h655) h685 hp
  by_cases h730 : p ≤ 730
  · exact band685 (Nat.lt_of_not_ge h685) h730 hp
  by_cases h760 : p ≤ 760
  · exact band730 (Nat.lt_of_not_ge h730) h760 hp
  by_cases h800 : p ≤ 800
  · exact band760 (Nat.lt_of_not_ge h760) h800 hp
  by_cases h828 : p ≤ 828
  · exact band800 (Nat.lt_of_not_ge h800) h828 hp
  by_cases h860 : p ≤ 860
  · exact band828 (Nat.lt_of_not_ge h828) h860 hp
  exact band860 (Nat.lt_of_not_ge h860) hi hp

/- Coprime factors of a power. Remove a prime from the base at each step. -/

private theorem splitNat {p : ℕ} (hp : 0 < p) (c : ℕ) :
    ∀ a b : ℕ, 0 < c → a * b = c ^ p → (∀ r : ℕ, r.Prime → r ∣ a → r ∣ b → False) →
      ∃ u v : ℕ, a = u ^ p ∧ b = v ^ p := by
  induction c using Nat.strongRecOn
  rename_i c ih
  intro a b hc he cop
  by_cases h1 : c = 1
  · rw [h1, one_pow] at he
    have ha := Nat.eq_one_of_dvd_one (show a ∣ 1 from ⟨b, he.symm⟩)
    rw [ha, one_mul] at he
    exact ⟨1, 1, by rw [one_pow, ha], by rw [one_pow, he]⟩
  obtain ⟨r, hr, d, hd⟩ := Nat.exists_prime_and_dvd h1
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hd
    exact hc.ne' hd
  have hlt : d < c := by
    rw [hd]
    exact lt_of_eq_of_lt (one_mul d).symm (Nat.mul_lt_mul_of_pos_right hr.one_lt hd0)
  rw [hd, mul_pow] at he
  have hdv : r ^ p ∣ a * b := ⟨d ^ p, he⟩
  have hrp : 0 < r ^ p := pow_pos hr.pos _
  have hrab : r ∣ a * b := dvd_trans (dvd_pow_self r hp.ne') hdv
  rcases hr.dvd_mul.mp hrab with ha | hb
  · have hcop := hr.coprime_iff_not_dvd.mpr (cop r hr ha)
    obtain ⟨a', ha'⟩ := (hcop.pow_left p).dvd_of_dvd_mul_right hdv
    rw [ha', mul_assoc] at he
    obtain ⟨u, v, hu, hv⟩ := ih d hlt a' b hd0
      (Nat.eq_of_mul_eq_mul_left hrp he)
      (fun s hs hsa hsb => cop s hs (dvd_trans hsa (by rw [ha']; exact dvd_mul_left _ _)) hsb)
    exact ⟨r * u, v, by rw [mul_pow, ← hu, ha'], hv⟩
  · have hcop := hr.coprime_iff_not_dvd.mpr (fun ha => cop r hr ha hb)
    obtain ⟨b', hb'⟩ := (hcop.pow_left p).dvd_of_dvd_mul_left hdv
    rw [hb', mul_left_comm] at he
    obtain ⟨u, v, hu, hv⟩ := ih d hlt a b' hd0
      (Nat.eq_of_mul_eq_mul_left hrp he)
      (fun s hs hsa hsb => cop s hs hsa (dvd_trans hsb (by rw [hb']; exact dvd_mul_left _ _)))
    exact ⟨u, r * v, hu, by rw [mul_pow, ← hv, hb']⟩

private theorem absSign (a : ℤ) : (a.natAbs : ℤ) = a ∨ (a.natAbs : ℤ) = -a := by
  cases a with
  | ofNat _ => exact Or.inl rfl
  | negSucc _ => exact Or.inr rfl

private theorem signedPower {p u : ℕ} {a : ℤ} (ho : Odd p) (ha : a.natAbs = u ^ p) :
    ∃ t : ℤ, a = t ^ p := by
  have h := absSign a
  rw [ha, Nat.cast_pow] at h
  rcases h with h | h
  · exact ⟨u, h.symm⟩
  · exact ⟨-(u : ℤ), by rw [ho.neg_pow, h, neg_neg]⟩

private theorem zeroCast (q : ℕ) (a : ℤ) : (a : ZMod q) = 0 ↔ q ∣ a.natAbs := by
  rw [← ZMod.natCast_eq_zero_iff]
  rcases absSign a with h | h
  · have e := congrArg (fun x : ℤ => (x : ZMod q)) h
    simp only [Int.cast_natCast] at e
    rw [e]
  · have e := congrArg (fun x : ℤ => (x : ZMod q)) h
    simp only [Int.cast_natCast, Int.cast_neg] at e
    rw [e, neg_eq_zero]

-- The quotient of b ^ p - (-c) ^ p by b + c, including its value at b = -c.
private def quotient (b c : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => b ^ k + (-c) * quotient b c k

private theorem quotient_mul (b c : ℤ) (p : ℕ) :
    (b + c) * quotient b c p = b ^ p - (-c) ^ p := by
  induction p with
  | zero => simp [quotient]
  | succ k ih =>
    rw [quotient, pow_succ, pow_succ, mul_add, mul_left_comm (b + c) (-c), ih]
    ring

private theorem quotient_cast {q p : ℕ} {b c : ℤ} (hp : 0 < p)
    (h : (b : ZMod q) + (c : ZMod q) = 0) :
    (quotient b c p : ZMod q) = (p : ZMod q) * (b : ZMod q) ^ (p - 1) := by
  have he : -(c : ZMod q) = (b : ZMod q) := by
    linear_combination -h
  cases p with
  | zero => exact (lt_irrefl _ hp).elim
  | succ k =>
    clear hp
    change (quotient b c k.succ : ZMod q) = (k.succ : ZMod q) * (b : ZMod q) ^ k
    induction k with
    | zero => simp [quotient]
    | succ k ih =>
      rw [quotient, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_neg, he, ih]
      simp only [Nat.cast_succ, pow_succ]
      ring

private theorem noCommon {x y : ℕ} (h : x.Coprime y) {r : ℕ} (hr : r.Prime)
    (hx : r ∣ x) (hy : r ∣ y) : False := by
  have hd := Nat.dvd_gcd hx hy
  rw [h.gcd_eq_one] at hd
  exact hr.ne_one (Nat.eq_one_of_dvd_one hd)

private theorem factorPair {p : ℕ} {a b c : ℤ} (hp : p.Prime) (ho : Odd p)
    (he : a ^ p + b ^ p + c ^ p = 0) (ha : ¬ p ∣ a.natAbs)
    (hbc : b.natAbs.Coprime c.natAbs) :
    (∃ t : ℤ, b + c = t ^ p) ∧ (∃ t : ℤ, quotient b c p = t ^ p) := by
  have eq : (b + c) * quotient b c p = -(a ^ p) := by
    rw [quotient_mul, ho.neg_pow]
    linear_combination he
  have prod : (b + c).natAbs * (quotient b c p).natAbs = a.natAbs ^ p := by
    rw [← Int.natAbs_mul, eq, Int.natAbs_neg, Int.natAbs_pow]
  have pos : 0 < a.natAbs := Nat.pos_of_ne_zero fun h => ha (h.symm ▸ dvd_zero p)
  have cop (r : ℕ) (hr : r.Prime) (hs : r ∣ (b + c).natAbs)
      (hd : r ∣ (quotient b c p).natAbs) : False := by
    let : Fact r.Prime := ⟨hr⟩
    have hz := (zeroCast r _).mpr hs
    rw [Int.cast_add] at hz
    have hb : (b : ZMod r) ≠ 0 := by
      intro hb
      rw [hb, zero_add] at hz
      exact noCommon hbc hr ((zeroCast r _).mp hb) ((zeroCast r _).mp hz)
    have hv := (zeroCast r _).mpr hd
    rw [quotient_cast hp.pos hz] at hv
    have hrp := (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hb)
    rw [ZMod.natCast_eq_zero_iff] at hrp
    have er := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    have hra : r ∣ a.natAbs ^ p := prod ▸ dvd_mul_of_dvd_left hs (quotient b c p).natAbs
    exact ha (er ▸ hr.dvd_of_dvd_pow hra)
  obtain ⟨u, v, hu, hv⟩ := splitNat hp.pos _ _ _ pos prod cop
  exact ⟨signedPower ho hu, signedPower ho hv⟩

/- The two uses of the consecutive-root obstruction. -/

private theorem incompatible {q n : ℕ} [Fact q.Prime] (hn : 0 < n)
    (gap : ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1)
    {x y : ZMod q} (hx : x ^ n = 1) (hy : y ^ n = 1) (hs : (x + y) ^ n = 1) :
    False := by
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hy
    exact zero_ne_one hy
  apply gap (x / y) (by rw [div_pow, hx, hy, div_one])
  have h : x / y + 1 = (x + y) / y := by rw [add_div, div_self hy0]
  rw [h, div_pow, hs, hy, div_one]

private theorem powerRoot {p n q : ℕ} [Fact q.Prime] (hm : p * n = q - 1)
    {x : ZMod q} (hx : x ≠ 0) : (x ^ p) ^ n = 1 := by
  rw [← pow_mul, hm]
  apply ZMod.pow_card_sub_one_eq_one
  exact hx

private theorem intRoot {p n q : ℕ} [Fact q.Prime] (hp : 0 < p) (hm : p * n = q - 1)
    {x : ℤ} (ht : ∃ t : ℤ, x = t ^ p) (hx : (x : ZMod q) ≠ 0) :
    (x : ZMod q) ^ n = 1 := by
  obtain ⟨t, rfl⟩ := ht
  rw [Int.cast_pow] at hx ⊢
  exact powerRoot hm (fun h => hx (by rw [h, zero_pow hp.ne']))

private theorem atZero {p n q : ℕ} [Fact q.Prime] (hp : 0 < p)
    (hm : p * n = q - 1) (hn : 0 < n) (out : (p : ZMod q) ^ n ≠ 1)
    (gap : ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1)
    {a b c : ℤ} (ha : (a : ZMod q) = 0) (hb : (b : ZMod q) ≠ 0)
    (hc : (c : ZMod q) ≠ 0) (hab : ∃ t : ℤ, a + b = t ^ p)
    (hca : ∃ t : ℤ, c + a = t ^ p) (hbc : ∃ t : ℤ, b + c = t ^ p)
    (hd : ∃ t : ℤ, quotient b c p = t ^ p) : False := by
  have rb : (b : ZMod q) ^ n = 1 := by
    have h := intRoot hp hm hab (by rw [Int.cast_add, ha, zero_add]; exact hb)
    rwa [Int.cast_add, ha, zero_add] at h
  have rc : (c : ZMod q) ^ n = 1 := by
    have h := intRoot hp hm hca (by rw [Int.cast_add, ha, add_zero]; exact hc)
    rwa [Int.cast_add, ha, add_zero] at h
  have hs : (b : ZMod q) + (c : ZMod q) = 0 := by
    by_contra h
    have r := intRoot hp hm hbc (by rw [Int.cast_add]; exact h)
    rw [Int.cast_add] at r
    exact incompatible hn gap rb rc r
  have hpq : p < q := by
    have hle : p ≤ p * n := Nat.le_mul_of_pos_right p hn
    omega
  have hpn : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt hpq) (Nat.le_of_dvd hp h)
  have hd0 : (quotient b c p : ZMod q) ≠ 0 := by
    rw [quotient_cast hp hs]
    exact mul_ne_zero hpn (pow_ne_zero _ hb)
  have r := intRoot hp hm hd hd0
  rw [quotient_cast hp hs, mul_pow, ← pow_mul, mul_comm (p - 1) n, pow_mul,
    rb, one_pow, mul_one] at r
  exact out r

private theorem germain {p : ℕ} (hp : p.Prime) (ho : Odd p) (aux : Auxiliary p)
    {a b c : ℤ} (he : a ^ p + b ^ p + c ^ p = 0)
    (hab : a.natAbs.Coprime b.natAbs) (hbc : b.natAbs.Coprime c.natAbs)
    (hca : c.natAbs.Coprime a.natAbs)
    (pa : ¬ p ∣ a.natAbs) (pb : ¬ p ∣ b.natAbs) (pc : ¬ p ∣ c.natAbs) : False := by
  obtain ⟨n, q, hq, hm, hn, out, gap⟩ := aux
  let : Fact q.Prime := ⟨hq⟩
  have e₁ : b ^ p + c ^ p + a ^ p = 0 := by linear_combination he
  have e₂ : c ^ p + a ^ p + b ^ p = 0 := by linear_combination he
  obtain ⟨sbc, da⟩ := factorPair hp ho he pa hbc
  obtain ⟨sca, db⟩ := factorPair hp ho e₁ pb hca
  obtain ⟨sab, dc⟩ := factorPair hp ho e₂ pc hab
  have sep {x y : ℤ} (h : x.natAbs.Coprime y.natAbs)
      (hx : (x : ZMod q) = 0) (hy : (y : ZMod q) = 0) : False :=
    noCommon h hq ((zeroCast q x).mp hx) ((zeroCast q y).mp hy)
  by_cases ha : (a : ZMod q) = 0
  · exact atZero hp.pos hm hn out gap ha (sep hab ha) (sep hca.symm ha) sab sca sbc da
  by_cases hb : (b : ZMod q) = 0
  · exact atZero hp.pos hm hn out gap hb (sep hbc hb) ha sbc sab sca db
  by_cases hc : (c : ZMod q) = 0
  · exact atZero hp.pos hm hn out gap hc ha hb sca sbc sab dc
  have h := congrArg (fun x : ℤ => (x : ZMod q)) he
  simp only [Int.cast_add, Int.cast_pow, Int.cast_zero] at h
  have hs : (a : ZMod q) ^ p + (b : ZMod q) ^ p = (-(c : ZMod q)) ^ p := by
    rw [ho.neg_pow]
    linear_combination h
  apply incompatible hn gap (powerRoot hm ha) (powerRoot hm hb)
  rw [hs]
  exact powerRoot hm (neg_ne_zero.mpr hc)

end Germain600

open Germain600 in
theorem OMA.solution :
    OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p x y z lo hi hp _ _ _ _ _ _ hxy hxz hyz _ px py pz he
  have ho := hp.odd_of_ne_two (by omega)
  have hs : (x : ℤ) ^ p + (y : ℤ) ^ p + (-(z : ℤ)) ^ p = 0 := by
    have h : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast he
    rw [ho.neg_pow, h, add_neg_cancel]
  exact germain hp ho (inBand lo hi hp) hs (by simpa using hxy)
    (by simpa using hyz) (by simpa using hxz.symm)
    (by simpa using px) (by simpa using py) (by simpa using pz)
