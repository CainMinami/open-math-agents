import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
-- Credit: @Qwert-ly

/-! Sophie Germain's auxiliary prime argument for the first case, for 450 < p ≤ 600. -/

namespace Germain450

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

private theorem lucasStep {q : ℕ} [NeZero q] (hq : 1 < q) (hs : q < 2 ^ 15) (b : ℕ)
    (h : checkPowMod q 15 b (q - 1) 1 % q = 1)
    (hd : ∀ r : ℕ, r.Prime → r ∣ q - 1 →
      checkPowMod q 15 b ((q - 1) / r) 1 % q ≠ 1) : q.Prime := by
  have test (e : ℕ) (he : e ≤ q) :
      (b : ZMod q) ^ e = 1 ↔ checkPowMod q 15 b e 1 % q = 1 := by
    rw [← castOne hq, checkPowMod_spec q 15 b e 1 (lt_of_le_of_lt he hs),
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

private theorem prime21023 : Nat.Prime 21023 := by
  refine lucasStep (by decide) (by decide) 5 (by decide) ?_
  intro r hr hd
  have hf : 21023 - 1 = 2 * 23 * 457 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 23 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 457 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime18521 : Nat.Prime 18521 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 18521 - 1 = 2 * 2 * 2 * 5 * 463 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 5 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 463 by norm_num)] at hd
  rcases hd with ((((h | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime16673 : Nat.Prime 16673 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 16673 - 1 = 2 * 2 * 2 * 2 * 2 * 521 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 521 by norm_num)] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime11903 : Nat.Prime 11903 := by
  refine lucasStep (by decide) (by decide) 5 (by decide) ?_
  intro r hr hd
  have hf : 11903 - 1 = 2 * 11 * 541 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 11 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 541 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime25037 : Nat.Prime 25037 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 25037 - 1 = 2 * 2 * 11 * 569 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 11 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 569 by norm_num)] at hd
  rcases hd with (((h | h) | h) | h) <;> subst r <;> decide

/- The lower bound threaded through the list certifies strict ordering. -/

private def checkRoots (q n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, r :: rs =>
    decide (lo < r ∧ r < q ∧ r ^ n % q = 1 ∧ (r + 1) ^ n % q ≠ 1) &&
      checkRoots q n r rs

private theorem checkRoots_spec {q n lo : ℕ} {rs : List ℕ}
    (h : checkRoots q n lo rs = true) :
    rs.Nodup ∧ ∀ r ∈ rs, lo < r ∧ r < q ∧ r ^ n % q = 1 ∧ (r + 1) ^ n % q ≠ 1 := by
  induction rs generalizing lo with
  | nil => simp
  | cons a rs ih =>
    rw [checkRoots, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hne, ht⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun ha => (lt_irrefl a) (ht a ha).1, hne⟩, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact ⟨lt_trans h.1.1 (ht r hr).1, (ht r hr).2⟩

private theorem certify (p n q : ℕ) (rs : List ℕ) (hq : q.Prime)
    (hm : p * n = q - 1) (hn : 0 < n) (hl : rs.length = n)
    (hp : p ^ n % q ≠ 1) (hc : checkRoots q n 0 rs = true) : Auxiliary p := by
  let : Fact q.Prime := ⟨hq⟩
  have test (x : ℕ) : (x : ZMod q) ^ n = 1 ↔ x ^ n % q = 1 := by
    rw [← Nat.cast_pow, castOne hq.one_lt]
  refine ⟨n, q, hq, hm, hn, fun h => hp ((test p).mp h), ?_⟩
  obtain ⟨hnd, hr⟩ := checkRoots_spec hc
  let f : ℕ → ZMod q := fun x => x
  let s := rs.toFinset.image f
  let u := (Polynomial.nthRoots n (1 : ZMod q)).toFinset
  have mem (t : ZMod q) : t ∈ u ↔ t ^ n = 1 := by
    simp only [u, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
  have inj : Set.InjOn f (↑rs.toFinset : Set ℕ) := by
    intro x hx y hy hxy
    have hxq := (hr x (List.mem_toFinset.mp hx)).2.1
    have hyq := (hr y (List.mem_toFinset.mp hy)).2.1
    have hv := congrArg (fun t : ZMod q => t.val) hxy
    simpa only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hxq, Nat.mod_eq_of_lt hyq] using hv
  have hs : s.card = n := by
    rw [Finset.card_image_iff.mpr inj, List.toFinset_card_of_nodup hnd, hl]
  have hu : u.card ≤ n := by
    calc
      u.card ≤ (Polynomial.nthRoots n (1 : ZMod q)).card := by
        apply Multiset.toFinset_card_le
      _ ≤ n := by apply Polynomial.card_nthRoots
  have sub : s ⊆ u := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact (mem _).mpr ((test x).mpr (hr x (List.mem_toFinset.mp hx)).2.2.1)
  have eq : s = u := Finset.eq_of_subset_of_card_le sub (hu.trans hs.ge)
  intro t ht
  have hts : t ∈ s := by rwa [eq, mem]
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hts
  intro h
  apply (hr x (List.mem_toFinset.mp hx)).2.2.2
  apply (test (x + 1)).mp
  rw [Nat.cast_add, Nat.cast_one]
  exact h

private theorem aux457 : Auxiliary 457 := by
  exact certify 457 46 21023
    [1, 273, 783, 919, 1389, 1960, 3422, 3529, 3641, 3847, 4036, 4795, 5609, 5912, 6738, 7137,
     8225, 8632, 9036, 9194, 9505, 9563, 10473, 10550, 11460, 11518, 11829, 11987, 12391,
     12798, 13886, 14285, 15111, 15414, 16228, 16987, 17176, 17382, 17494, 17601, 19063,
     19634, 20104, 20240, 20750, 21022]
    prime21023 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux461 : Auxiliary 461 := by
  exact certify 461 20 9221
    [1, 270, 868, 2698, 3300, 3331, 3437, 3835, 4086, 4288, 4933, 5135, 5386, 5784, 5890,
     5921, 6523, 8353, 8951, 9220]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux463 : Auxiliary 463 := by
  exact certify 463 40 18521
    [1, 70, 1904, 2029, 3019, 3330, 3595, 3633, 3677, 4900, 4984, 5179, 6138, 6666, 6784,
     7599, 7644, 7673, 7890, 8899, 9622, 10631, 10848, 10877, 10922, 11737, 11855, 12383,
     13342, 13537, 13621, 14844, 14888, 14926, 15191, 15502, 16492, 16617, 18451, 18520]
    prime18521 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux467 : Auxiliary 467 := by
  exact certify 467 20 9341
    [1, 1805, 1984, 2233, 2320, 2638, 2832, 3517, 3695, 4594, 4747, 5646, 5824, 6509, 6703,
     7021, 7108, 7357, 7536, 9340]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux479 : Auxiliary 479 := by
  exact certify 479 8 3833
    [1, 19, 361, 807, 3026, 3472, 3814, 3832]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux487 : Auxiliary 487 := by
  exact certify 487 4 1949
    [1, 589, 1360, 1948]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux491 : Auxiliary 491 := by
  exact certify 491 2 983
    [1, 982]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux499 : Auxiliary 499 := by
  exact certify 499 4 1997
    [1, 412, 1585, 1996]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux503 : Auxiliary 503 := by
  exact certify 503 14 7043
    [1, 153, 666, 2280, 2808, 3296, 3310, 3733, 3747, 4235, 4763, 6377, 6890, 7042]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux509 : Auxiliary 509 := by
  exact certify 509 2 1019
    [1, 1018]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux521 : Auxiliary 521 := by
  exact certify 521 32 16673
    [1, 310, 604, 1504, 1954, 1990, 3567, 3651, 3837, 3938, 4368, 5352, 5512, 5687, 8074,
     8180, 8493, 8599, 10986, 11161, 11321, 12305, 12735, 12836, 13022, 13106, 14683, 14719,
     15169, 16069, 16363, 16672]
    prime16673 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux523 : Auxiliary 523 := by
  exact certify 523 10 5231
    [1, 91, 307, 1782, 2181, 3050, 3449, 4924, 5140, 5230]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux541 : Auxiliary 541 := by
  exact certify 541 22 11903
    [1, 643, 796, 2475, 2732, 2757, 3156, 3577, 4420, 4968, 5798, 6105, 6935, 7483, 8326,
     8747, 9146, 9171, 9428, 11107, 11260, 11902]
    prime11903 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux547 : Auxiliary 547 := by
  exact certify 547 10 5471
    [1, 905, 1074, 1625, 1868, 3603, 3846, 4397, 4566, 5470]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux557 : Auxiliary 557 := by
  exact certify 557 8 4457
    [1, 420, 711, 1880, 2577, 3746, 4037, 4456]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux563 : Auxiliary 563 := by
  exact certify 563 14 7883
    [1, 439, 1299, 2685, 3529, 3720, 3735, 4148, 4163, 4354, 5198, 6584, 7444, 7882]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux569 : Auxiliary 569 := by
  exact certify 569 44 25037
    [1, 478, 1488, 1651, 2112, 2405, 3062, 3151, 3232, 3958, 4930, 5395, 5809, 6027, 6769,
     7398, 8056, 9117, 10228, 10888, 11490, 12006, 13031, 13547, 14149, 14809, 15920, 16981,
     17639, 18268, 19010, 19228, 19642, 20107, 21079, 21805, 21886, 21975, 22632, 22925,
     23386, 23549, 24559, 25036]
    prime25037 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux571 : Auxiliary 571 := by
  exact certify 571 10 5711
    [1, 998, 1020, 1402, 2290, 3421, 4309, 4691, 4713, 5710]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux577 : Auxiliary 577 := by
  exact certify 577 4 2309
    [1, 688, 1621, 2308]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux587 : Auxiliary 587 := by
  exact certify 587 14 8219
    [1, 663, 846, 1500, 2006, 3274, 3962, 4257, 4945, 6213, 6719, 7373, 7556, 8218]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux593 : Auxiliary 593 := by
  exact certify 593 2 1187
    [1, 1186]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux599 : Auxiliary 599 := by
  exact certify 599 8 4793
    [1, 192, 1373, 1480, 3313, 3420, 4601, 4792]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private def band : List ℕ :=
  [457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
   523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private theorem cover {p : ℕ} (lo : 450 < p) (hi : p ≤ 600) (hp : p.Prime) :
    p ∈ band := by
  let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
  let test (k : ℕ) := ds.any (fun d => decide (1 < d ∧ d < k ∧ d ∣ k)) ||
    decide (k ∈ band)
  have block (a : ℕ) (ha : a ≤ p) (hb : p < a + 75)
      (h : (List.range 75).all (fun i => test (i + a)) = true) : test p = true := by
    have hm : p - a ∈ List.range 75 := List.mem_range.mpr (by omega)
    have ht : test (p - a + a) = true := List.all_eq_true.mp h _ hm
    rwa [Nat.sub_add_cancel ha] at ht
  have ht : test p = true := by
    by_cases h : p < 526
    · apply block 451 lo h
      dsimp only [test, ds]
      decide
    · apply block 526 (by omega) (by omega)
      dsimp only [test, ds]
      decide
  unfold test at ht
  rcases Bool.or_eq_true_iff.mp ht with hd | hmem
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hd
    obtain ⟨hd1, hdp, hdv⟩ := of_decide_eq_true hd
    exact (((Nat.dvd_prime hp).mp hdv).elim hd1.ne' hdp.ne).elim
  · exact of_decide_eq_true hmem

private theorem inBand {p : ℕ} (lo : 450 < p) (hi : p ≤ 600) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp
  simp only [band, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact aux457
  · exact aux461
  · exact aux463
  · exact aux467
  · exact aux479
  · exact aux487
  · exact aux491
  · exact aux499
  · exact aux503
  · exact aux509
  · exact aux521
  · exact aux523
  · exact aux541
  · exact aux547
  · exact aux557
  · exact aux563
  · exact aux569
  · exact aux571
  · exact aux577
  · exact aux587
  · exact aux593
  · exact aux599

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

end Germain450

open Germain450 in
theorem OMA.solution :
    OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p x y z lo _ hi hp _ _ _ _ _ _ hxy hxz hyz _ px py pz he
  have ho := hp.odd_of_ne_two (by omega)
  have hs : (x : ℤ) ^ p + (y : ℤ) ^ p + (-(z : ℤ)) ^ p = 0 := by
    have h : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast he
    rw [ho.neg_pow, h, add_neg_cancel]
  exact germain hp ho (inBand lo hi hp) hs (by simpa using hxy)
    (by simpa using hyz) (by simpa using hxz.symm)
    (by simpa using px) (by simpa using py) (by simpa using pz)
