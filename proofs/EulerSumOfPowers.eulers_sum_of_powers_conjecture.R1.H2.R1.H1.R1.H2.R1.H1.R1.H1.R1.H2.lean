import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
-- Credit: @Qwert-ly

/-! Sophie Germain's auxiliary prime argument for the first case, for 375 < p ≤ 450. -/

namespace Germain375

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

private theorem prime10613 : Nat.Prime 10613 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 10613 - 1 = 2 * 2 * 7 * 379 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 7 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 379 by norm_num)] at hd
  rcases hd with (((h | h) | h) | h) <;> subst r <;> decide

private theorem prime23747 : Nat.Prime 23747 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 23747 - 1 = 2 * 31 * 383 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 31 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 383 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime14783 : Nat.Prime 14783 := by
  refine lucasStep (by decide) (by decide) 5 (by decide) ?_
  intro r hr hd
  have hf : 14783 - 1 = 2 * 19 * 389 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 19 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 389 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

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

private theorem aux379 : Auxiliary 379 := by
  exact certify 379 28 10613
    [1, 205, 236, 427, 1541, 1908, 2485, 2631, 2745, 2834, 4542, 4685, 5251, 5255, 5358,
     5362, 5928, 6071, 7779, 7868, 7982, 8128, 8705, 9072, 10186, 10377, 10408, 10612]
    prime10613 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux383 : Auxiliary 383 := by
  exact certify 383 62 23747
    [1, 1039, 1216, 1341, 1878, 3196, 3206, 3936, 3988, 4015, 4833, 5020, 5903, 6342, 6346,
     6454, 6491, 7774, 7887, 8172, 8560, 9052, 9159, 9642, 10718, 10870, 10906, 11285, 11376,
     11419, 11554, 12193, 12328, 12371, 12462, 12841, 12877, 13029, 14105, 14588, 14695,
     15187, 15575, 15860, 15973, 17256, 17293, 17401, 17405, 17844, 18727, 18914, 19732,
     19759, 19811, 20541, 20551, 21869, 22406, 22531, 22708, 23746]
    prime23747 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux389 : Auxiliary 389 := by
  exact certify 389 38 14783
    [1, 52, 55, 890, 1744, 1931, 1990, 2704, 2724, 2860, 3025, 3069, 3445, 3762, 4601, 5313,
     5969, 6182, 7222, 7561, 8601, 8814, 9470, 10182, 11021, 11338, 11714, 11758, 11923,
     12059, 12079, 12793, 12852, 13039, 13893, 14728, 14731, 14782]
    prime14783 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux397 : Auxiliary 397 := by
  exact certify 397 16 6353
    [1, 161, 509, 640, 1392, 1460, 1757, 3008, 3345, 4596, 4893, 4961, 5713, 5844, 6192,
     6352]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux401 : Auxiliary 401 := by
  exact certify 401 8 3209
    [1, 22, 484, 1021, 2188, 2725, 3187, 3208]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux409 : Auxiliary 409 := by
  exact certify 409 4 1637
    [1, 316, 1321, 1636]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux419 : Auxiliary 419 := by
  exact certify 419 2 839
    [1, 838]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux421 : Auxiliary 421 := by
  exact certify 421 10 4211
    [1, 790, 872, 1724, 1807, 2404, 2487, 3339, 3421, 4210]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux431 : Auxiliary 431 := by
  exact certify 431 2 863
    [1, 862]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux433 : Auxiliary 433 := by
  exact certify 433 4 1733
    [1, 410, 1323, 1732]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux439 : Auxiliary 439 := by
  exact certify 439 10 4391
    [1, 372, 1236, 1263, 2128, 2263, 3128, 3155, 4019, 4390]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux443 : Auxiliary 443 := by
  exact certify 443 2 887
    [1, 886]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem aux449 : Auxiliary 449 := by
  exact certify 449 8 3593
    [1, 799, 1153, 1439, 2154, 2440, 2794, 3592]
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

private def band : List ℕ :=
  [379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449]

private theorem cover {p : ℕ} (lo : 375 < p) (hi : p ≤ 450) (hp : p.Prime) :
    p ∈ band := by
  let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
  let test (k : ℕ) := decide (k ∈ band) ||
    ds.any (fun d => decide (1 < d ∧ d < k ∧ d ∣ k))
  have h : (List.range 75).all (fun i => test (i + 376)) = true := by
    dsimp only [test, ds]
    decide
  have hm : p - 376 ∈ List.range 75 := List.mem_range.mpr (by omega)
  have ht : test (p - 376 + 376) = true := List.all_eq_true.mp h _ hm
  rw [Nat.sub_add_cancel lo] at ht
  unfold test at ht
  rcases Bool.or_eq_true_iff.mp ht with hmem | hd
  · exact of_decide_eq_true hmem
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hd
    obtain ⟨hd1, hdp, hdv⟩ := of_decide_eq_true hd
    exact (((Nat.dvd_prime hp).mp hdv).elim hd1.ne' hdp.ne).elim

private theorem inBand {p : ℕ} (lo : 375 < p) (hi : p ≤ 450) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp
  simp only [band, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact aux379
  · exact aux383
  · exact aux389
  · exact aux397
  · exact aux401
  · exact aux409
  · exact aux419
  · exact aux421
  · exact aux431
  · exact aux433
  · exact aux439
  · exact aux443
  · exact aux449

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

end Germain375

open Germain375 in
theorem OMA.solution :
    OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p x y z lo hi hp h5 _ _ _ _ _ hxy hxz hyz _ px py pz he
  have ho := hp.odd_of_ne_two (by omega)
  have hs : (x : ℤ) ^ p + (y : ℤ) ^ p + (-(z : ℤ)) ^ p = 0 := by
    have h : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast he
    rw [ho.neg_pow, h, add_neg_cancel]
  exact germain hp ho (inBand lo hi hp) hs (by simpa using hxy)
    (by simpa using hyz) (by simpa using hxz.symm)
    (by simpa using px) (by simpa using py) (by simpa using pz)
