import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
-- Credit: @Qwert-ly

/-! Sophie Germain's auxiliary prime argument for the first case, for 1200 < p ≤ 2400. -/

namespace Germain1200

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

private theorem lucasStep {q : ℕ} [NeZero q] (hq : 1 < q) (hs : q < 2 ^ 18) (b : ℕ)
    (h : checkPowMod q 18 b (q - 1) 1 % q = 1)
    (hd : ∀ r : ℕ, r.Prime → r ∣ q - 1 →
      checkPowMod q 18 b ((q - 1) / r) 1 % q ≠ 1) : q.Prime := by
  have test (e : ℕ) (he : e ≤ q) :
      (b : ZMod q) ^ e = 1 ↔ checkPowMod q 18 b e 1 % q = 1 := by
    rw [← castOne hq, checkPowMod_spec q 18 b e 1 (lt_of_le_of_lt he hs),
      Nat.cast_one, one_mul]
  have ha : (b : ZMod q) ^ (q - 1) = 1 := (test _ (Nat.sub_le q 1)).mpr h
  have hb : ∀ r : ℕ, r.Prime → r ∣ q - 1 → (b : ZMod q) ^ ((q - 1) / r) ≠ 1 := by
    intro r hr hdv he
    exact hd r hr hdv ((test _ ((Nat.div_le_self _ _).trans (Nat.sub_le q 1))).mp he)
  exact lucas_primality q (b : ZMod q) ha hb

-- The listed factors are distinct in the data. A sixth power suffices to
-- restore all multiplicities, including the factor 64 in one of the rows.
private theorem factor_mem {s : ℕ} (hs : s.Prime) {ds : List ℕ}
    (pr : ∀ d ∈ ds, Nat.Prime d) (hd : s ∣ ds.prod) : s ∈ ds := by
  induction ds with
  | nil =>
    rw [List.prod_nil] at hd
    exact (hs.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons a ds ih =>
    rw [List.prod_cons, hs.dvd_mul] at hd
    apply List.mem_cons.mpr
    rcases hd with ha | ht
    · have pa := pr a (List.mem_cons.mpr (Or.inl rfl))
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs pa).mp ha)
    · exact Or.inr (ih (fun d h => pr d (List.mem_cons.mpr (Or.inr h))) ht)

private def checkLucas (p q g : ℕ) (ds : List ℕ) : Bool :=
  decide (1 < q ∧ q < 2 ^ 18 ∧ q - 1 ∣ ds.prod ^ 6 ∧
    checkPowMod q 18 g (q - 1) 1 % q = 1) &&
  ds.all (fun d => decide ((d = p ∨ d.Prime) ∧
    checkPowMod q 18 g ((q - 1) / d) 1 % q ≠ 1))

private theorem checkLucas_spec {p q g : ℕ} {ds : List ℕ} (hp : p.Prime)
    (h : checkLucas p q g ds = true) : q.Prime := by
  rw [checkLucas, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hq, hs, hd, hg⟩, tests⟩ := h
  have pr (d : ℕ) (hm : d ∈ ds) : d.Prime := by
    rcases (of_decide_eq_true (tests d hm)).1 with e | he
    · exact e.symm ▸ hp
    · exact he
  have : NeZero q := ⟨by omega⟩
  refine lucasStep hq hs g hg ?_
  intro s hprime hdiv
  have hm := factor_mem hprime pr (hprime.dvd_of_dvd_pow (dvd_trans hdiv hd))
  exact (of_decide_eq_true (tests s hm)).2

/- Walk around the subgroup, starting at 1. At each step a is the current
power of r and n is the number of steps left. Only the starting point
may be 1 before the final return. -/

private def checkCycle (q k r : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (a % q = 1)
  | n + 1, a =>
    decide ((n + 1 = k ∨ a % q ≠ 1) ∧
      checkPowMod q 7 (a + 1) k 1 % q ≠ 1) &&
    checkCycle q k r n (a * r % q)

private theorem checkCycle_spec {q k r : ℕ} [NeZero q] (hq : 1 < q) (hk : k < 2 ^ 7)
    (n i a : ℕ) (hi : i + n = k) (ha : (a : ZMod q) = (r : ZMod q) ^ i)
    (h : checkCycle q k r n a = true) :
    (r : ZMod q) ^ k = 1 ∧
    ∀ j : ℕ, i ≤ j → j < k →
      (0 < j → (r : ZMod q) ^ j ≠ 1) ∧ ((r : ZMod q) ^ j + 1) ^ k ≠ 1 := by
  induction n generalizing i a with
  | zero =>
    rw [checkCycle, decide_eq_true_eq] at h
    have e : i = k := by omega
    refine ⟨?_, ?_⟩
    · rw [← e, ← ha, castOne hq]
      exact h
    · intro j hj hjk
      omega
  | succ n ih =>
    rw [checkCycle, Bool.and_eq_true, decide_eq_true_eq] at h
    have hn : ((a * r % q : ℕ) : ZMod q) = (r : ZMod q) ^ (i + 1) := by
      rw [castMod, Nat.cast_mul, ha, pow_succ]
    obtain ⟨hend, tail⟩ := ih (i + 1) (a * r % q) (by omega) hn h.2
    refine ⟨hend, ?_⟩
    intro j hij hj
    rcases eq_or_lt_of_le hij with e | e
    · subst j
      constructor
      · intro hpos heq
        exact (h.1.1.resolve_left (by omega)) ((castOne hq a).mp (ha.trans heq))
      · intro heq
        apply h.1.2
        rw [← castOne hq, checkPowMod_spec q 7 (a + 1) k 1 hk,
          Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_one, ha]
        exact heq
    · exact tail j e hj

-- The k powers are distinct roots. The polynomial root bound makes this
-- a complete enumeration, so the consecutive-root test applies to every t.
private theorem allRoots {q k : ℕ} [Fact q.Prime] (hk : 0 < k) (r : ZMod q)
    (hr : r ^ k = 1)
    (test : ∀ i : ℕ, i < k → (0 < i → r ^ i ≠ 1) ∧ (r ^ i + 1) ^ k ≠ 1) :
    ∀ t : ZMod q, t ^ k = 1 → (t + 1) ^ k ≠ 1 := by
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_pow hk.ne'] at hr
    exact zero_ne_one hr
  have sep (i j : ℕ) (hij : i < j) (hj : j < k) (he : r ^ i = r ^ j) : False := by
    apply (test (j - i) (by omega)).1 (by omega)
    apply mul_left_cancel₀ (pow_ne_zero i hr0)
    rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, he]
  let f : ℕ → ZMod q := fun i => r ^ i
  let s := (Finset.range k).image f
  let u := (Polynomial.nthRoots k (1 : ZMod q)).toFinset
  have inj : Set.InjOn f (↑(Finset.range k) : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (sep i j h (Finset.mem_range.mp hj) he).elim
    · exact h
    · exact (sep j i h (Finset.mem_range.mp hi) he.symm).elim
  have hs : s.card = k := by
    rw [Finset.card_image_iff.mpr inj, Finset.card_range]
  have hu : u.card ≤ k := by
    calc
      u.card ≤ (Polynomial.nthRoots k (1 : ZMod q)).card := by
        apply Multiset.toFinset_card_le
      _ ≤ k := by apply Polynomial.card_nthRoots
  have mem (t : ZMod q) : t ∈ u ↔ t ^ k = 1 := by
    simp only [u, Multiset.mem_toFinset, Polynomial.mem_nthRoots hk]
  have sub : s ⊆ u := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    apply (mem _).mpr
    change (r ^ i) ^ k = 1
    rw [← pow_mul, mul_comm i k, pow_mul, hr, one_pow]
  have eq : s = u := Finset.eq_of_subset_of_card_le sub (hu.trans hs.ge)
  intro t ht
  have hts : t ∈ s := by rwa [eq, mem]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hts
  exact (test i (Finset.mem_range.mp hi)).2

/- Each row records p, k, a generator of the k-th roots, a Lucas witness,
and the prime divisors of k * p. The primality of p comes from the goal. -/

private abbrev Row := ℕ × ℕ × ℕ × ℕ × List ℕ

private def checkRow (row : Row) : Bool :=
  let (p, k, r, g, ds) := row
  let q := k * p + 1
  checkLucas p q g ds &&
    (decide (0 < k ∧ k < 2 ^ 7 ∧ checkPowMod q 7 p k 1 % q ≠ 1) &&
      checkCycle q k r k 1)

private theorem checkRow_spec (row : Row) (hp : row.1.Prime)
    (h : checkRow row = true) : Auxiliary row.1 := by
  rcases row with ⟨p, k, r, g, ds⟩
  let q := k * p + 1
  change (checkLucas p q g ds &&
    (decide (0 < k ∧ k < 2 ^ 7 ∧ checkPowMod q 7 p k 1 % q ≠ 1) &&
      checkCycle q k r k 1)) = true at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, ⟨hk, hs, hout⟩, hc⟩ := h
  have hq := checkLucas_spec hp hl
  have : Fact q.Prime := ⟨hq⟩
  have hm : p * k = q - 1 := (Nat.mul_comm p k).trans (Nat.add_sub_cancel (k * p) 1).symm
  refine ⟨k, q, hq, hm, hk, ?_, ?_⟩
  · intro he
    apply hout
    rw [← castOne hq.one_lt, checkPowMod_spec q 7 p k 1 hs, Nat.cast_one, one_mul]
    exact he
  · have ha : ((1 : ℕ) : ZMod q) = (r : ZMod q) ^ 0 := by rw [Nat.cast_one, pow_zero]
    obtain ⟨hr, tests⟩ := checkCycle_spec hq.one_lt hs k 0 1 (Nat.zero_add k) ha hc
    exact allRoots hk (r : ZMod q) hr (fun i => tests i (Nat.zero_le i))

-- The comments give the modulus and the residue of p^k for
-- cross-checking. The checker computes both directly from each row.
private def rows1 : List Row :=
  [(1201, 10, 383, 2, [2, 5, 1201]),          -- q =  12011, p^k % q = 4853
   (1213, 22, 23219, 5, [2, 11, 1213]),       -- q =  26687, p^k % q = 21518
   (1217, 26, 25375, 2, [2, 13, 1217]),       -- q =  31643, p^k % q = 8841
   (1223, 2, 2446, 5, [2, 1223]),             -- q =   2447, p^k % q = 612
   (1229, 2, 2458, 2, [2, 1229]),             -- q =   2459, p^k % q = 615
   (1231, 16, 9327, 3, [2, 1231]),            -- q =  19697, p^k % q = 6027
   (1237, 16, 3714, 3, [2, 1237]),            -- q =  19793, p^k % q = 14195
   (1249, 10, 12192, 2, [2, 5, 1249]),        -- q =  12491, p^k % q = 8243
   (1259, 14, 11541, 2, [2, 7, 1259]),        -- q =  17627, p^k % q = 11525
   (1277, 20, 6719, 2, [2, 5, 1277]),         -- q =  25541, p^k % q = 9223
   (1279, 10, 4121, 7, [2, 5, 1279]),         -- q =  12791, p^k % q = 11145
   (1283, 26, 3764, 7, [2, 13, 1283]),        -- q =  33359, p^k % q = 29914
   (1289, 2, 2578, 2, [2, 1289]),             -- q =   2579, p^k % q = 645
   (1291, 10, 698, 23, [2, 5, 1291]),         -- q =  12911, p^k % q = 7327
   (1297, 4, 2743, 2, [2, 1297]),             -- q =   5189, p^k % q = 2331
   (1301, 20, 19703, 2, [2, 5, 1301]),        -- q =  26021, p^k % q = 23860
   (1303, 16, 17144, 3, [2, 1303]),           -- q =  20849, p^k % q = 14008
   (1307, 8, 499, 3, [2, 1307]),              -- q =  10457, p^k % q = 10055
   (1319, 32, 18289, 3, [2, 1319]),           -- q =  42209, p^k % q = 21145
   (1321, 22, 7058, 10, [2, 11, 1321]),       -- q =  29063, p^k % q = 27028
   (1327, 4, 1804, 2, [2, 1327]),             -- q =   5309, p^k % q = 2219
   (1361, 8, 7057, 3, [2, 1361]),             -- q =  10889, p^k % q = 2279
   (1367, 8, 4285, 3, [2, 1367]),             -- q =  10937, p^k % q = 7317
   (1373, 44, 53130, 2, [2, 11, 1373]),       -- q =  60413, p^k % q = 37513
   (1381, 28, 4800, 2, [2, 7, 1381]),         -- q =  38669, p^k % q = 28615
   (1399, 70, 26401, 2, [2, 5, 7, 1399])]     -- q =  97931, p^k % q = 67398

private theorem rows1_ok : rows1.all checkRow = true := by
  decide +kernel

private def rows2 : List Row :=
  [(1409, 2, 2818, 2, [2, 1409]),             -- q =   2819, p^k % q = 705
   (1423, 4, 1193, 2, [2, 1423]),             -- q =   5693, p^k % q = 5226
   (1427, 14, 17487, 2, [2, 7, 1427]),        -- q =  19979, p^k % q = 17183
   (1429, 4, 3301, 2, [2, 1429]),             -- q =   5717, p^k % q = 67
   (1433, 14, 17398, 5, [2, 7, 1433]),        -- q =  20063, p^k % q = 18737
   (1439, 2, 2878, 7, [2, 1439]),             -- q =   2879, p^k % q = 720
   (1447, 34, 35310, 13, [2, 17, 1447]),      -- q =  49199, p^k % q = 18110
   (1451, 2, 2902, 5, [2, 1451]),             -- q =   2903, p^k % q = 726
   (1453, 4, 796, 2, [2, 1453]),              -- q =   5813, p^k % q = 2248
   (1459, 10, 7555, 11, [2, 5, 1459]),        -- q =  14591, p^k % q = 750
   (1471, 16, 18315, 3, [2, 1471]),           -- q =  23537, p^k % q = 22876
   (1481, 2, 2962, 2, [2, 1481]),             -- q =   2963, p^k % q = 741
   (1483, 10, 11373, 11, [2, 5, 1483]),       -- q =  14831, p^k % q = 2426
   (1487, 8, 2399, 3, [2, 1487]),             -- q =  11897, p^k % q = 6931
   (1489, 10, 2055, 2, [2, 5, 1489]),         -- q =  14891, p^k % q = 3066
   (1493, 14, 1192, 5, [2, 7, 1493]),         -- q =  20903, p^k % q = 8719
   (1499, 2, 2998, 17, [2, 1499]),            -- q =   2999, p^k % q = 750
   (1511, 2, 3022, 5, [2, 1511]),             -- q =   3023, p^k % q = 756
   (1523, 14, 10416, 5, [2, 7, 1523]),        -- q =  21323, p^k % q = 16673
   (1531, 52, 39379, 2, [2, 13, 1531]),       -- q =  79613, p^k % q = 66030
   (1543, 4, 2447, 2, [2, 1543]),             -- q =   6173, p^k % q = 4895
   (1549, 4, 2007, 2, [2, 1549]),             -- q =   6197, p^k % q = 5495
   (1553, 32, 15122, 3, [2, 1553]),           -- q =  49697, p^k % q = 28177
   (1559, 2, 3118, 7, [2, 1559]),             -- q =   3119, p^k % q = 780
   (1567, 4, 1523, 2, [2, 1567]),             -- q =   6269, p^k % q = 1053
   (1571, 8, 999, 3, [2, 1571]),              -- q =  12569, p^k % q = 854
   (1579, 4, 1963, 2, [2, 1579]),             -- q =   6317, p^k % q = 5404
   (1583, 2, 3166, 5, [2, 1583]),             -- q =   3167, p^k % q = 792
   (1597, 4, 4297, 2, [2, 1597]),             -- q =   6389, p^k % q = 4068
   (1601, 2, 3202, 2, [2, 1601])]             -- q =   3203, p^k % q = 801

private theorem rows2_ok : rows2.all checkRow = true := by
  decide +kernel

private def rows3 : List Row :=
  [(1607, 20, 18647, 2, [2, 5, 1607]),        -- q =  32141, p^k % q = 7078
   (1609, 10, 7837, 6, [2, 5, 1609]),         -- q =  16091, p^k % q = 13489
   (1613, 20, 13984, 2, [2, 5, 1613]),        -- q =  32261, p^k % q = 5445
   (1619, 8, 12269, 3, [2, 1619]),            -- q =  12953, p^k % q = 5869
   (1621, 28, 170, 2, [2, 7, 1621]),          -- q =  45389, p^k % q = 45095
   (1627, 28, 44779, 3, [2, 7, 1627]),        -- q =  45557, p^k % q = 40983
   (1637, 38, 47719, 5, [2, 19, 1637]),       -- q =  62207, p^k % q = 58998
   (1657, 16, 16837, 3, [2, 1657]),           -- q =  26513, p^k % q = 14650
   (1663, 4, 752, 2, [2, 1663]),              -- q =   6653, p^k % q = 4444
   (1667, 8, 4831, 3, [2, 1667]),             -- q =  13337, p^k % q = 1151
   (1669, 10, 1439, 6, [2, 5, 1669]),         -- q =  16691, p^k % q = 12050
   (1693, 10, 16711, 2, [2, 5, 1693]),        -- q =  16931, p^k % q = 615
   (1697, 8, 6865, 3, [2, 1697]),             -- q =  13577, p^k % q = 429
   (1699, 22, 12252, 2, [2, 11, 1699]),       -- q =  37379, p^k % q = 19969
   (1709, 50, 71571, 2, [2, 5, 1709]),        -- q =  85451, p^k % q = 46997
   (1721, 20, 8144, 2, [2, 5, 1721]),         -- q =  34421, p^k % q = 7517
   (1723, 10, 1749, 13, [2, 5, 1723]),        -- q =  17231, p^k % q = 748
   (1733, 2, 3466, 2, [2, 1733]),             -- q =   3467, p^k % q = 867
   (1741, 22, 37400, 5, [2, 11, 1741]),       -- q =  38303, p^k % q = 38283
   (1747, 10, 7484, 11, [2, 5, 1747]),        -- q =  17471, p^k % q = 9339
   (1753, 4, 2480, 2, [2, 1753]),             -- q =   7013, p^k % q = 4027
   (1759, 22, 27945, 2, [2, 11, 1759]),       -- q =  38699, p^k % q = 34120
   (1777, 4, 304, 2, [2, 1777]),              -- q =   7109, p^k % q = 6748
   (1783, 22, 4007, 2, [2, 11, 1783]),        -- q =  39227, p^k % q = 17883
   (1787, 104, 105390, 3, [2, 13, 1787]),     -- q = 185849, p^k % q = 116851
   (1789, 10, 13388, 2, [2, 5, 1789])]        -- q =  17891, p^k % q = 7016

private theorem rows3_ok : rows3.all checkRow = true := by
  decide +kernel

private def rows4 : List Row :=
  [(1801, 16, 24525, 3, [2, 1801]),           -- q =  28817, p^k % q = 13766
   (1811, 2, 3622, 5, [2, 1811]),             -- q =   3623, p^k % q = 906
   (1823, 14, 2882, 2, [2, 7, 1823]),         -- q =  25523, p^k % q = 23222
   (1831, 10, 12345, 13, [2, 5, 1831]),       -- q =  18311, p^k % q = 12746
   (1847, 26, 32652, 5, [2, 13, 1847]),       -- q =  48023, p^k % q = 33453
   (1861, 40, 65471, 3, [2, 5, 1861]),        -- q =  74441, p^k % q = 35936
   (1867, 10, 18606, 7, [2, 5, 1867]),        -- q =  18671, p^k % q = 5895
   (1871, 8, 3847, 3, [2, 1871]),             -- q =  14969, p^k % q = 10463
   (1873, 10, 14744, 2, [2, 5, 1873]),        -- q =  18731, p^k % q = 5261
   (1877, 8, 4810, 3, [2, 1877]),             -- q =  15017, p^k % q = 7213
   (1879, 4, 4108, 2, [2, 1879]),             -- q =   7517, p^k % q = 323
   (1889, 2, 3778, 2, [2, 1889]),             -- q =   3779, p^k % q = 945
   (1901, 2, 3802, 2, [2, 1901]),             -- q =   3803, p^k % q = 951
   (1907, 14, 19063, 2, [2, 7, 1907]),        -- q =  26699, p^k % q = 11347
   (1913, 14, 25739, 5, [2, 7, 1913]),        -- q =  26783, p^k % q = 25703
   (1931, 2, 3862, 5, [2, 1931]),             -- q =   3863, p^k % q = 966
   (1933, 46, 57429, 23, [2, 23, 1933]),      -- q =  88919, p^k % q = 331
   (1949, 68, 115027, 2, [2, 17, 1949]),      -- q = 132533, p^k % q = 39955
   (1951, 22, 33820, 2, [2, 11, 1951]),       -- q =  42923, p^k % q = 1993
   (1973, 2, 3946, 2, [2, 1973]),             -- q =   3947, p^k % q = 987
   (1979, 20, 24904, 2, [2, 5, 1979]),        -- q =  39581, p^k % q = 2274
   (1987, 4, 679, 2, [2, 1987]),              -- q =   7949, p^k % q = 1832
   (1993, 34, 30838, 2, [2, 17, 1993]),       -- q =  67763, p^k % q = 6884
   (1997, 44, 64648, 2, [2, 11, 1997]),       -- q =  87869, p^k % q = 48003
   (1999, 10, 14636, 11, [2, 5, 1999]),       -- q =  19991, p^k % q = 19142
   (2003, 2, 4006, 5, [2, 2003])]             -- q =   4007, p^k % q = 1002

private theorem rows4_ok : rows4.all checkRow = true := by
  decide +kernel

private def rows5 : List Row :=
  [(2011, 46, 48998, 2, [2, 23, 2011]),       -- q =  92507, p^k % q = 28894
   (2017, 4, 5337, 2, [2, 2017]),             -- q =   8069, p^k % q = 5642
   (2027, 8, 2786, 3, [2, 2027]),             -- q =  16217, p^k % q = 3668
   (2029, 4, 6384, 2, [2, 2029]),             -- q =   8117, p^k % q = 3139
   (2039, 2, 4078, 11, [2, 2039]),            -- q =   4079, p^k % q = 1020
   (2053, 46, 33565, 7, [2, 23, 2053]),       -- q =  94439, p^k % q = 83081
   (2063, 2, 4126, 5, [2, 2063]),             -- q =   4127, p^k % q = 1032
   (2069, 2, 4138, 2, [2, 2069]),             -- q =   4139, p^k % q = 1035
   (2081, 8, 6800, 3, [2, 2081]),             -- q =  16649, p^k % q = 10951
   (2083, 16, 26558, 3, [2, 2083]),           -- q =  33329, p^k % q = 25303
   (2087, 68, 67167, 2, [2, 17, 2087]),       -- q = 141917, p^k % q = 122543
   (2089, 22, 39059, 7, [2, 11, 2089]),       -- q =  45959, p^k % q = 19578
   (2099, 14, 11582, 2, [2, 7, 2099]),        -- q =  29387, p^k % q = 7233
   (2111, 8, 15416, 3, [2, 2111]),            -- q =  16889, p^k % q = 6156
   (2113, 16, 24169, 3, [2, 2113]),           -- q =  33809, p^k % q = 9609
   (2129, 2, 4258, 2, [2, 2129]),             -- q =   4259, p^k % q = 1065
   (2131, 28, 20372, 2, [2, 7, 2131]),        -- q =  59669, p^k % q = 45329
   (2137, 64, 56373, 3, [2, 2137]),           -- q = 136769, p^k % q = 51834
   (2141, 2, 4282, 2, [2, 2141]),             -- q =   4283, p^k % q = 1071
   (2143, 4, 6378, 2, [2, 2143]),             -- q =   8573, p^k % q = 1440
   (2153, 32, 68518, 3, [2, 2153]),           -- q =  68897, p^k % q = 56691
   (2161, 10, 3872, 2, [2, 5, 2161]),         -- q =  21611, p^k % q = 12100
   (2179, 22, 36497, 2, [2, 11, 2179]),       -- q =  47939, p^k % q = 26942
   (2203, 10, 13962, 7, [2, 5, 2203]),        -- q =  22031, p^k % q = 1592
   (2207, 8, 3822, 3, [2, 2207]),             -- q =  17657, p^k % q = 6260
   (2213, 14, 22599, 5, [2, 7, 2213])]        -- q =  30983, p^k % q = 15830

private theorem rows5_ok : rows5.all checkRow = true := by
  decide +kernel

private def rows6 : List Row :=
  [(2221, 16, 21558, 3, [2, 2221]),           -- q =  35537, p^k % q = 7690
   (2237, 14, 1372, 7, [2, 7, 2237]),         -- q =  31319, p^k % q = 22070
   (2239, 10, 5096, 13, [2, 5, 2239]),        -- q =  22391, p^k % q = 2058
   (2243, 32, 42617, 3, [2, 2243]),           -- q =  71777, p^k % q = 21314
   (2251, 10, 22195, 11, [2, 5, 2251]),       -- q =  22511, p^k % q = 15
   (2267, 20, 23655, 2, [2, 5, 2267]),        -- q =  45341, p^k % q = 9036
   (2269, 10, 10743, 2, [2, 5, 2269]),        -- q =  22691, p^k % q = 5439
   (2273, 2, 4546, 2, [2, 2273]),             -- q =   4547, p^k % q = 1137
   (2281, 10, 9639, 6, [2, 5, 2281]),         -- q =  22811, p^k % q = 18540
   (2287, 10, 580, 7, [2, 5, 2287]),          -- q =  22871, p^k % q = 13519
   (2293, 4, 6659, 2, [2, 2293]),             -- q =   9173, p^k % q = 4694
   (2297, 14, 27998, 7, [2, 7, 2297]),        -- q =  32159, p^k % q = 5872
   (2309, 14, 31174, 5, [2, 7, 2309]),        -- q =  32327, p^k % q = 6635
   (2311, 28, 47459, 3, [2, 7, 2311]),        -- q =  64709, p^k % q = 54740
   (2333, 26, 26789, 2, [2, 13, 2333]),       -- q =  60659, p^k % q = 52359
   (2339, 2, 4678, 11, [2, 2339]),            -- q =   4679, p^k % q = 1170
   (2341, 22, 38144, 5, [2, 11, 2341]),       -- q =  51503, p^k % q = 41541
   (2347, 28, 291, 2, [2, 7, 2347]),          -- q =  65717, p^k % q = 60294
   (2351, 2, 4702, 5, [2, 2351]),             -- q =   4703, p^k % q = 1176
   (2357, 14, 14037, 7, [2, 7, 2357]),        -- q =  32999, p^k % q = 29659
   (2371, 22, 4069, 2, [2, 11, 2371]),        -- q =  52163, p^k % q = 11805
   (2377, 34, 69864, 2, [2, 17, 2377]),       -- q =  80819, p^k % q = 51906
   (2381, 56, 88427, 3, [2, 7, 2381]),        -- q = 133337, p^k % q = 21190
   (2383, 4, 7556, 2, [2, 2383]),             -- q =   9533, p^k % q = 8751
   (2389, 40, 5723, 3, [2, 5, 2389]),         -- q =  95561, p^k % q = 2579
   (2393, 2, 4786, 2, [2, 2393]),             -- q =   4787, p^k % q = 1197
   (2399, 2, 4798, 7, [2, 2399])]             -- q =   4799, p^k % q = 1200

private theorem rows6_ok : rows6.all checkRow = true := by
  decide +kernel

private def table : List Row :=
  rows1 ++ (rows2 ++ (rows3 ++ (rows4 ++ (rows5 ++ rows6))))

private theorem table_ok : table.all checkRow = true := by
  simp only [table, List.all_append, rows1_ok, rows2_ok, rows3_ok, rows4_ok, rows5_ok,
    rows6_ok, Bool.and_true]

/- Dispatch. A composite witness always has priority over a table lookup.
The offset just skips rows from earlier intervals. Soundness does not
require either the offsets or the order of the rows to be trusted. -/

private def hasDivisor (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any
    (fun d => decide (1 < d ∧ d < p ∧ p % d = 0))

private def covered (off p : ℕ) : Bool :=
  hasDivisor p || (table.drop off).any (fun row => decide (row.1 = p))

private def checkInterval (start off : ℕ) : Bool :=
  (List.range 150).all (fun i => covered off (i + start))

private theorem interval_spec {start off p : ℕ} (h : checkInterval start off = true)
    (lo : start ≤ p) (hi : p < start + 150) (hp : p.Prime) : Auxiliary p := by
  have hm : p - start ∈ List.range 150 := List.mem_range.mpr (by omega)
  unfold checkInterval at h
  have ht : covered off (p - start + start) = true := List.all_eq_true.mp h _ hm
  rw [Nat.sub_add_cancel lo, covered, Bool.or_eq_true_iff] at ht
  rcases ht with hd | hr
  · unfold hasDivisor at hd
    obtain ⟨d, _, test⟩ := List.any_eq_true.mp hd
    obtain ⟨hd1, hdp, hz⟩ := of_decide_eq_true test
    have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero hz
    exact (((Nat.dvd_prime hp).mp hdv).elim hd1.ne' hdp.ne).elim
  · obtain ⟨row, hrow, test⟩ := List.any_eq_true.mp hr
    have he : row.1 = p := of_decide_eq_true test
    have hm' : row ∈ table := by
      rw [← List.take_append_drop off table]
      exact List.mem_append.mpr (Or.inr hrow)
    subst p
    exact checkRow_spec row hp (List.all_eq_true.mp table_ok row hm')

private theorem band1 : checkInterval 1201 0 = true := by
  decide +kernel

private theorem band2 : checkInterval 1351 21 = true := by
  decide +kernel

private theorem band3 : checkInterval 1501 43 = true := by
  decide +kernel

private theorem band4 : checkInterval 1651 63 = true := by
  decide +kernel

private theorem band5 : checkInterval 1801 82 = true := by
  decide +kernel

private theorem band6 : checkInterval 1951 100 = true := by
  decide +kernel

private theorem band7 : checkInterval 2101 121 = true := by
  decide +kernel

private theorem band8 : checkInterval 2251 138 = true := by
  decide +kernel

private theorem inBand {p : ℕ} (lo : 1200 < p) (hi : p ≤ 2400) (hp : p.Prime) :
    Auxiliary p := by
  rcases lt_or_ge p 1351 with h | l1
  · exact interval_spec band1 lo h hp
  rcases lt_or_ge p 1501 with h | l2
  · exact interval_spec band2 l1 h hp
  rcases lt_or_ge p 1651 with h | l3
  · exact interval_spec band3 l2 h hp
  rcases lt_or_ge p 1801 with h | l4
  · exact interval_spec band4 l3 h hp
  rcases lt_or_ge p 1951 with h | l5
  · exact interval_spec band5 l4 h hp
  rcases lt_or_ge p 2101 with h | l6
  · exact interval_spec band6 l5 h hp
  rcases lt_or_ge p 2251 with h | l7
  · exact interval_spec band7 l6 h hp
  exact interval_spec band8 l7 (Nat.lt_succ_of_le hi) hp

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
    have : Fact r.Prime := ⟨hr⟩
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
  have : Fact q.Prime := ⟨hq⟩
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

end Germain1200

open Germain1200 in
theorem OMA.solution :
    OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p x y z lo hi hp _ _ _ _ _ _ hxy hxz hyz _ px py pz he
  have ho := hp.odd_of_ne_two (by omega)
  have hs : (x : ℤ) ^ p + (y : ℤ) ^ p + (-(z : ℤ)) ^ p = 0 := by
    have h : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast he
    rw [ho.neg_pow, h, add_neg_cancel]
  exact germain hp ho (inBand lo hi hp) hs (by simpa using hxy)
    (by simpa using hyz) (by simpa using hxz.symm)
    (by simpa using px) (by simpa using py) (by simpa using pz)
