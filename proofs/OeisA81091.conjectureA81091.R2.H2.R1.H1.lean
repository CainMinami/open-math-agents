import OMAReductions.R_OeisA81091_conjectureA81091_R2_H2_R1
import Mathlib

open OeisA81091

private def prothVal (t : ℕ × ℕ × ℕ) : ℕ :=
  2 ^ t.1 + 2 ^ t.2.1 + 1

private def sqMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, p => a % p
  | k + 1, p =>
    let v := sqMod a k p
    (v * v) % p

private lemma sqMod_eq (a k p : ℕ) : sqMod a k p = a ^ (2 ^ k) % p := by
  induction k with
  | zero => simp [sqMod]
  | succ k ih =>
    simp only [sqMod, ih]
    rw [pow_succ, pow_mul, pow_two]
    simp [Nat.mul_mod]

private lemma bits_two_mul_count (m : ℕ) (hm : 0 < m) :
    (2 * m).bits.count true = m.bits.count true := by
  have h : 2 * m = Nat.bit false m := by simp [Nat.bit]
  rw [h, Nat.bits_append_bit m false (fun hm0 => absurd hm0 (Nat.ne_of_gt hm))]
  simp

private lemma bits_pow_two_mul_count (t m : ℕ) (hm : 0 < m) :
    (2 ^ t * m).bits.count true = m.bits.count true := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : 2 ^ (t + 1) * m = 2 * (2 ^ t * m) := by rw [pow_succ']; ring
    rw [hmul, bits_two_mul_count _ (Nat.mul_pos (Nat.two_pow_pos t) hm), ih]

private lemma bits_pow_two_mul_add_one_count (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    (2 ^ k * m + 1).bits.count true = m.bits.count true + 1 := by
  have h1 : 2 ^ k * m + 1 = Nat.bit true (2 ^ (k - 1) * m) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ']
    simp [Nat.bit, Nat.mul_assoc]
  rw [h1, Nat.bits_append_bit _ true (fun _ => rfl)]
  simp [bits_pow_two_mul_count (k - 1) m hm]

private lemma bits_count_three (n i : ℕ) (hi : 0 < i) (hin : i < n) :
    (2 ^ n + 2 ^ i + 1).bits.count true = 3 := by
  have hsplit : 2 ^ n + 2 ^ i + 1 = 2 ^ i * (2 ^ (n - i) + 1) + 1 := by
    have hni : i + (n - i) = n := by omega
    rw [Nat.mul_add, ← pow_add, hni, mul_one]
  rw [hsplit, bits_pow_two_mul_add_one_count i (2 ^ (n - i) + 1) hi (Nat.succ_pos _)]
  have hinner : 2 ^ (n - i) + 1 = 2 ^ (n - i) * 1 + 1 := by simp
  rw [hinner, bits_pow_two_mul_add_one_count (n - i) 1 (by omega) Nat.one_pos]
  decide

private lemma proth_prime (n i a : ℕ) (hi : 0 < i) (hin : i < n) (hproth : n < 2 * i)
    (hwit : (sqMod a (n - 1) (2 ^ n + 2 ^ i + 1) * sqMod a (i - 1) (2 ^ n + 2 ^ i + 1)) %
      (2 ^ n + 2 ^ i + 1) = (2 ^ n + 2 ^ i + 1) - 1) :
    (2 ^ n + 2 ^ i + 1).Prime := by
  set p := 2 ^ n + 2 ^ i + 1
  have hi2 : 2 ≤ i := by omega
  have hp_ge : 13 ≤ p := by
    have h1 : 4 ≤ 2 ^ i := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi2
    have h2 : 8 ≤ 2 ^ n := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hp_odd : p % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
    omega
  have hp_lt : p < (2 ^ i + 1) ^ 2 := by
    have hlt : 2 ^ n < 2 ^ (2 * i) := Nat.pow_lt_pow_right (by omega) hproth
    have hsq : 2 ^ (2 * i) = (2 ^ i) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    dsimp only [p]
    nlinarith [Nat.two_pow_pos i]
  set h := 2 ^ (n - 1) + 2 ^ (i - 1)
  have hmod : a ^ h % p = p - 1 := by
    rw [sqMod_eq, sqMod_eq, ← Nat.mul_mod, ← pow_add] at hwit
    exact hwit
  have hp_dvd_ah : p ∣ a ^ h + 1 := by
    have hdiv := Nat.div_add_mod (a ^ h) p
    rw [hmod] at hdiv
    refine ⟨a ^ h / p + 1, ?_⟩
    rw [Nat.mul_add, mul_one]
    omega
  by_contra hp_not_prime
  set q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_p : q ∣ p := Nat.minFac_dvd p
  have hq_sq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hp_not_prime
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hq_dvd_p
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hq_dvd_ah : q ∣ a ^ h + 1 := dvd_trans hq_dvd_p hp_dvd_ah
  set x : ZMod q := (a : ZMod q)
  have hxh : x ^ h = -1 := by
    have hz : ((a ^ h + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_ah
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hh_pos : 0 < h := Nat.add_pos_left (Nat.two_pow_pos _) _
    have h0 : x ^ h = 0 := by rw [hx0, zero_pow (Nat.ne_of_gt hh_pos)]
    rw [hxh] at h0
    have h10 : (1 : ZMod q) = 0 := by simpa using congrArg Neg.neg h0
    exact one_ne_zero h10
  set u : (ZMod q)ˣ := Units.mk0 x hx_ne
  have huh_ne : u ^ h ≠ 1 := by
    intro h1
    have hval : x ^ h = 1 := by
      have := congrArg Units.val h1
      simpa [u] using this
    rw [hxh] at hval
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        calc (1 : ZMod q) + 1 = (-1) + 1 := by rw [hval]
          _ = 0 := neg_add_cancel 1
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using this
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by omega) hq2
    have hq_ge2 : 2 ≤ q := hq.two_le
    omega
  have hu2h : u ^ (2 * h) = 1 := by
    apply Units.ext
    change x ^ (2 * h) = 1
    rw [Nat.mul_comm, pow_mul, hxh]
    norm_num
  set d := orderOf u
  have hd_dvd_2h : d ∣ 2 * h := orderOf_dvd_of_pow_eq_one hu2h
  have hd_ndvd_h : ¬ d ∣ h := by
    intro hdvd
    exact huh_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  set k := 2 ^ (n - i) + 1
  have hh_eq : h = 2 ^ (i - 1) * k := by
    have hni : (i - 1) + (n - i) = n - 1 := by omega
    dsimp only [h, k]
    rw [Nat.mul_add, ← pow_add, hni, mul_one]
  have h2h_eq : 2 * h = 2 ^ i * k := by
    rw [hh_eq, ← Nat.mul_assoc, ← pow_succ']
    have hi1 : i - 1 + 1 = i := by omega
    rw [hi1]
  have h2i_dvd_d : 2 ^ i ∣ d := by
    set g := Nat.gcd d (2 ^ i)
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (2 ^ i)
    have hg_dvd_2i : g ∣ 2 ^ i := Nat.gcd_dvd_right d (2 ^ i)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd_2i with ⟨t, ht_le, hg_eq⟩
    by_cases hti : t = i
    · rw [hti] at hg_eq
      rwa [← hg_eq]
    · exfalso
      have ht_lt : t < i := by omega
      rcases hg_dvd_d with ⟨m, hm_eq⟩
      have hm_odd : ¬ 2 ∣ m := by
        intro h2m
        rcases h2m with ⟨m', rfl⟩
        have h2g_dvd_d : 2 ^ (t + 1) ∣ d := by
          refine ⟨m', ?_⟩
          rw [hm_eq, hg_eq, pow_succ]
          ring
        have h2g_dvd_2i : 2 ^ (t + 1) ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
        have h2g_dvd_g : 2 ^ (t + 1) ∣ g := Nat.dvd_gcd h2g_dvd_d h2g_dvd_2i
        rw [hg_eq] at h2g_dvd_g
        have hle := Nat.le_of_dvd (Nat.two_pow_pos t) h2g_dvd_g
        have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hm_cop : Nat.Coprime m (2 ^ i) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).symm.pow_right i
      have hm_dvd_2ik : m ∣ 2 ^ i * k := dvd_trans ⟨g, by rw [hm_eq, Nat.mul_comm]⟩ (h2h_eq ▸ hd_dvd_2h)
      have hm_dvd_k : m ∣ k := hm_cop.dvd_of_dvd_mul_left hm_dvd_2ik
      have hg_dvd_2i1 : g ∣ 2 ^ (i - 1) := by
        rw [hg_eq]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hd_dvd_h : d ∣ h := by
        rw [hm_eq, hh_eq]
        exact mul_dvd_mul hg_dvd_2i1 hm_dvd_k
      exact hd_ndvd_h hd_dvd_h
  have hd_dvd_q1 : d ∣ q - 1 := by
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    rw [← hcard]
    exact orderOf_dvd_card
  have h2i_dvd_q1 : 2 ^ i ∣ q - 1 := dvd_trans h2i_dvd_d hd_dvd_q1
  have hq1_pos : 0 < q - 1 := by
    have := hq.two_le
    omega
  have h2i_le_q1 : 2 ^ i ≤ q - 1 := Nat.le_of_dvd hq1_pos h2i_dvd_q1
  have hq_ge : 2 ^ i + 1 ≤ q := by omega
  have hsq_le : (2 ^ i + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
  omega

private def checkTriple (t : ℕ × ℕ × ℕ) : Bool :=
  let n := t.1
  let i := t.2.1
  let a := t.2.2
  let p := 2 ^ n + 2 ^ i + 1
  decide (0 < i) && decide (i < n) && decide (n < 2 * i) && decide (n < 198) &&
    ((sqMod a (n - 1) p * sqMod a (i - 1) p) % p == p - 1)

private def isSorted : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | t1 :: t2 :: rest =>
    (decide (t1.1 < t2.1) || (t1.1 == t2.1 && decide (t1.2.1 < t2.2.1))) &&
      isSorted (t2 :: rest)

private def triples300 : List (ℕ × ℕ × ℕ) :=
[
  (3, 2, 2), (5, 3, 3), (6, 5, 5), (7, 6, 5), (9, 6, 5), (9, 7, 3), (9, 8, 7), (10, 7, 5), (11, 6, 5), (13, 12, 11),
  (14, 11, 5), (15, 13, 3), (17, 11, 3), (17, 14, 5), (17, 15, 3), (18, 13, 5), (19, 10, 5), (19, 15, 3), (19, 18, 5), (20, 17, 19),
  (21, 12, 7), (23, 14, 5), (23, 17, 3), (23, 18, 5), (26, 17, 5), (26, 21, 5), (27, 15, 3), (27, 17, 3), (27, 21, 3), (27, 22, 5),
  (27, 25, 3), (28, 21, 11), (29, 15, 3), (29, 18, 5), (30, 17, 5), (30, 19, 5), (30, 25, 5), (31, 22, 5), (31, 27, 3), (31, 30, 5),
  (33, 19, 3), (33, 20, 7), (33, 28, 23), (34, 19, 5), (34, 27, 5), (35, 26, 5), (35, 29, 3), (36, 33, 7), (37, 27, 3), (37, 36, 11),
  (38, 23, 5), (39, 25, 3), (39, 30, 5), (41, 39, 3), (42, 23, 5), (42, 31, 5), (42, 33, 5), (42, 41, 5), (45, 27, 3), (45, 34, 5),
  (45, 42, 5), (46, 43, 5), (47, 30, 5), (47, 35, 3), (49, 30, 5), (50, 29, 5), (51, 29, 3), (51, 34, 5), (51, 41, 3), (53, 36, 7),
  (53, 38, 5), (53, 42, 5), (53, 47, 3), (54, 33, 5), (54, 45, 5), (55, 34, 5), (55, 51, 3), (57, 40, 29), (57, 46, 5), (57, 55, 3),
  (59, 47, 3), (60, 33, 7), (60, 41, 7), (61, 51, 3), (65, 47, 3), (66, 59, 5), (66, 63, 5), (67, 37, 3), (67, 54, 5), (67, 66, 5),
  (68, 41, 11), (68, 65, 19), (69, 36, 7), (69, 43, 3), (69, 44, 7), (69, 55, 3), (69, 58, 5), (70, 67, 5), (71, 66, 5), (73, 39, 3),
  (73, 52, 7), (73, 55, 3), (74, 57, 5), (75, 55, 3), (75, 61, 3), (75, 66, 5), (77, 51, 3), (77, 75, 3), (78, 51, 5), (79, 57, 3),
  (81, 44, 7), (81, 52, 11), (82, 75, 5), (83, 53, 3), (84, 81, 7), (85, 52, 7), (86, 71, 5), (87, 59, 3), (87, 67, 3), (87, 73, 3),
  (87, 85, 3), (90, 57, 5), (90, 65, 5), (90, 75, 5), (91, 57, 3), (91, 61, 3), (91, 66, 5), (91, 70, 5), (91, 85, 3), (92, 81, 7),
  (93, 55, 3), (93, 67, 3), (93, 79, 3), (94, 81, 5), (95, 63, 3), (97, 55, 3), (98, 65, 5), (98, 93, 5), (99, 66, 5), (99, 93, 3),
  (101, 62, 5), (103, 90, 5), (105, 54, 5), (105, 62, 5), (106, 69, 5), (106, 79, 5), (106, 91, 5), (107, 62, 5), (107, 74, 5), (107, 77, 3),
  (107, 89, 3), (107, 90, 5), (110, 83, 5), (110, 89, 5), (111, 90, 5), (113, 60, 7), (113, 63, 3), (113, 66, 5), (113, 80, 11), (113, 84, 7),
  (113, 90, 5), (114, 69, 5), (114, 77, 5), (114, 79, 5), (114, 95, 5), (115, 79, 3), (118, 91, 5), (118, 111, 5), (119, 66, 5), (119, 107, 3),
  (119, 110, 5), (121, 79, 3), (121, 100, 7), (123, 89, 3), (123, 118, 5), (125, 66, 5), (125, 102, 5), (125, 116, 29), (126, 67, 5), (126, 85, 5),
  (126, 109, 5), (127, 93, 3), (127, 102, 5), (127, 105, 3), (127, 106, 5), (129, 86, 5), (129, 127, 3), (130, 99, 5), (131, 87, 3), (131, 89, 3),
  (132, 81, 7), (135, 75, 3), (135, 102, 5), (135, 126, 5), (135, 129, 3), (136, 121, 7), (137, 92, 43), (137, 114, 5), (137, 134, 5), (138, 85, 5),
  (138, 109, 5), (143, 87, 3), (143, 95, 3), (143, 114, 5), (143, 126, 5), (146, 129, 5), (147, 77, 3), (147, 90, 5), (147, 93, 3), (147, 95, 3),
  (147, 101, 3), (147, 129, 3), (149, 78, 5), (149, 119, 3), (149, 138, 5), (150, 79, 5), (150, 99, 5), (150, 135, 5), (151, 81, 3), (151, 90, 5),
  (151, 109, 3), (151, 127, 3), (151, 147, 3), (153, 82, 5), (153, 139, 3), (154, 87, 5), (154, 99, 5), (154, 117, 5), (155, 89, 3), (155, 122, 5),
  (156, 133, 11), (157, 79, 3), (157, 151, 3), (158, 143, 5), (159, 107, 3), (159, 135, 3), (161, 92, 11), (161, 99, 3), (161, 122, 5), (162, 93, 5),
  (162, 145, 5), (162, 147, 5), (162, 153, 5), (163, 82, 5), (163, 106, 5), (163, 150, 5), (165, 111, 3), (165, 151, 3), (165, 162, 5), (166, 117, 5),
  (166, 141, 5), (167, 86, 5), (167, 90, 5), (167, 111, 3), (168, 105, 7), (169, 90, 5), (170, 89, 5), (171, 141, 3), (171, 154, 5), (173, 102, 5),
  (173, 155, 3), (174, 115, 5), (174, 151, 5), (174, 165, 5), (175, 114, 5), (175, 121, 3), (175, 133, 3), (175, 142, 5), (175, 147, 3), (177, 130, 5),
  (180, 113, 7), (180, 133, 11), (181, 138, 5), (183, 130, 5), (183, 138, 5), (183, 155, 3), (183, 166, 5), (183, 174, 5), (184, 129, 23), (186, 137, 5),
  (186, 145, 5), (186, 153, 5), (186, 155, 5), (187, 175, 3), (188, 101, 11), (188, 173, 29), (189, 108, 7), (189, 170, 5), (190, 189, 5), (191, 111, 3),
  (191, 150, 5), (191, 158, 5), (193, 115, 3), (193, 132, 11), (194, 167, 5), (195, 135, 3), (195, 162, 5), (195, 177, 3), (197, 140, 31), (197, 171, 3)
]

private lemma triples300_len : triples300.length = 300 := by decide +kernel

private lemma triples300_sorted : isSorted triples300 = true := by decide +kernel

private lemma triples300_ok : triples300.all checkTriple = true := by decide +kernel

private lemma prothVal_lt_of_lex (t1 t2 : ℕ × ℕ × ℕ)
    (h1 : 0 < t1.2.1 ∧ t1.2.1 < t1.1)
    (hlex : t1.1 < t2.1 ∨ (t1.1 = t2.1 ∧ t1.2.1 < t2.2.1)) :
    prothVal t1 < prothVal t2 := by
  unfold prothVal
  rcases hlex with hn | ⟨hn, hi⟩
  · have h2i : 2 ^ t1.2.1 < 2 ^ t1.1 := Nat.pow_lt_pow_right (by omega) h1.2
    have h2n : 2 * 2 ^ t1.1 ≤ 2 ^ t2.1 := by
      have : t1.1 + 1 ≤ t2.1 := by omega
      calc 2 * 2 ^ t1.1 = 2 ^ (t1.1 + 1) := by rw [pow_succ']
        _ ≤ 2 ^ t2.1 := Nat.pow_le_pow_right (by omega) this
    have hpos : 0 < 2 ^ t2.2.1 := Nat.two_pow_pos _
    omega
  · rw [hn]
    have h2i : 2 ^ t1.2.1 < 2 ^ t2.2.1 := Nat.pow_lt_pow_right (by omega) hi
    omega

private lemma sorted_pairwise_lt :
    ∀ L : List (ℕ × ℕ × ℕ),
      isSorted L = true →
      (∀ t ∈ L, 0 < t.2.1 ∧ t.2.1 < t.1) →
      (L.map prothVal).Pairwise (· < ·) := by
  intro L
  induction L with
  | nil => intro _ _; simp
  | cons a rest ih =>
    intro hsort hall
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [isSorted, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hsort
      have hsub : (b :: tail).map prothVal |>.Pairwise (· < ·) :=
        ih hsort.2 (fun t ht => hall t (List.mem_cons_of_mem a ht))
      have hab : prothVal a < prothVal b :=
        prothVal_lt_of_lex a b (hall a (List.mem_cons_self ..)) hsort.1
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hsub⟩
      intro y hy
      rw [List.map_cons, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hab
      · exact lt_trans hab (List.rel_of_pairwise_cons hsub hy')

theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R2_H2_R1.H1 := by
  intro m hm
  refine ⟨2 ^ 199, ?_⟩
  have hall_chk : ∀ t ∈ triples300, checkTriple t = true := List.all_eq_true.mp triples300_ok
  have hall_bounds : ∀ t ∈ triples300, 0 < t.2.1 ∧ t.2.1 < t.1 := by
    intro t ht
    have hc := hall_chk t ht
    unfold checkTriple at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact ⟨hc.1.1.1.1, hc.1.1.1.2⟩
  have hpw : (triples300.map prothVal).Pairwise (· < ·) :=
    sorted_pairwise_lt triples300 triples300_sorted hall_bounds
  have hnodup : (triples300.map prothVal).Nodup :=
    hpw.imp (fun {x y} h => ne_of_lt h)
  set S : Finset ℕ := (triples300.map prothVal).toFinset
  have hScard : S.card = 300 := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, triples300_len]
  have hsub : (S : Set ℕ) ⊆ ({p : ℕ | A p} ∩ Set.Iio (2 ^ 199)) := by
    intro p hp
    simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp
    rcases hp with ⟨t, ht_mem, rfl⟩
    have hc := hall_chk t ht_mem
    unfold checkTriple at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨hi, hin⟩, hproth⟩, hn198⟩, hwit⟩
    refine ⟨?_, ?_⟩
    · exact ⟨proth_prime t.1 t.2.1 t.2.2 hi hin hproth hwit, bits_count_three t.1 t.2.1 hi hin⟩
    · change 2 ^ t.1 + 2 ^ t.2.1 + 1 < 2 ^ 199
      have h1 : 2 ^ t.1 ≤ 2 ^ 197 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ t.2.1 < 2 ^ t.1 := Nat.pow_lt_pow_right (by omega) hin
      have h3 : 2 ^ 199 = 4 * 2 ^ 197 := by norm_num
      omega
  have hfin : ({p : ℕ | A p} ∩ Set.Iio (2 ^ 199)).Finite :=
    (Set.finite_Iio (2 ^ 199)).subset Set.inter_subset_right
  have hncard : S.card ≤ ({p : ℕ | A p} ∩ Set.Iio (2 ^ 199)).ncard := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard hsub hfin
  omega
