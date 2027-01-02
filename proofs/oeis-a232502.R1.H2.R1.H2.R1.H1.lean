import OMAReductions.R_oeis_a232502_R1_H2_R1_H2_R1

-- Credit: @azmiozgen
-- Zhi-Wei Sun's conjecture, https://oeis.org/A232502.
-- The prime table, factorial-gcd primality test and Nat.nth pinning are adapted from the
-- merged sibling proof oeis-a232502.R1.H2.R1.H1 (itself adapted from @QYshen-0521, #204342).
-- For 301 < n and n <= 602 the listed set is empty, and two witnesses give a n >= 2.

open OMA.S_oeis_a232502

namespace PrimeBand

private theorem gcd_iff {q m : ℕ} (hm : 2 ≤ m) (lo : m < q) (hi : q ≤ m ^ 2) :
    q.gcd (Nat.factorial m) = 1 ↔ q.Prime := by
  constructor
  · intro hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
    have hl := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    have hq : q.minFac ≤ m := by nlinarith
    have hh := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) hq)
    rw [hc] at hh
    have := Nat.dvd_one.mp hh
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (q : ℕ) : Bool :=
  if q ≤ 32 then decide q.Prime
  else if q ≤ 1024 then q.gcd (Nat.factorial 32) == 1
  else q.gcd (Nat.factorial 100) == 1

private theorem test_eq {q : ℕ} (h : q ≤ 10000) : test q = true ↔ q.Prime := by
  unfold test
  split_ifs with h₁ h₂
  · simp
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h₂
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h

private def block (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => block x i + if test (x + i) then 1 else 0

private theorem block_add (x n : ℕ) (h : x + n ≤ 10000) :
    Nat.count Nat.Prime (x + n) = Nat.count Nat.Prime x + block x n := by
  induction n with
  | zero => simp [block]
  | succ i ih =>
    rw [← add_assoc, Nat.count_succ, ih (by omega), block, add_assoc]
    simp only [test_eq (by omega : x + i ≤ 10000)]

private def consecutive : ℕ → List ℕ → Bool
  | _, [] => true
  | x, p :: ps => decide (x ≤ p ∧ p ≤ 10000 ∧ block x (p-x) = 0) &&
      test p && consecutive (p+1) ps

private theorem rank (ps : List ℕ) (x i : ℕ) (h : consecutive x ps = true)
    (hi : i < ps.length) : Nat.nth Nat.Prime (Nat.count Nat.Prime x + i) = ps.getD i 0 := by
  induction ps generalizing x i with
  | nil => simp at hi
  | cons p ps ih =>
    simp only [consecutive, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl,hu,hb⟩,ht⟩,hs⟩ := h
    have hp := (test_eq hu).mp ht
    have hc := block_add x (p-x) (by omega)
    rw [Nat.add_sub_of_le hl, hb, Nat.add_zero] at hc
    cases i with
    | zero =>
      rw [Nat.add_zero, ← hc, Nat.nth_count hp]
      rfl
    | succ i =>
      have hh := ih (p+1) i hs (by simpa using hi)
      rw [Nat.count_succ, if_pos hp, hc, add_right_comm] at hh
      exact hh

private def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
   41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
   599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
   751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
   829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
   919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
   1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
   1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
   1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
   1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
   1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
   1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
   1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
   1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693,
   1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783,
   1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
   1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
   1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069,
   2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
   2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
   2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
   2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
   2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543,
   2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
   2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713,
   2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
   2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
   2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
   3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119,
   3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221,
   3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
   3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
   3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527,
   3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
   3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697,
   3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
   3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
   3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003,
   4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093,
   4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
   4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283,
   4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409,
   4421, 4423]

private def atIndex (i : ℕ) := primes.getD (i-1) 0

set_option maxHeartbeats 20000000 in
private theorem table : primes.length = 602 ∧ consecutive 0 primes = true := by decide +kernel

private theorem lookup (i : ℕ) (hi : i ≤ 602) : prime i = atIndex i := by
  have h := rank primes 0 (i-1) table.2 (by rw [table.1]; omega)
  simpa [prime, atIndex] using h

private def verify2 : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (k, l) :: ks =>
    let v := 2 * atIndex (n - k) - atIndex k
    let w := 2 * atIndex (n - l) - atIndex l
    decide (0 < k ∧ k < l ∧ 2 * l < n ∧ v ≤ 10000 ∧ w ≤ 10000) && test v && test w &&
      verify2 (n + 1) ks

private theorem sound2 (ks : List (ℕ × ℕ)) (a n : ℕ) (h : verify2 a ks = true)
    (lo : a ≤ n) (hi : n < a + ks.length) (hu : n ≤ 602) :
    ∃ k l, 0 < k ∧ k < l ∧ 2 * l < n ∧ (2 * prime (n - k) - prime k).Prime ∧
      (2 * prime (n - l) - prime l).Prime := by
  induction ks generalizing a with
  | nil => simp at hi; omega
  | cons kl ks ih =>
    obtain ⟨k, l⟩ := kl
    simp only [verify2, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hk, hkl, hl, hv, hw⟩, ht⟩, hu'⟩, hs⟩ := h
    by_cases he : n = a
    · subst n
      refine ⟨k, l, hk, hkl, hl, ?_, ?_⟩
      · rw [lookup (a - k) (by omega), lookup k (by omega)]
        exact (test_eq hv).mp ht
      · rw [lookup (a - l) (by omega), lookup l (by omega)]
        exact (test_eq hw).mp hu'
    · rw [List.length_cons] at hi
      exact ih (a + 1) hs (by omega) (by omega)

private def choices : List (ℕ × ℕ) :=
  [(9, 43), (6, 7), (4, 5), (3, 7), (2, 20), (2, 3), (10, 15), (2, 8), (3, 4), (7, 11),
   (3, 4), (8, 29), (4, 11), (2, 3), (3, 6), (5, 11), (4, 28), (10, 11), (2, 6), (3, 17),
   (7, 9), (2, 3), (2, 8), (19, 22), (2, 12), (7, 15), (5, 6), (8, 17), (6, 10), (31, 47),
   (2, 3), (3, 10), (9, 17), (8, 14), (2, 7), (3, 5), (9, 11), (7, 8), (10, 15), (5, 9),
   (13, 14), (2, 7), (2, 4), (6, 8), (6, 16), (2, 5), (10, 11), (2, 3), (2, 22), (46, 49),
   (7, 8), (12, 14), (2, 5), (2, 5), (10, 20), (6, 15), (2, 4), (8, 9), (3, 12), (2, 3),
   (5, 14), (2, 8), (30, 37), (3, 16), (3, 7), (2, 5), (2, 10), (2, 21), (2, 7), (2, 27),
   (2, 4), (20, 22), (6, 7), (3, 5), (2, 8), (8, 13), (5, 12), (2, 3), (7, 11), (5, 6),
   (2, 4), (13, 14), (3, 4), (3, 23), (5, 8), (3, 10), (2, 14), (5, 6), (2, 17), (7, 28),
   (4, 10), (7, 17), (15, 24), (3, 8), (3, 10), (2, 8), (3, 4), (9, 11), (4, 7), (4, 15),
   (2, 6), (3, 13), (2, 8), (2, 3), (31, 39), (4, 8), (3, 11), (2, 6), (11, 20), (9, 13),
   (6, 10), (5, 6), (8, 11), (2, 3), (24, 25), (2, 6), (10, 11), (3, 7), (6, 7), (2, 5),
   (8, 17), (3, 10), (3, 5), (2, 14), (3, 4), (2, 23), (5, 6), (2, 5), (12, 13), (2, 5),
   (15, 16), (5, 7), (10, 19), (5, 16), (2, 9), (5, 7), (2, 15), (4, 16), (29, 31), (2, 4),
   (15, 16), (2, 20), (4, 11), (3, 6), (10, 11), (4, 12), (2, 11), (2, 3), (9, 20), (3, 5),
   (2, 12), (5, 7), (2, 19), (4, 7), (11, 20), (6, 9), (8, 19), (4, 14), (7, 22), (4, 6),
   (10, 11), (5, 12), (10, 25), (35, 36), (2, 20), (12, 18), (6, 10), (4, 9), (4, 7), (12, 17),
   (2, 3), (10, 12), (2, 8), (3, 4), (2, 21), (6, 12), (3, 11), (14, 22), (2, 6), (22, 28),
   (2, 6), (2, 10), (5, 7), (2, 11), (8, 17), (3, 4), (9, 12), (5, 9), (13, 14), (3, 16),
   (2, 10), (4, 5), (11, 17), (4, 9), (29, 40), (5, 9), (2, 11), (14, 21), (11, 16), (3, 8),
   (6, 20), (2, 5), (11, 21), (13, 14), (2, 4), (29, 31), (4, 16), (2, 3), (14, 16), (6, 18),
   (2, 17), (8, 33), (7, 12), (9, 23), (2, 5), (3, 5), (17, 20), (6, 13), (11, 17), (6, 12),
   (2, 3), (9, 16), (14, 17), (4, 12), (3, 11), (3, 18), (19, 30), (2, 5), (2, 8), (2, 3),
   (2, 9), (2, 5), (14, 18), (2, 4), (2, 7), (2, 4), (2, 9), (4, 5), (2, 16), (3, 9),
   (21, 28), (6, 8), (3, 10), (3, 9), (16, 17), (3, 5), (3, 11), (2, 7), (16, 26), (4, 7),
   (7, 16), (4, 5), (10, 19), (2, 7), (3, 19), (18, 28), (2, 6), (23, 37), (10, 16), (3, 7),
   (2, 24), (5, 13), (16, 25), (2, 6), (6, 14), (5, 11), (2, 4), (4, 12), (9, 20), (2, 10),
   (5, 6), (3, 8), (2, 7), (13, 17), (9, 11), (4, 6), (2, 9), (2, 7), (3, 12), (6, 9),
   (4, 5), (12, 13), (5, 11), (13, 14), (3, 8), (3, 17), (2, 8), (2, 3), (2, 8), (4, 7),
   (3, 15), (17, 19), (14, 29), (3, 4), (6, 10), (3, 5), (10, 17), (4, 13), (2, 3), (7, 11),
   (6, 11)]

set_option maxHeartbeats 8000000 in
private theorem checked : choices.length = 301 ∧ verify2 302 choices = true := by decide +kernel

end PrimeBand

open PrimeBand in
theorem OMA.solution : OMA.R_oeis_a232502_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨k, l, hk, hkl, hl, hpk, hpl⟩ :=
    sound2 choices 302 n checked.2 (by omega) (by rw [checked.1]; omega) (by omega)
  have h2 : 1 < a n := by
    unfold a
    rw [Finset.one_lt_card]
    refine ⟨k, ?_, l, ?_, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨hk, by omega⟩, by omega, hpk⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨by omega, by omega⟩, hl, hpl⟩
  have hn : n ∉ ({5, 6, 7, 9, 11, 14, 17, 21, 34, 43} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  constructor
  · intro h; omega
  · intro h; exact absurd h hn
