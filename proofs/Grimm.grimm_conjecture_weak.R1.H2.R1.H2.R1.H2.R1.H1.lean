import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H2_R1

-- Step Grimm.grimm_conjecture_weak.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @RogerPlaBallus
-- For 300 < j <= 600: 1024 <= p_j <= 4441, so log2(p_j + 1) >= 10, (log2)^5 >= 100000 > 316^2.
-- An 11-prime ladder from 1024 to 4451 has all gaps <= 316, giving p_{j+1} - p_j <= 316.

private def primorial67 : ℕ := 7858321551080267055879090

private def smallPrimes19 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private lemma smallPrimes19_prod : smallPrimes19.prod = primorial67 := rfl

private lemma smallPrimes19_dvd {q : ℕ} (hq : q.Prime) (hle : q ≤ 67) :
    q ∣ primorial67 := by
  have h2 : 2 ≤ q := hq.two_le
  have hmem : q ∈ smallPrimes19 := by
    match q with
  | 0 => omega
  | 1 => omega
  | 2 => simp [smallPrimes19]
  | 3 => simp [smallPrimes19]
  | 4 => rcases hq.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩ with h | h <;> omega
  | 5 => simp [smallPrimes19]
  | 6 => rcases hq.eq_one_or_self_of_dvd 2 ⟨3, rfl⟩ with h | h <;> omega
  | 7 => simp [smallPrimes19]
  | 8 => rcases hq.eq_one_or_self_of_dvd 2 ⟨4, rfl⟩ with h | h <;> omega
  | 9 => rcases hq.eq_one_or_self_of_dvd 3 ⟨3, rfl⟩ with h | h <;> omega
  | 10 => rcases hq.eq_one_or_self_of_dvd 2 ⟨5, rfl⟩ with h | h <;> omega
  | 11 => simp [smallPrimes19]
  | 12 => rcases hq.eq_one_or_self_of_dvd 2 ⟨6, rfl⟩ with h | h <;> omega
  | 13 => simp [smallPrimes19]
  | 14 => rcases hq.eq_one_or_self_of_dvd 2 ⟨7, rfl⟩ with h | h <;> omega
  | 15 => rcases hq.eq_one_or_self_of_dvd 3 ⟨5, rfl⟩ with h | h <;> omega
  | 16 => rcases hq.eq_one_or_self_of_dvd 2 ⟨8, rfl⟩ with h | h <;> omega
  | 17 => simp [smallPrimes19]
  | 18 => rcases hq.eq_one_or_self_of_dvd 2 ⟨9, rfl⟩ with h | h <;> omega
  | 19 => simp [smallPrimes19]
  | 20 => rcases hq.eq_one_or_self_of_dvd 2 ⟨10, rfl⟩ with h | h <;> omega
  | 21 => rcases hq.eq_one_or_self_of_dvd 3 ⟨7, rfl⟩ with h | h <;> omega
  | 22 => rcases hq.eq_one_or_self_of_dvd 2 ⟨11, rfl⟩ with h | h <;> omega
  | 23 => simp [smallPrimes19]
  | 24 => rcases hq.eq_one_or_self_of_dvd 2 ⟨12, rfl⟩ with h | h <;> omega
  | 25 => rcases hq.eq_one_or_self_of_dvd 5 ⟨5, rfl⟩ with h | h <;> omega
  | 26 => rcases hq.eq_one_or_self_of_dvd 2 ⟨13, rfl⟩ with h | h <;> omega
  | 27 => rcases hq.eq_one_or_self_of_dvd 3 ⟨9, rfl⟩ with h | h <;> omega
  | 28 => rcases hq.eq_one_or_self_of_dvd 2 ⟨14, rfl⟩ with h | h <;> omega
  | 29 => simp [smallPrimes19]
  | 30 => rcases hq.eq_one_or_self_of_dvd 2 ⟨15, rfl⟩ with h | h <;> omega
  | 31 => simp [smallPrimes19]
  | 32 => rcases hq.eq_one_or_self_of_dvd 2 ⟨16, rfl⟩ with h | h <;> omega
  | 33 => rcases hq.eq_one_or_self_of_dvd 3 ⟨11, rfl⟩ with h | h <;> omega
  | 34 => rcases hq.eq_one_or_self_of_dvd 2 ⟨17, rfl⟩ with h | h <;> omega
  | 35 => rcases hq.eq_one_or_self_of_dvd 5 ⟨7, rfl⟩ with h | h <;> omega
  | 36 => rcases hq.eq_one_or_self_of_dvd 2 ⟨18, rfl⟩ with h | h <;> omega
  | 37 => simp [smallPrimes19]
  | 38 => rcases hq.eq_one_or_self_of_dvd 2 ⟨19, rfl⟩ with h | h <;> omega
  | 39 => rcases hq.eq_one_or_self_of_dvd 3 ⟨13, rfl⟩ with h | h <;> omega
  | 40 => rcases hq.eq_one_or_self_of_dvd 2 ⟨20, rfl⟩ with h | h <;> omega
  | 41 => simp [smallPrimes19]
  | 42 => rcases hq.eq_one_or_self_of_dvd 2 ⟨21, rfl⟩ with h | h <;> omega
  | 43 => simp [smallPrimes19]
  | 44 => rcases hq.eq_one_or_self_of_dvd 2 ⟨22, rfl⟩ with h | h <;> omega
  | 45 => rcases hq.eq_one_or_self_of_dvd 3 ⟨15, rfl⟩ with h | h <;> omega
  | 46 => rcases hq.eq_one_or_self_of_dvd 2 ⟨23, rfl⟩ with h | h <;> omega
  | 47 => simp [smallPrimes19]
  | 48 => rcases hq.eq_one_or_self_of_dvd 2 ⟨24, rfl⟩ with h | h <;> omega
  | 49 => rcases hq.eq_one_or_self_of_dvd 7 ⟨7, rfl⟩ with h | h <;> omega
  | 50 => rcases hq.eq_one_or_self_of_dvd 2 ⟨25, rfl⟩ with h | h <;> omega
  | 51 => rcases hq.eq_one_or_self_of_dvd 3 ⟨17, rfl⟩ with h | h <;> omega
  | 52 => rcases hq.eq_one_or_self_of_dvd 2 ⟨26, rfl⟩ with h | h <;> omega
  | 53 => simp [smallPrimes19]
  | 54 => rcases hq.eq_one_or_self_of_dvd 2 ⟨27, rfl⟩ with h | h <;> omega
  | 55 => rcases hq.eq_one_or_self_of_dvd 5 ⟨11, rfl⟩ with h | h <;> omega
  | 56 => rcases hq.eq_one_or_self_of_dvd 2 ⟨28, rfl⟩ with h | h <;> omega
  | 57 => rcases hq.eq_one_or_self_of_dvd 3 ⟨19, rfl⟩ with h | h <;> omega
  | 58 => rcases hq.eq_one_or_self_of_dvd 2 ⟨29, rfl⟩ with h | h <;> omega
  | 59 => simp [smallPrimes19]
  | 60 => rcases hq.eq_one_or_self_of_dvd 2 ⟨30, rfl⟩ with h | h <;> omega
  | 61 => simp [smallPrimes19]
  | 62 => rcases hq.eq_one_or_self_of_dvd 2 ⟨31, rfl⟩ with h | h <;> omega
  | 63 => rcases hq.eq_one_or_self_of_dvd 3 ⟨21, rfl⟩ with h | h <;> omega
  | 64 => rcases hq.eq_one_or_self_of_dvd 2 ⟨32, rfl⟩ with h | h <;> omega
  | 65 => rcases hq.eq_one_or_self_of_dvd 5 ⟨13, rfl⟩ with h | h <;> omega
  | 66 => rcases hq.eq_one_or_self_of_dvd 2 ⟨33, rfl⟩ with h | h <;> omega
  | 67 => simp [smallPrimes19]
  | _ + 68 => omega
  rw [← smallPrimes19_prod]
  exact List.dvd_prod hmem

private lemma prime_of_coprime_primorial {n : ℕ} (hlo : 67 < n) (hhi : n ≤ 4441)
    (hcop : Nat.gcd n primorial67 = 1) : n.Prime := by
  by_contra hnp
  have hmin : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hle : n.minFac ≤ 67 := by nlinarith
  have hdvd : n.minFac ∣ Nat.gcd n primorial67 :=
    Nat.dvd_gcd (Nat.minFac_dvd n) (smallPrimes19_dvd hmin hle)
  rw [hcop] at hdvd
  exact hmin.ne_one (Nat.dvd_one.mp hdvd)

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isSorted (b :: t)

private lemma isSorted_pairwise : ∀ l : List ℕ, isSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    unfold isSorted at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := isSorted_pairwise (b :: t) h.2
    refine List.pairwise_cons.mpr ⟨?_, hp⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp hp).1 x hx')

private lemma smallPrimes19_prime : ∀ p ∈ smallPrimes19, p.Prime := by
  intro p hp
  simp only [smallPrimes19, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma smallPrimes19_sorted : isSorted smallPrimes19 = true := rfl

private lemma smallPrimes19_len : smallPrimes19.length = 19 := rfl

private def lchunk0 : List ℕ := [71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347]
private lemma lchunk0_ok : lchunk0.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk0_len : lchunk0.length = 50 := rfl
private lemma lchunk0_sorted : isSorted lchunk0 = true := rfl
private def lchunk1 : List ℕ := [349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653]
private lemma lchunk1_ok : lchunk1.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk1_len : lchunk1.length = 50 := rfl
private lemma lchunk1_sorted : isSorted lchunk1 = true := rfl
private def lchunk2 : List ℕ := [659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]
private lemma lchunk2_ok : lchunk2.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk2_len : lchunk2.length = 50 := rfl
private lemma lchunk2_sorted : isSorted lchunk2 = true := rfl
private def lchunk3 : List ℕ := [1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367]
private lemma lchunk3_ok : lchunk3.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk3_len : lchunk3.length = 50 := rfl
private lemma lchunk3_sorted : isSorted lchunk3 = true := rfl
private def lchunk4 : List ℕ := [1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723]
private lemma lchunk4_ok : lchunk4.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk4_len : lchunk4.length = 50 := rfl
private lemma lchunk4_sorted : isSorted lchunk4 = true := rfl
private def lchunk5 : List ℕ := [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113]
private lemma lchunk5_ok : lchunk5.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk5_len : lchunk5.length = 50 := rfl
private lemma lchunk5_sorted : isSorted lchunk5 = true := rfl
private def lchunk6 : List ℕ := [2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521]
private lemma lchunk6_ok : lchunk6.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk6_len : lchunk6.length = 50 := rfl
private lemma lchunk6_sorted : isSorted lchunk6 = true := rfl
private def lchunk7 : List ℕ := [2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897]
private lemma lchunk7_ok : lchunk7.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk7_len : lchunk7.length = 50 := rfl
private lemma lchunk7_sorted : isSorted lchunk7 = true := rfl
private def lchunk8 : List ℕ := [2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329]
private lemma lchunk8_ok : lchunk8.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk8_len : lchunk8.length = 50 := rfl
private lemma lchunk8_sorted : isSorted lchunk8 = true := rfl
private def lchunk9 : List ℕ := [3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719]
private lemma lchunk9_ok : lchunk9.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk9_len : lchunk9.length = 50 := rfl
private lemma lchunk9_sorted : isSorted lchunk9 = true := rfl
private def lchunk10 : List ℕ := [3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133]
private lemma lchunk10_ok : lchunk10.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk10_len : lchunk10.length = 50 := rfl
private lemma lchunk10_sorted : isSorted lchunk10 = true := rfl
private def lchunk11 : List ℕ := [4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441]
private lemma lchunk11_ok : lchunk11.all (fun n => decide (67 < n) && decide (n ≤ 4441) && decide (Nat.gcd n primorial67 = 1)) = true := rfl
private lemma lchunk11_len : lchunk11.length = 34 := rfl
private lemma lchunk11_sorted : isSorted lchunk11 = true := rfl

private lemma smallPrimes19_rng : smallPrimes19.all (fun x => decide (0 < x) && decide (x ≤ 67)) = true := rfl
private lemma lchunk0_rng : lchunk0.all (fun x => decide (70 < x) && decide (x ≤ 347)) = true := rfl
private lemma lchunk1_rng : lchunk1.all (fun x => decide (348 < x) && decide (x ≤ 653)) = true := rfl
private lemma lchunk2_rng : lchunk2.all (fun x => decide (658 < x) && decide (x ≤ 1009)) = true := rfl
private lemma lchunk3_rng : lchunk3.all (fun x => decide (1012 < x) && decide (x ≤ 1367)) = true := rfl
private lemma lchunk4_rng : lchunk4.all (fun x => decide (1372 < x) && decide (x ≤ 1723)) = true := rfl
private lemma lchunk5_rng : lchunk5.all (fun x => decide (1732 < x) && decide (x ≤ 2113)) = true := rfl
private lemma lchunk6_rng : lchunk6.all (fun x => decide (2128 < x) && decide (x ≤ 2521)) = true := rfl
private lemma lchunk7_rng : lchunk7.all (fun x => decide (2530 < x) && decide (x ≤ 2897)) = true := rfl
private lemma lchunk8_rng : lchunk8.all (fun x => decide (2902 < x) && decide (x ≤ 3329)) = true := rfl
private lemma lchunk9_rng : lchunk9.all (fun x => decide (3330 < x) && decide (x ≤ 3719)) = true := rfl
private lemma lchunk10_rng : lchunk10.all (fun x => decide (3726 < x) && decide (x ≤ 4133)) = true := rfl
private lemma lchunk11_rng : lchunk11.all (fun x => decide (4138 < x) && decide (x ≤ 4441)) = true := rfl

private def largePrimes584 : List ℕ := ([lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, lchunk9, lchunk10, lchunk11] : List (List ℕ)).flatten

private lemma large_prime {p : ℕ} (hp : p ∈ largePrimes584) : p ≤ 4441 ∧ p.Prime := by
  unfold largePrimes584 at hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hok := List.all_eq_true.mp lchunk0_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk1_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk2_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk3_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk4_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk5_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk6_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk7_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk8_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk9_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk10_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩
  · have hok := List.all_eq_true.mp lchunk11_ok p hpl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, prime_of_coprime_primorial hok.1.1 hok.1.2 hok.2⟩

private def allPrimes603 : List ℕ := smallPrimes19 ++ largePrimes584

private lemma allPrimes603_len : allPrimes603.length = 603 := by
  simp [allPrimes603, largePrimes584, smallPrimes19_len, lchunk0_len, lchunk1_len, lchunk2_len, lchunk3_len, lchunk4_len, lchunk5_len, lchunk6_len, lchunk7_len, lchunk8_len, lchunk9_len, lchunk10_len, lchunk11_len]

private lemma allPrimes603_nodup : allPrimes603.Nodup := by
  have hs : ∀ l : List ℕ, isSorted l = true → l.Nodup :=
    fun l h => (isSorted_pairwise l h).imp (fun h => ne_of_lt h)
  have hdisj : ∀ (a b : List ℕ) (m : ℕ), (∀ x ∈ a, x < m) → (∀ y ∈ b, m ≤ y) → List.Disjoint a b :=
    fun a b m ha hb x hxa hxb => (not_le_of_gt (ha x hxa)) (hb x hxb)
  have hflat : ∀ (ls : List (List ℕ)), (∀ l ∈ ls, l.Nodup) →
      ls.Pairwise (fun a b => List.Disjoint a b) → ls.flatten.Nodup := by
    intro ls hnd hpw
    induction ls with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatten_cons, List.nodup_append]
      refine ⟨hnd a (by simp), ih (fun l hl => hnd l (by simp [hl])) (List.pairwise_cons.mp hpw).2, ?_⟩
      intro x hxa y hyt hxy
      subst hxy
      obtain ⟨b, hbt, hxb⟩ := List.mem_flatten.mp hyt
      exact (List.pairwise_cons.mp hpw).1 b hbt hxa hxb
  have hbounds : ∀ (l : List ℕ) (lo hi : ℕ), l.all (fun x => decide (lo < x) && decide (x ≤ hi)) = true →
      ∀ x ∈ l, lo < x ∧ x ≤ hi := by
    intro l lo hi h x hx
    have := List.all_eq_true.mp h x hx
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  let ls : List (List ℕ) := [smallPrimes19, lchunk0, lchunk1, lchunk2, lchunk3, lchunk4, lchunk5, lchunk6, lchunk7, lchunk8, lchunk9, lchunk10, lchunk11]
  have hnd : ∀ l ∈ ls, l.Nodup := by
    intro l hl
    simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs _ smallPrimes19_sorted
    · exact hs _ lchunk0_sorted
    · exact hs _ lchunk1_sorted
    · exact hs _ lchunk2_sorted
    · exact hs _ lchunk3_sorted
    · exact hs _ lchunk4_sorted
    · exact hs _ lchunk5_sorted
    · exact hs _ lchunk6_sorted
    · exact hs _ lchunk7_sorted
    · exact hs _ lchunk8_sorted
    · exact hs _ lchunk9_sorted
    · exact hs _ lchunk10_sorted
    · exact hs _ lchunk11_sorted
  have hpw : ls.Pairwise (fun a b => List.Disjoint a b) := by
    have hdisj_rng : ∀ (a b : List ℕ) (lo1 hi1 lo2 hi2 : ℕ), hi1 ≤ lo2 →
        a.all (fun x => decide (lo1 < x) && decide (x ≤ hi1)) = true →
        b.all (fun x => decide (lo2 < x) && decide (x ≤ hi2)) = true →
        List.Disjoint a b := by
      intro a b lo1 hi1 lo2 hi2 hle ha hb x hxa hxb
      have h1 := hbounds a lo1 hi1 ha x hxa
      have h2 := hbounds b lo2 hi2 hb x hxb
      omega
    simp only [ls, List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      or_false, and_true, forall_eq_or_imp, forall_eq, false_implies, implies_true]
    exact ⟨
      ⟨hdisj_rng _ _ 0 67 70 347 (by omega) smallPrimes19_rng lchunk0_rng, hdisj_rng _ _ 0 67 348 653 (by omega) smallPrimes19_rng lchunk1_rng, hdisj_rng _ _ 0 67 658 1009 (by omega) smallPrimes19_rng lchunk2_rng, hdisj_rng _ _ 0 67 1012 1367 (by omega) smallPrimes19_rng lchunk3_rng, hdisj_rng _ _ 0 67 1372 1723 (by omega) smallPrimes19_rng lchunk4_rng, hdisj_rng _ _ 0 67 1732 2113 (by omega) smallPrimes19_rng lchunk5_rng, hdisj_rng _ _ 0 67 2128 2521 (by omega) smallPrimes19_rng lchunk6_rng, hdisj_rng _ _ 0 67 2530 2897 (by omega) smallPrimes19_rng lchunk7_rng, hdisj_rng _ _ 0 67 2902 3329 (by omega) smallPrimes19_rng lchunk8_rng, hdisj_rng _ _ 0 67 3330 3719 (by omega) smallPrimes19_rng lchunk9_rng, hdisj_rng _ _ 0 67 3726 4133 (by omega) smallPrimes19_rng lchunk10_rng, hdisj_rng _ _ 0 67 4138 4441 (by omega) smallPrimes19_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 70 347 348 653 (by omega) lchunk0_rng lchunk1_rng, hdisj_rng _ _ 70 347 658 1009 (by omega) lchunk0_rng lchunk2_rng, hdisj_rng _ _ 70 347 1012 1367 (by omega) lchunk0_rng lchunk3_rng, hdisj_rng _ _ 70 347 1372 1723 (by omega) lchunk0_rng lchunk4_rng, hdisj_rng _ _ 70 347 1732 2113 (by omega) lchunk0_rng lchunk5_rng, hdisj_rng _ _ 70 347 2128 2521 (by omega) lchunk0_rng lchunk6_rng, hdisj_rng _ _ 70 347 2530 2897 (by omega) lchunk0_rng lchunk7_rng, hdisj_rng _ _ 70 347 2902 3329 (by omega) lchunk0_rng lchunk8_rng, hdisj_rng _ _ 70 347 3330 3719 (by omega) lchunk0_rng lchunk9_rng, hdisj_rng _ _ 70 347 3726 4133 (by omega) lchunk0_rng lchunk10_rng, hdisj_rng _ _ 70 347 4138 4441 (by omega) lchunk0_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 348 653 658 1009 (by omega) lchunk1_rng lchunk2_rng, hdisj_rng _ _ 348 653 1012 1367 (by omega) lchunk1_rng lchunk3_rng, hdisj_rng _ _ 348 653 1372 1723 (by omega) lchunk1_rng lchunk4_rng, hdisj_rng _ _ 348 653 1732 2113 (by omega) lchunk1_rng lchunk5_rng, hdisj_rng _ _ 348 653 2128 2521 (by omega) lchunk1_rng lchunk6_rng, hdisj_rng _ _ 348 653 2530 2897 (by omega) lchunk1_rng lchunk7_rng, hdisj_rng _ _ 348 653 2902 3329 (by omega) lchunk1_rng lchunk8_rng, hdisj_rng _ _ 348 653 3330 3719 (by omega) lchunk1_rng lchunk9_rng, hdisj_rng _ _ 348 653 3726 4133 (by omega) lchunk1_rng lchunk10_rng, hdisj_rng _ _ 348 653 4138 4441 (by omega) lchunk1_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 658 1009 1012 1367 (by omega) lchunk2_rng lchunk3_rng, hdisj_rng _ _ 658 1009 1372 1723 (by omega) lchunk2_rng lchunk4_rng, hdisj_rng _ _ 658 1009 1732 2113 (by omega) lchunk2_rng lchunk5_rng, hdisj_rng _ _ 658 1009 2128 2521 (by omega) lchunk2_rng lchunk6_rng, hdisj_rng _ _ 658 1009 2530 2897 (by omega) lchunk2_rng lchunk7_rng, hdisj_rng _ _ 658 1009 2902 3329 (by omega) lchunk2_rng lchunk8_rng, hdisj_rng _ _ 658 1009 3330 3719 (by omega) lchunk2_rng lchunk9_rng, hdisj_rng _ _ 658 1009 3726 4133 (by omega) lchunk2_rng lchunk10_rng, hdisj_rng _ _ 658 1009 4138 4441 (by omega) lchunk2_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 1012 1367 1372 1723 (by omega) lchunk3_rng lchunk4_rng, hdisj_rng _ _ 1012 1367 1732 2113 (by omega) lchunk3_rng lchunk5_rng, hdisj_rng _ _ 1012 1367 2128 2521 (by omega) lchunk3_rng lchunk6_rng, hdisj_rng _ _ 1012 1367 2530 2897 (by omega) lchunk3_rng lchunk7_rng, hdisj_rng _ _ 1012 1367 2902 3329 (by omega) lchunk3_rng lchunk8_rng, hdisj_rng _ _ 1012 1367 3330 3719 (by omega) lchunk3_rng lchunk9_rng, hdisj_rng _ _ 1012 1367 3726 4133 (by omega) lchunk3_rng lchunk10_rng, hdisj_rng _ _ 1012 1367 4138 4441 (by omega) lchunk3_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 1372 1723 1732 2113 (by omega) lchunk4_rng lchunk5_rng, hdisj_rng _ _ 1372 1723 2128 2521 (by omega) lchunk4_rng lchunk6_rng, hdisj_rng _ _ 1372 1723 2530 2897 (by omega) lchunk4_rng lchunk7_rng, hdisj_rng _ _ 1372 1723 2902 3329 (by omega) lchunk4_rng lchunk8_rng, hdisj_rng _ _ 1372 1723 3330 3719 (by omega) lchunk4_rng lchunk9_rng, hdisj_rng _ _ 1372 1723 3726 4133 (by omega) lchunk4_rng lchunk10_rng, hdisj_rng _ _ 1372 1723 4138 4441 (by omega) lchunk4_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 1732 2113 2128 2521 (by omega) lchunk5_rng lchunk6_rng, hdisj_rng _ _ 1732 2113 2530 2897 (by omega) lchunk5_rng lchunk7_rng, hdisj_rng _ _ 1732 2113 2902 3329 (by omega) lchunk5_rng lchunk8_rng, hdisj_rng _ _ 1732 2113 3330 3719 (by omega) lchunk5_rng lchunk9_rng, hdisj_rng _ _ 1732 2113 3726 4133 (by omega) lchunk5_rng lchunk10_rng, hdisj_rng _ _ 1732 2113 4138 4441 (by omega) lchunk5_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 2128 2521 2530 2897 (by omega) lchunk6_rng lchunk7_rng, hdisj_rng _ _ 2128 2521 2902 3329 (by omega) lchunk6_rng lchunk8_rng, hdisj_rng _ _ 2128 2521 3330 3719 (by omega) lchunk6_rng lchunk9_rng, hdisj_rng _ _ 2128 2521 3726 4133 (by omega) lchunk6_rng lchunk10_rng, hdisj_rng _ _ 2128 2521 4138 4441 (by omega) lchunk6_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 2530 2897 2902 3329 (by omega) lchunk7_rng lchunk8_rng, hdisj_rng _ _ 2530 2897 3330 3719 (by omega) lchunk7_rng lchunk9_rng, hdisj_rng _ _ 2530 2897 3726 4133 (by omega) lchunk7_rng lchunk10_rng, hdisj_rng _ _ 2530 2897 4138 4441 (by omega) lchunk7_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 2902 3329 3330 3719 (by omega) lchunk8_rng lchunk9_rng, hdisj_rng _ _ 2902 3329 3726 4133 (by omega) lchunk8_rng lchunk10_rng, hdisj_rng _ _ 2902 3329 4138 4441 (by omega) lchunk8_rng lchunk11_rng⟩,
      ⟨hdisj_rng _ _ 3330 3719 3726 4133 (by omega) lchunk9_rng lchunk10_rng, hdisj_rng _ _ 3330 3719 4138 4441 (by omega) lchunk9_rng lchunk11_rng⟩,
      hdisj_rng _ _ 3726 4133 4138 4441 (by omega) lchunk10_rng lchunk11_rng
    ⟩
  have hflat_eq : ls.flatten = allPrimes603 := by
    simp [ls, allPrimes603, largePrimes584]
  rw [← hflat_eq]
  exact hflat ls hnd hpw

private lemma count_prime_ge_603 : 603 ≤ Nat.count Nat.Prime 4442 := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : allPrimes603.toFinset ⊆ (Finset.range 4442).filter Nat.Prime := by
    intro p hp
    have hmem : p ∈ allPrimes603 := List.mem_toFinset.mp hp
    rcases List.mem_append.mp hmem with hs | hl
    · have hpr := smallPrimes19_prime p hs
      have hle : p ≤ 67 := by
        simp only [smallPrimes19, List.mem_cons, List.not_mem_nil, or_false] at hs
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
    · have hok := large_prime hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hok.2⟩
  have hcard : allPrimes603.toFinset.card = 603 := by
    rw [List.toFinset_card_of_nodup allPrimes603_nodup, allPrimes603_len]
  calc 603 = allPrimes603.toFinset.card := hcard.symm
    _ ≤ ((Finset.range 4442).filter Nat.Prime).card := Finset.card_le_card hsub


private lemma prime_600_le : Nat.nth Nat.Prime 600 ≤ 4441 := by
  by_contra h
  push Not at h
  have h1 : Nat.count Nat.Prime 4442 ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime 600) :=
    Nat.count_monotone Nat.Prime (by omega)
  have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime 600) = 600 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 600
  have h3 := count_prime_ge_603
  omega

private lemma count_prime_1050_lt : Nat.count Nat.Prime 1050 < 301 := by
  rw [Nat.count_eq_card_filter_range]
  let cop30 := (Finset.range 1050).filter (fun n => Nat.gcd n 30 = 1)
  have hsub : (Finset.range 1050).filter Nat.Prime ⊆ {2, 3, 5} ∪ cop30 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, cop30, Finset.mem_filter,
      Finset.mem_range]
    by_cases h2 : p = 2; · left; left; exact h2
    by_cases h3 : p = 3; · left; right; left; exact h3
    by_cases h5 : p = 5; · left; right; right; exact h5
    right
    refine ⟨hp.1, ?_⟩
    have hnd2 : ¬ 2 ∣ p := fun d => h2 ((hp.2.eq_one_or_self_of_dvd 2 d).resolve_left (by omega)).symm
    have hnd3 : ¬ 3 ∣ p := fun d => h3 ((hp.2.eq_one_or_self_of_dvd 3 d).resolve_left (by omega)).symm
    have hnd5 : ¬ 5 ∣ p := fun d => h5 ((hp.2.eq_one_or_self_of_dvd 5 d).resolve_left (by omega)).symm
    have hc2 : Nat.Coprime p 2 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd2 |>.symm
    have hc3 : Nat.Coprime p 3 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd3 |>.symm
    have hc5 : Nat.Coprime p 5 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd5 |>.symm
    have h30 : (30 : ℕ) = 2 * (3 * 5) := rfl
    rw [h30]
    exact hc2.mul_right (hc3.mul_right hc5)
  have hblock : ∀ k : ℕ, ((Finset.Ico (30 * k) (30 * (k + 1))).filter (fun n => Nat.gcd n 30 = 1)).card = 8 := by
    intro k
    have hbij : ((Finset.Ico (30 * k) (30 * (k + 1))).filter (fun n => Nat.gcd n 30 = 1)).card =
        ((Finset.range 30).filter (fun r => Nat.gcd r 30 = 1)).card := by
      refine Finset.card_bij (fun n _ => n % 30) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ico] at hn
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by omega), ?_⟩
        rw [← Nat.gcd_rec 30 n, Nat.gcd_comm]
        exact hn.2
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨30 * k + r, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hmod : (30 * k + r) % 30 = r := by omega
        rw [Nat.gcd_comm, Nat.gcd_rec 30 (30 * k + r), hmod]
        exact hr.2
    rw [hbij]
    decide
  have hcop : cop30.card ≤ 280 := by
    have heq : cop30 = (Finset.range 35).biUnion (fun k => (Finset.Ico (30 * k) (30 * (k + 1))).filter (fun n => Nat.gcd n 30 = 1)) := by
      ext n
      simp only [cop30, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨hn, hg⟩
        exact ⟨n / 30, by omega, ⟨by omega, by omega⟩, hg⟩
      · rintro ⟨k, hk, ⟨hlo, hhi⟩, hg⟩
        exact ⟨by omega, hg⟩
    rw [heq]
    calc ((Finset.range 35).biUnion _).card
        ≤ ∑ k ∈ Finset.range 35, ((Finset.Ico (30 * k) (30 * (k + 1))).filter (fun n => Nat.gcd n 30 = 1)).card :=
          Finset.card_biUnion_le
      _ = ∑ _k ∈ Finset.range 35, 8 := Finset.sum_congr rfl (fun k _ => hblock k)
      _ = 280 := by norm_num
  have hcard : ((Finset.range 1050).filter Nat.Prime).card ≤ 3 + cop30.card :=
    calc ((Finset.range 1050).filter Nat.Prime).card
        ≤ ({2, 3, 5} ∪ cop30).card := Finset.card_le_card hsub
      _ ≤ ({2, 3, 5} : Finset ℕ).card + cop30.card := Finset.card_union_le _ _
      _ ≤ 3 + cop30.card := by norm_num
  have hcast : ({x ∈ Finset.range 1050 | Nat.Prime x}).card =
      ((Finset.range 1050).filter Nat.Prime).card := by congr 1
  omega

private lemma prime_301_ge : 1024 ≤ Nat.nth Nat.Prime 301 := by
  by_contra h
  push Not at h
  have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime 301) ≤ Nat.count Nat.Prime 1050 :=
    Nat.count_monotone Nat.Prime (by omega)
  have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime 301) = 301 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 301
  have h3 := count_prime_1050_lt
  omega

private lemma next_prime_le_of_prime {j q : ℕ} (hq : q.Prime) (hgt : Nat.nth Nat.Prime j < q) :
    Nat.nth Nat.Prime (j + 1) ≤ q := by
  have hc : j + 1 < Nat.count Nat.Prime (q + 1) := by
    have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime j + 1) ≤ Nat.count Nat.Prime q :=
      Nat.count_monotone Nat.Prime (by omega)
    have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime j + 1) = j + 1 := by
      rw [Nat.count_succ, if_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j),
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime j]
    have h3 : Nat.count Nat.Prime (q + 1) = Nat.count Nat.Prime q + 1 := by
      rw [Nat.count_succ, if_pos hq]
    omega
  by_contra h
  push Not at h
  have h1 : Nat.count Nat.Prime (q + 1) ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime (j + 1)) :=
    Nat.count_monotone Nat.Prime (by omega)
  have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime (j + 1)) = j + 1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (j + 1)
  omega

private lemma exists_ladder_prime {p : ℕ} (hlo : 1024 ≤ p) (hhi : p ≤ 4441) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p + 316 := by
  by_cases h1 : p < 1327
  · exact ⟨1327, by norm_num, h1, by omega⟩
  by_cases h2 : p < 1637
  · exact ⟨1637, by norm_num, h2, by omega⟩
  by_cases h3 : p < 1951
  · exact ⟨1951, by norm_num, h3, by omega⟩
  by_cases h4 : p < 2267
  · exact ⟨2267, by norm_num, h4, by omega⟩
  by_cases h5 : p < 2579
  · exact ⟨2579, by norm_num, h5, by omega⟩
  by_cases h6 : p < 2887
  · exact ⟨2887, by norm_num, h6, by omega⟩
  by_cases h7 : p < 3203
  · exact ⟨3203, by norm_num, h7, by omega⟩
  by_cases h8 : p < 3517
  · exact ⟨3517, by norm_num, h8, by omega⟩
  by_cases h9 : p < 3833
  · exact ⟨3833, by norm_num, h9, by omega⟩
  by_cases h10 : p < 4139
  · exact ⟨4139, by norm_num, h10, by omega⟩
  exact ⟨4451, by norm_num, by omega, by omega⟩

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro j hlo hhi _
  have hp_lo : 1024 ≤ Nat.nth Nat.Prime j :=
    le_trans prime_301_ge (Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega))
  have hp_hi : Nat.nth Nat.Prime j ≤ 4441 :=
    le_trans (Nat.nth_monotone Nat.infinite_setOfPred_prime hhi) prime_600_le
  obtain ⟨q, hqp, hpq, hqle⟩ := exists_ladder_prime hp_lo hp_hi
  have hnext : Nat.nth Nat.Prime (j + 1) ≤ q := next_prime_le_of_prime hqp hpq
  have hgap : Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j ≤ 316 := by omega
  have hlog : 10 ≤ Nat.log 2 (Nat.nth Nat.Prime j + 1) := by
    rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
    norm_num
    omega
  have hpow : 100000 ≤ (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5 :=
    calc (100000 : ℕ) = 10 ^ 5 := by norm_num
      _ ≤ (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5 := Nat.pow_le_pow_left hlog 5
  have hsq : (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 ≤ 316 ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have h316 : (316 : ℕ) ^ 2 ≤ 100000 := by norm_num
  omega
