import OMAReductions.R_oeis_a380414_R2_H3_R1_H4_R1

-- Prime power and totient verification adapted from the sibling proof oeis-a380414.R2.H2.
namespace FoldJ0
private def getJ (s i : ℕ) : ℕ := (s / 262144^i) % 262144

private def InJ (s x : ℕ) : Prop := ∃ i, getJ s i = x + 1

private def Link (xs : List ℕ) (s d : ℕ) : Prop :=
  ∀ x, InJ s x → InJ d (xs.foldr (fun i y => (i+y).totient) x)

private def pp86 : List ℕ := [347,349,353,359,361,367,373,379,383,389,397,401,409,419,421]
private def pp101 : List ℕ := [431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]
private def pp116 : List ℕ := [512,521,523,529,541,547,557,563,569,571,577,587,593,599,601]
private def pp131 : List ℕ := [607,613,617,619,625,631,641,643,647,653,659,661,673,677,683]
private def pp146 : List ℕ := [691,701,709,719,727,729,733,739,743,751,757,761,769,773,787]
private def pp161 : List ℕ := [797,809,811,821,823,827,829,839,841,853,857,859,863,877,881]
private def pp176 : List ℕ := [883,887,907,911,919,929,937,941,947,953,961,967,971,977,983]
private def pp191 : List ℕ := [991,997,1009,1013,1019,1021,1024,1031,1033,1039,1049,1051,1061,1063,1069]
private def pp206 : List ℕ := [1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187]
private def pp221 : List ℕ := [1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291]
private def pp236 : List ℕ := [1297,1301,1303,1307,1319,1321,1327,1331,1361,1367,1369,1373,1381,1399,1409]
private def pp251 : List ℕ := [1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493]
private def pp266 : List ℕ := [1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607]
private def pp281 : List ℕ := [1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1681,1693,1697,1699,1709]
private def pp296 : List ℕ := [1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831]
private def pp311 : List ℕ := [1847,1849,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949]
private def pp326 : List ℕ := [1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2048,2053]
private def pp341 : List ℕ := [2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153]
private def pp356 : List ℕ := [2161,2179,2187,2197,2203,2207,2209,2213,2221,2237,2239,2243,2251,2267,2269]
private def pp371 : List ℕ := [2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377]
private def pp386 : List ℕ := [2381,2383,2389,2393,2399,2401,2411,2417,2423,2437,2441,2447,2459,2467,2473]
private def pp401 : List ℕ := [2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621]
private def pp416 : List ℕ := [2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713]
private def pp431 : List ℕ := [2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2809,2819]
private def pp446 : List ℕ := [2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953]
private def pp461 : List ℕ := [2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079]
private def pp476 : List ℕ := [3083,3089,3109,3119,3121,3125,3137,3163,3167,3169,3181,3187,3191,3203,3209]
private def pp491 : List ℕ := [3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329]
private def pp506 : List ℕ := [3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461]
private def pp521 : List ℕ := [3463,3467,3469,3481,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557]
private def pp536 : List ℕ := [3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673]
private def pp551 : List ℕ := [3677,3691,3697,3701,3709,3719,3721,3727,3733,3739,3761,3767,3769,3779,3793]
private def pp566 : List ℕ := [3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917]
private def pp581 : List ℕ := [3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027]
private def pp596 : List ℕ := [4049,4051,4057,4073,4079,4091,4093,4096,4099,4111,4127,4129,4133,4139,4153]
private def pp611 : List ℕ := [4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271]
private def pp626 : List ℕ := [4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421]
private def pp641 : List ℕ := [4423,4441,4447,4451,4457,4463,4481,4483,4489,4493,4507,4513,4517,4519,4523]
private def pp656 : List ℕ := [4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657]
private def pp671 : List ℕ := [4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793]
private def pp686 : List ℕ := [4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4913,4919,4931,4933]
private def pp701 : List ℕ := [4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023]
private def pp716 : List ℕ := [5039,5041,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167]
private def pp731 : List ℕ := [5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303]
private def pp746 : List ℕ := [5309,5323,5329,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431]
private def pp761 : List ℕ := [5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531]
private def pp776 : List ℕ := [5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669]
private def pp791 : List ℕ := [5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807]
private def pp806 : List ℕ := [5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903]
private def pp821 : List ℕ := [5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073]
private def pp836 : List ℕ := [6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203]
private def pp851 : List ℕ := [6211,6217,6221,6229,6241,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311]
private def pp866 : List ℕ := [6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427]
private def pp881 : List ℕ := [6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6561,6563,6569,6571]
private def pp896 : List ℕ := [6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703]
private def pp911 : List ℕ := [6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833]
private def pp926 : List ℕ := [6841,6857,6859,6863,6869,6871,6883,6889,6899,6907,6911,6917,6947,6949,6959]
private def pp941 : List ℕ := [6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069]
private def pp956 : List ℕ := [7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219]
private def pp971 : List ℕ := [7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369]
private def pp986 : List ℕ := [7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523]
private def pp1001 : List ℕ := [7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621]
private def pp1016 : List ℕ := [7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753]
private def pp1031 : List ℕ := [7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901]
private def pp1046 : List ℕ := [7907,7919,7921,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053]
private def pp1061 : List ℕ := [8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179]
private def pp1076 : List ℕ := [8191,8192,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293]
private def pp1091 : List ℕ := [8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443]
private def pp1106 : List ℕ := [8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599]
private def pp1121 : List ℕ := [8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699]
private def pp1134 : List ℕ := [8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803]
private def pp1146 : List ℕ := [8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893]
private def pp1158 : List ℕ := [8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011]
private def pp1170 : List ℕ := [9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133]
private def img86 : ℕ := 2401
private def qsJ0 := pp86 ++ pp101
private def qsJ1 := pp116 ++ pp131
private def qsJ2 := pp146 ++ pp161
private def qsJ3 := pp176 ++ pp191
private def qsJ4 := pp206 ++ pp221
private def qsJ5 := pp236 ++ pp251
private def qsJ6 := pp266 ++ pp281
private def qsJ7 := pp296 ++ pp311
private def qsJ8 := pp326 ++ pp341
private def qsJ9 := pp356 ++ pp371
private def qsJ10 := pp386 ++ pp401
private def qsJ11 := pp416 ++ pp431
private def qsJ12 := pp446 ++ pp461
private def qsJ13 := pp476 ++ pp491
private def qsJ14 := pp506 ++ pp521
private def qsJ15 := pp536 ++ pp551
private def qsJ16 := pp566 ++ pp581
private def qsJ17 := pp596 ++ pp611
private def qsJ18 := pp626 ++ pp641
private def qsJ19 := pp656 ++ pp671
private def qsJ20 := pp686 ++ pp701
private def qsJ21 := pp716 ++ pp731
private def qsJ22 := pp746 ++ pp761
private def qsJ23 := pp776 ++ pp791
private def qsJ24 := pp806 ++ pp821
private def qsJ25 := pp836 ++ pp851
private def qsJ26 := pp866 ++ pp881
private def qsJ27 := pp896 ++ pp911
private def qsJ28 := pp926 ++ pp941
private def qsJ29 := pp956 ++ pp971
private def qsJ30 := pp986 ++ pp1001
private def qsJ31 := pp1016 ++ pp1031
private def qsJ32 := pp1046 ++ pp1061
private def qsJ33 := pp1076 ++ pp1091
private def qsJ34 := pp1106 ++ pp1121
private def qsJ35 := pp1134 ++ pp1146
private def qsJ36 := pp1158 ++ pp1170
private def qsJ37 := qsJ0 ++ qsJ1
private def qsJ38 := qsJ2 ++ qsJ3
private def qsJ39 := qsJ4 ++ qsJ5
private def qsJ40 := qsJ6 ++ qsJ7
private def qsJ41 := qsJ8 ++ qsJ9
private def qsJ42 := qsJ10 ++ qsJ11
private def qsJ43 := qsJ12 ++ qsJ13
private def qsJ44 := qsJ14 ++ qsJ15
private def qsJ45 := qsJ16 ++ qsJ17
private def qsJ46 := qsJ18 ++ qsJ19
private def qsJ47 := qsJ20 ++ qsJ21
private def qsJ48 := qsJ22 ++ qsJ23
private def qsJ49 := qsJ24 ++ qsJ25
private def qsJ50 := qsJ26 ++ qsJ27
private def qsJ51 := qsJ28 ++ qsJ29
private def qsJ52 := qsJ30 ++ qsJ31
private def qsJ53 := qsJ32 ++ qsJ33
private def qsJ54 := qsJ34 ++ qsJ35
private def qsJ55 := qsJ37 ++ qsJ38
private def qsJ56 := qsJ39 ++ qsJ40
private def qsJ57 := qsJ41 ++ qsJ42
private def qsJ58 := qsJ43 ++ qsJ44
private def qsJ59 := qsJ45 ++ qsJ46
private def qsJ60 := qsJ47 ++ qsJ48
private def qsJ61 := qsJ49 ++ qsJ50
private def qsJ62 := qsJ51 ++ qsJ52
private def qsJ63 := qsJ53 ++ qsJ54
private def qsJ64 := qsJ55 ++ qsJ56
private def qsJ65 := qsJ57 ++ qsJ58
private def qsJ66 := qsJ59 ++ qsJ60
private def qsJ67 := qsJ61 ++ qsJ62
private def qsJ68 := qsJ63 ++ qsJ36
private def qsJ69 := qsJ64 ++ qsJ65
private def qsJ70 := qsJ66 ++ qsJ67
private def qsJ71 := qsJ69 ++ qsJ70
private def qsJ72 := qsJ71 ++ qsJ68
private def img1182 : ℕ := 201508059010777665087940075289361933593315659942095369243106354500133589403283379484989632845941830725304611795393

private theorem beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b :=
  Nat.ne_of_beq_eq_false h

private theorem ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true (by rw [h]; decide))

private def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    match Nat.ble (Nat.mul d d) p with
    | false => true
    | true =>
      match Nat.beq (Nat.mod p d) 0 with
      | true => false
      | false => noDivFrom p fuel (Nat.add d 1)

private theorem noDivFrom_spec (p fuel d : ℕ) (h : noDivFrom p fuel d = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ p → ¬ (k ∣ p) := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel ih =>
    simp only [noDivFrom] at h
    cases hle : Nat.ble (Nat.mul d d) p with
    | false =>
      have hgt : p < d * d := ble_false hle
      intro k hk1 _ hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    | true =>
      rw [hle] at h
      cases hmod : Nat.beq (Nat.mod p d) 0 with
      | true => rw [hmod] at h; cases h
      | false =>
        rw [hmod] at h
        have hne : p % d ≠ 0 := beq_false hmod
        intro k hk1 hk2 hsq hdvd
        by_cases hkd : k = d
        · subst hkd
          exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h k (by omega) (by omega) hsq hdvd

private theorem noDivFrom_of_prime (p fuel d : ℕ) (hp : p.Prime) (hd : 2 ≤ d) :
    noDivFrom p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    simp only [noDivFrom]
    cases hle : Nat.ble (Nat.mul d d) p with
    | false => rfl
    | true =>
      have hsq : d * d ≤ p := ble_true hle
      have hne : p % d ≠ 0 := by
        intro h0
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
        have hlt : d < p := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
      have hbf : Nat.beq (Nat.mod p d) 0 = false := by
        cases hm : Nat.beq (Nat.mod p d) 0 with
        | false => rfl
        | true => exact absurd (beq_true hm) hne
      rw [hbf]
      exact ih (d + 1) (by omega)

private theorem small_prime_500 (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 500)
    (hnd : noDivFrom p 23 2 = true) : p.Prime := by
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  have hmp : p.minFac.Prime := Nat.minFac_prime hne1
  have hmdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm2 : 2 ≤ p.minFac := hmp.two_le
  have hmlt : p.minFac < 2 + 23 := by nlinarith
  exact noDivFrom_spec p 23 2 hnd p.minFac hm2 hmlt hmsq hmdvd

private def allBin (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else f lo
  | d + 1, lo, len =>
    let half := 2 ^ d
    if len ≤ half then allBin f d lo len
    else allBin f d lo half && allBin f d (lo + half) (len - half)

private theorem allBin_true (f : ℕ → Bool) (d lo len : ℕ) (hlen : len ≤ 2 ^ d)
    (h : allBin f d lo len = true) :
    ∀ x, lo ≤ x → x < lo + len → f x = true := by
  induction d generalizing lo len with
  | zero =>
    intro x hx1 hx2
    have hlen1 : len = 1 := by omega
    subst hlen1
    have hx : x = lo := by omega
    subst hx
    simpa [allBin] using h
  | succ d ih =>
    simp only [allBin] at h
    split_ifs at h with hle
    · exact ih lo len hle h
    · simp only [Bool.and_eq_true] at h
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      intro x hx1 hx2
      by_cases hx : x < lo + 2 ^ d
      · exact ih lo (2 ^ d) le_rfl h.1 x hx1 hx
      · exact ih (lo + 2 ^ d) (len - 2 ^ d) (by omega) h.2 x (by omega) (by omega)

private def primes110 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private theorem primes110_check :
    primes110.all (fun p => 2 ≤ p && p < 500 && noDivFrom p 23 2) = true := by decide +kernel

private theorem primes110_prime : ∀ p ∈ primes110, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp primes110_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact small_prime_500 p h.1.1 h.1.2 h.2

private theorem primes110_complete_check :
    allBin (fun p => !(2 ≤ p && noDivFrom p 23 2) || primes110.contains p) 7 0 113 = true := by
  decide +kernel

private theorem prime_lt_113_mem (p : ℕ) (hp : p.Prime) (hlt : p < 113) : p ∈ primes110 := by
  have h := allBin_true _ 7 0 113 (by omega) primes110_complete_check p (by omega) (by omega)
  have h2 : 2 ≤ p := hp.two_le
  have hnd : noDivFrom p 23 2 = true := noDivFrom_of_prime p 23 2 hp (by omega)
  simp only [h2, decide_true, hnd, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h
  exact h

private def firstDiv (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: tl =>
    match Nat.beq (Nat.mod n p) 0 with
    | true => p
    | false => firstDiv n tl

private theorem firstDiv_zero (n : ℕ) (l : List ℕ) (hpos : ∀ p ∈ l, 0 < p)
    (h : firstDiv n l = 0) :
    ∀ p ∈ l, ¬ (p ∣ n) := by
  induction l with
  | nil => intro p hp; simp at hp
  | cons p tl ih =>
    simp only [firstDiv] at h
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      rw [hmod] at h
      have hp0 : 0 < p := hpos p (List.mem_cons_self ..)
      have hpz : p = 0 := h
      omega
    | false =>
      rw [hmod] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · intro hdvd; exact beq_false hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) h q htl

private theorem firstDiv_ne_zero (n : ℕ) (l : List ℕ) (hpos : ∀ p ∈ l, 0 < p)
    (hne : firstDiv n l ≠ 0) : firstDiv n l ∈ l ∧ firstDiv n l ∣ n := by
  induction l with
  | nil => simp [firstDiv] at hne
  | cons p tl ih =>
    simp only [firstDiv] at hne ⊢
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      exact ⟨List.mem_cons_self .., Nat.dvd_of_mod_eq_zero (beq_true hmod)⟩
    | false =>
      rw [hmod] at hne
      have hrec := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) hne
      exact ⟨List.mem_cons_of_mem _ hrec.1, hrec.2⟩

private def divOut (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    match Nat.beq (Nat.mod n p) 0 with
    | true => divOut p fuel (Nat.div n p)
    | false => n

private theorem divOut_eq_one (p fuel n : ℕ) (h : divOut p fuel n = 1) :
    ∃ k, n = p ^ k := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simpa [divOut] using h⟩
  | succ fuel ih =>
    simp only [divOut] at h
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      rw [hmod] at h
      rcases ih (n / p) h with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hmod)
      rw [pow_succ', ← hk, Nat.mul_div_cancel' hdvd]
    | false =>
      rw [hmod] at h
      exact ⟨0, by simpa using h⟩

private theorem divOut_pow (p fuel k : ℕ) (hp : 2 ≤ p) (hk : k ≤ fuel) :
    divOut p fuel (p ^ k) = 1 := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ fuel ih =>
    cases k with
    | zero =>
      simp only [pow_zero, divOut]
      have hmod : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      cases hm : Nat.beq (Nat.mod 1 p) 0 with
      | false => rfl
      | true => exact absurd (beq_true hm) hmod
    | succ k =>
      simp only [divOut]
      have hmod : Nat.mod (p ^ (k + 1)) p = 0 := by
        change p ^ (k + 1) % p = 0
        rw [pow_succ', Nat.mul_mod_right]
      rw [hmod]
      have hdiv : Nat.div (p ^ (k + 1)) p = p ^ k := by
        change p ^ (k + 1) / p = p ^ k
        rw [pow_succ', Nat.mul_div_right _ (by omega)]
      rw [hdiv]
      exact ih k (by omega)

private theorem divOut_dvd_and_not_dvd (p fuel n : ℕ) (hp : 2 ≤ p) (hn : n < 2 ^ fuel) :
    divOut p fuel n ∣ n ∧ (n ≠ 0 → ¬ (p ∣ divOut p fuel n)) ∧
    ∃ k, n = p ^ k * divOut p fuel n := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨dvd_refl 0, fun h => absurd rfl h, 0, by simp [divOut]⟩
  | succ fuel ih =>
    simp only [divOut]
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hmod)
      have hlt : n / p < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hle : n / p ≤ n / 2 := Nat.div_le_div_left hp (by omega)
        omega
      rcases ih (n / p) hlt with ⟨h1, h2, k, hk⟩
      refine ⟨dvd_trans h1 (Nat.div_dvd_of_dvd hdvd), fun hn0 => ?_, k + 1, ?_⟩
      · apply h2
        intro hq0
        have := Nat.mul_div_cancel' hdvd
        rw [hq0, mul_zero] at this
        exact hn0 this.symm
      · calc n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = p * (p ^ k * divOut p fuel (n / p)) := congrArg (p * ·) hk
          _ = p ^ (k + 1) * divOut p fuel (n / p) := by rw [pow_succ', mul_assoc]
    | false =>
      refine ⟨dvd_refl n, fun _ hdvd => beq_false hmod (Nat.mod_eq_zero_of_dvd hdvd), 0, by simp⟩

private def isPrimePow110 (n : ℕ) : Bool :=
  match Nat.ble 2 n with
  | false => false
  | true =>
    let p := firstDiv n primes110
    match Nat.beq p 0 with
    | true => true
    | false => Nat.beq (divOut p 14 n) 1

private theorem isPrimePow110_iff (n : ℕ) (hlt : n < 12769) :
    isPrimePow110 n = true ↔ IsPrimePow n := by
  constructor
  · intro h
    simp only [isPrimePow110] at h
    cases h2 : Nat.ble 2 n with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2] at h
      have h2le : 2 ≤ n := ble_true h2
      dsimp only at h
      cases h0 : Nat.beq (firstDiv n primes110) 0 with
      | true =>
        have hf0 : firstDiv n primes110 = 0 := beq_true h0
        have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
        have hno : ∀ p ∈ primes110, ¬ (p ∣ n) := firstDiv_zero n primes110 hpos hf0
        have hprime : n.Prime := by
          by_contra hnp
          have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hmsq : n.minFac * n.minFac ≤ n := by
            have := Nat.minFac_sq_le_self (by omega) hnp
            nlinarith
          have hmlt : n.minFac < 113 := by nlinarith
          exact hno n.minFac (prime_lt_113_mem _ hmp hmlt) (Nat.minFac_dvd n)
        exact hprime.isPrimePow
      | false =>
        rw [h0] at h
        have hfne : firstDiv n primes110 ≠ 0 := beq_false h0
        have hdiv1 : divOut (firstDiv n primes110) 14 n = 1 := beq_true h
        have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
        have hfd := firstDiv_ne_zero n primes110 hpos hfne
        have hp : (firstDiv n primes110).Prime := primes110_prime _ hfd.1
        rcases divOut_eq_one _ 14 n hdiv1 with ⟨k, hk⟩
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hk; omega
        rw [isPrimePow_nat_iff]
        exact ⟨firstDiv n primes110, k, hp, hkpos, hk.symm⟩
  · intro hpp
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨r, k, hr, hkpos, rfl⟩
    have h2le : 2 ≤ r ^ k := by
      calc 2 ≤ r := hr.two_le
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ k := Nat.pow_le_pow_right hr.pos hkpos
    simp only [isPrimePow110]
    have hb2 : Nat.ble 2 (r ^ k) = true := Nat.ble_eq.mpr h2le
    rw [hb2]
    dsimp only
    cases h0 : Nat.beq (firstDiv (r ^ k) primes110) 0 with
    | true => rfl
    | false =>
      have hfne : firstDiv (r ^ k) primes110 ≠ 0 := beq_false h0
      have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
      have hfd := firstDiv_ne_zero (r ^ k) primes110 hpos hfne
      have hp : (firstDiv (r ^ k) primes110).Prime := primes110_prime _ hfd.1
      have hdvd_r : firstDiv (r ^ k) primes110 ∣ r := hp.dvd_of_dvd_pow hfd.2
      have heq_r : firstDiv (r ^ k) primes110 = r := by
        rcases hr.eq_one_or_self_of_dvd _ hdvd_r with h1 | h2
        · exact absurd h1 hp.ne_one
        · exact h2
      rw [heq_r]
      have hk14 : k ≤ 14 := by
        by_contra hgt
        have h15 : 15 ≤ k := by omega
        have hpow : 2 ^ 15 ≤ r ^ k :=
          le_trans (Nat.pow_le_pow_right (by omega) h15) (Nat.pow_le_pow_left hr.two_le k)
        omega
      rw [divOut_pow r 14 k hr.two_le hk14]
      rfl

private def noPPBetween (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    match isPrimePow110 lo with
    | true => false
    | false => noPPBetween (Nat.add lo 1) len

private theorem noPPBetween_spec (lo len : ℕ) (hhi : lo + len ≤ 12769)
    (h : noPPBetween lo len = true) :
    ∀ m, lo ≤ m → m < lo + len → ¬ IsPrimePow m := by
  induction len generalizing lo with
  | zero => intro m h1 h2; omega
  | succ len ih =>
    simp only [noPPBetween] at h
    cases hpp_b : isPrimePow110 lo with
    | true => rw [hpp_b] at h; cases h
    | false =>
      rw [hpp_b] at h
      intro m h1 h2
      by_cases hm : m = lo
      · subst hm
        intro hpp
        have := (isPrimePow110_iff m (by omega)).mpr hpp
        rw [hpp_b] at this; cases this
      · exact ih (lo + 1) (by omega) h m (by omega) (by omega)

private theorem count_eq_of_no_pp (a b : ℕ) (hab : a ≤ b)
    (hno : ∀ m, a ≤ m → m < b → ¬ IsPrimePow m) :
    Nat.count IsPrimePow b = Nat.count IsPrimePow a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hab' : a ≤ b := by omega
      rw [Nat.count_succ, if_neg (hno b hab' (by omega)), add_zero]
      exact ih hab' (fun m hm1 hm2 => hno m hm1 (by omega))

private def checkQList : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, q :: tl =>
    match Nat.ble (Nat.add prev 1) q with
    | false => false
    | true =>
      match Nat.ble q 12768 with
      | false => false
      | true =>
        match isPrimePow110 q with
        | false => false
        | true =>
          match noPPBetween (Nat.add prev 1) (Nat.sub (Nat.sub q prev) 1) with
          | false => false
          | true => checkQList q tl

private theorem checkQList_map_aux (prev idx : ℕ) (qs : List ℕ)
    (hcnt : Nat.count IsPrimePow (prev + 1) = idx)
    (h : checkQList prev qs = true) :
    (List.range' idx qs.length).map OMA.S_oeis_a380414.q = qs ∧
    Nat.count IsPrimePow (qs.getLastD prev + 1) = idx + qs.length := by
  induction qs generalizing prev idx with
  | nil => simp [List.getLastD, hcnt]
  | cons qk tl ih =>
    simp only [checkQList] at h
    cases h1 : Nat.ble (Nat.add prev 1) qk with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble qk 12768 with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        cases h3 : isPrimePow110 qk with
        | false => rw [h3] at h; cases h
        | true =>
          rw [h3] at h
          cases h4 : noPPBetween (Nat.add prev 1) (Nat.sub (Nat.sub qk prev) 1) with
          | false => rw [h4] at h; cases h
          | true =>
            rw [h4] at h
            have hlt : prev + 1 ≤ qk := ble_true h1
            have hlt12 : qk ≤ 12768 := ble_true h2
            have hpp : IsPrimePow qk := (isPrimePow110_iff qk (by omega)).mp h3
            have hno : ∀ m, prev + 1 ≤ m → m < qk → ¬ IsPrimePow m := by
              have := noPPBetween_spec (prev + 1) (qk - prev - 1) (by omega) h4
              intro m hm1 hm2; exact this m hm1 (by omega)
            have hcnt_q : Nat.count IsPrimePow qk = idx := by
              rw [count_eq_of_no_pp (prev + 1) qk (by omega) hno, hcnt]
            have hq_eq : OMA.S_oeis_a380414.q idx = qk := by
              rw [OMA.S_oeis_a380414.q, ← hcnt_q]
              exact Nat.nth_count hpp
            have hcnt_q1 : Nat.count IsPrimePow (qk + 1) = idx + 1 := by
              rw [Nat.count_succ, if_pos hpp, hcnt_q]
            rcases ih qk (idx + 1) hcnt_q1 h with ⟨hmap, hlast⟩
            constructor
            · simp only [List.length_cons, List.range'_succ, List.map_cons, hq_eq, hmap]
            · cases tl with
              | nil => simpa [List.getLastD] using hcnt_q1
              | cons t2 tl2 =>
                have hgl : (qk :: t2 :: tl2).getLastD prev = (t2 :: tl2).getLastD qk := rfl
                rw [hgl, hlast]
                simp only [List.length_cons]
                omega

private theorem checkQList_map (prev idx len last : ℕ) (qs : List ℕ)
    (hlen : qs.length = len) (hlast : qs.getLastD prev = last)
    (hcnt : Nat.count IsPrimePow (prev + 1) = idx)
    (h : checkQList prev qs = true) :
    (List.range' idx len).map OMA.S_oeis_a380414.q = qs ∧
    Nat.count IsPrimePow (last + 1) = idx + len := by
  have hs := checkQList_map_aux prev idx qs hcnt h
  rw [hlen, hlast] at hs
  exact hs

-- Fast totient: zero-pair common path + direct Nat primitives + match Bool

private def medPrimes : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467]

private def P_med : ℕ := 10401851561705636221284813228580895845704768322117875607755226260630825169780936456872039185926704354240600574876990812823400075766832912102487739538866416281447007217404825182624369164719953037

private theorem P_med_eq : P_med = medPrimes.prod := by decide +kernel

private theorem medPrimes_check :
    medPrimes.all (fun p => 11 ≤ p && p < 500 && noDivFrom p 23 2) = true := by decide +kernel

private theorem medPrimes_prime : ∀ p ∈ medPrimes, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp medPrimes_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact small_prime_500 p (by omega) h.1.2 h.2

private theorem medPrimes_complete_check :
    allBin (fun p => !(11 ≤ p && noDivFrom p 23 2) || medPrimes.contains p) 9 0 479 = true := by
  decide +kernel

private theorem prime_11_479_mem (p : ℕ) (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p < 479) :
    p ∈ medPrimes := by
  have h := allBin_true _ 9 0 479 (by omega) medPrimes_complete_check p (by omega) (by omega)
  have hnd : noDivFrom p 23 2 = true := noDivFrom_of_prime p 23 2 hp (by omega)
  simp only [hlo, decide_true, hnd, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h
  exact h

private def isSortedList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => a < b && isSortedList (b :: tl)

private theorem isSortedList_pairwise (l : List ℕ) (h : isSortedList l = true) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl2 =>
      simp only [isSortedList, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hpw⟩
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact h.1
      · exact lt_trans h.1 (hpw.1 x hx2)

private theorem medPrimes_sorted : medPrimes.Pairwise (· < ·) :=
  isSortedList_pairwise medPrimes (by decide +kernel)

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b =>
    match Nat.beq b 0 with
    | true => a
    | false => gcdFuel fuel b (Nat.mod a b)

private theorem two_step_mod_lt (a b : ℕ) (hb : 0 < b) (hr : 0 < a % b) :
    2 * (b % (a % b)) < b := by
  have hrb : a % b < b := Nat.mod_lt a hb
  by_cases hhalf : 2 * (a % b) ≤ b
  · have := Nat.mod_lt b hr
    omega
  · have hsub : b % (a % b) = b - a % b := by
      rw [Nat.mod_eq_sub_mod (le_of_lt hrb), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem gcdFuel_eq (k a b : ℕ) (hb : b < 2 ^ k) :
    gcdFuel (2 * k) a b = Nat.gcd a b := by
  induction k generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [gcdFuel]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h2]
    simp only [gcdFuel]
    cases hb0 : Nat.beq b 0 with
    | true =>
      have := beq_true hb0
      subst this
      simp
    | false =>
      have hbne : b ≠ 0 := beq_false hb0
      cases hr0 : Nat.beq (Nat.mod a b) 0 with
      | true =>
        have hr : a % b = 0 := beq_true hr0
        rw [Nat.gcd_comm, Nat.gcd_rec, hr, Nat.gcd_zero_left]
      | false =>
        have hrne : a % b ≠ 0 := beq_false hr0
        dsimp only
        have hlt : b % (a % b) < 2 ^ k := by
          have hts := two_step_mod_lt a b (by omega) (by omega)
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        change gcdFuel (2 * k) (a % b) (b % (a % b)) = Nat.gcd a b
        rw [ih (a % b) (b % (a % b)) hlt]
        have h1 : Nat.gcd (a % b) (b % (a % b)) = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        have h2' : Nat.gcd b (a % b) = Nat.gcd a b := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [h1, h2']

private def stripDiv (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, tmp, res => (tmp, res)
  | fuel + 1, tmp, res =>
    let q := Nat.div tmp p
    match Nat.beq (Nat.mod q p) 0 with
    | true => stripDiv p fuel q (Nat.mul res p)
    | false => (q, Nat.mul res (Nat.sub p 1))

private theorem stripDiv_spec (p fuel tmp res : ℕ) (hp : p.Prime) (hdvd : p ∣ tmp)
    (htmp : tmp < 2 ^ fuel) :
    let r := stripDiv p fuel tmp res
    r.2 * r.1.totient = res * tmp.totient ∧ r.1 ∣ tmp ∧ (tmp ≠ 0 → ¬ (p ∣ r.1)) := by
  induction fuel generalizing tmp res with
  | zero =>
    have h0 : tmp = 0 := by omega
    subst h0
    simp [stripDiv]
  | succ fuel ih =>
    simp only [stripDiv]
    cases hmod2 : Nat.beq (Nat.mod (Nat.div tmp p) p) 0 with
    | true =>
      have hdvd2 : p ∣ tmp / p := Nat.dvd_of_mod_eq_zero (beq_true hmod2)
      have hlt : tmp / p < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hle : tmp / p ≤ tmp / 2 := Nat.div_le_div_left hp.two_le (by omega)
        omega
      rcases ih (tmp / p) (res * p) hdvd2 hlt with ⟨htot, hdv, hnd⟩
      dsimp only
      change (stripDiv p fuel (tmp / p) (res * p)).2 * (stripDiv p fuel (tmp / p) (res * p)).1.totient = res * tmp.totient ∧
        (stripDiv p fuel (tmp / p) (res * p)).1 ∣ tmp ∧ (tmp ≠ 0 → ¬ (p ∣ (stripDiv p fuel (tmp / p) (res * p)).1))
      refine ⟨?_, dvd_trans hdv (Nat.div_dvd_of_dvd hdvd), fun hne0 => ?_⟩
      · rw [htot, mul_assoc, ← Nat.totient_mul_of_prime_of_dvd hp hdvd2, Nat.mul_div_cancel' hdvd]
      · apply hnd
        intro hq0
        have := Nat.mul_div_cancel' hdvd
        rw [hq0, mul_zero] at this
        exact hne0 this.symm
    | false =>
      have hndvd2 : ¬ (p ∣ tmp / p) := fun h => beq_false hmod2 (Nat.mod_eq_zero_of_dvd h)
      refine ⟨?_, Nat.div_dvd_of_dvd hdvd, fun _ => hndvd2⟩
      change res * (p - 1) * (tmp / p).totient = res * tmp.totient
      rw [mul_assoc, ← Nat.totient_mul_of_prime_of_not_dvd hp hndvd2, Nat.mul_div_cancel' hdvd]

private theorem stripDiv_eq_pow_mul (p fuel tmp res : ℕ) (hp : p.Prime) (hdvd : p ∣ tmp)
    (htmp : tmp < 2 ^ fuel) :
    ∃ m, tmp = p ^ m * (stripDiv p fuel tmp res).1 := by
  induction fuel generalizing tmp res with
  | zero => exact ⟨0, by simp [stripDiv]⟩
  | succ fl ihf =>
    simp only [stripDiv]
    cases hm : Nat.beq (Nat.mod (Nat.div tmp p) p) 0 with
    | false => exact ⟨1, by rw [pow_one]; exact (Nat.mul_div_cancel' hdvd).symm⟩
    | true =>
      have hd2 : p ∣ tmp / p := Nat.dvd_of_mod_eq_zero (beq_true hm)
      have hlt2 : tmp / p < 2 ^ fl := by
        have hpow : 2 ^ (fl + 1) = 2 * 2 ^ fl := by ring
        have hle2 : tmp / p ≤ tmp / 2 := Nat.div_le_div_left hp.two_le (by omega)
        omega
      rcases ihf (tmp / p) (res * p) hd2 hlt2 with ⟨m, hm_eq⟩
      refine ⟨m + 1, ?_⟩
      calc tmp = p * (tmp / p) := (Nat.mul_div_cancel' hdvd).symm
        _ = p * (p ^ m * (stripDiv p fl (tmp / p) (res * p)).1) := congrArg (p * ·) hm_eq
        _ = p ^ (m + 1) * (stripDiv p fl (tmp / p) (res * p)).1 := by rw [pow_succ', mul_assoc]

private def stripMedFuel (fuel : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], tmp, res, _ => (tmp, res)
  | p :: tl, tmp, res, g =>
    match Nat.beq g 1 with
    | true => (tmp, res)
    | false =>
      match Nat.ble (Nat.mul p p) g with
      | false => stripDiv g fuel tmp res
      | true =>
        match Nat.beq (Nat.mod g p) 0 with
        | true =>
          let r := stripDiv p fuel tmp res
          stripMedFuel fuel tl r.1 r.2 (divOut p fuel (Nat.div g p))
        | false => stripMedFuel fuel tl tmp res g

private theorem stripMedFuel_spec (fuel : ℕ) (l : List ℕ) (tmp res g : ℕ)
    (htmp : tmp < 2 ^ fuel) (htmp0 : tmp ≠ 0) (hg : g < 2 ^ fuel) (hg0 : g ≠ 0)
    (hg_dvd_tmp : g ∣ tmp)
    (hpr : ∀ q ∈ l, q.Prime) (hsorted : l.Pairwise (· < ·))
    (hsub : ∀ q, q.Prime → q ∣ g → q ∈ l) :
    let r := stripMedFuel fuel l tmp res g
    r.2 * r.1.totient = res * tmp.totient ∧ r.1 ∣ tmp ∧
    (∀ q, q.Prime → q ∣ g → ¬ (q ∣ r.1)) := by
  induction l generalizing tmp res g with
  | nil =>
    refine ⟨rfl, dvd_refl tmp, fun q hq hdvd => ?_⟩
    exact absurd (hsub q hq hdvd) (by simp)
  | cons p tl ih =>
    simp only [stripMedFuel]
    have hp : p.Prime := hpr p (List.mem_cons_self ..)
    have htl_pr : ∀ q ∈ tl, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    rw [List.pairwise_cons] at hsorted
    cases hg1 : Nat.beq g 1 with
    | true =>
      have := beq_true hg1
      subst this
      exact ⟨rfl, dvd_refl tmp, fun q hq hdvd => absurd hdvd hq.not_dvd_one⟩
    | false =>
      have hgne1 : g ≠ 1 := beq_false hg1
      cases hle : Nat.ble (Nat.mul p p) g with
      | false =>
        have hgt : g < p * p := ble_false hle
        have hg_prime : g.Prime := by
          by_contra hnp
          have hmp : g.minFac.Prime := Nat.minFac_prime hgne1
          have hmdvd : g.minFac ∣ g := Nat.minFac_dvd g
          have hmem : g.minFac ∈ p :: tl := hsub g.minFac hmp hmdvd
          have hp_le : p ≤ g.minFac := by
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact le_rfl
            · exact le_of_lt (hsorted.1 _ htl)
          have hmsq : g.minFac * g.minFac ≤ g := by
            have := Nat.minFac_sq_le_self (by omega) hnp
            nlinarith
          have : p * p ≤ g.minFac * g.minFac := Nat.mul_le_mul hp_le hp_le
          omega
        rcases stripDiv_spec g fuel tmp res hg_prime hg_dvd_tmp htmp with ⟨htot, hdv, hnd⟩
        refine ⟨htot, hdv, fun q hq hqg => ?_⟩
        rcases hg_prime.eq_one_or_self_of_dvd q hqg with hq1 | rfl
        · exact absurd hq1 hq.ne_one
        · exact hnd htmp0
      | true =>
        cases hmod : Nat.beq (Nat.mod g p) 0 with
        | true =>
          have hpg : p ∣ g := Nat.dvd_of_mod_eq_zero (beq_true hmod)
          have hptmp : p ∣ tmp := dvd_trans hpg hg_dvd_tmp
          rcases stripDiv_spec p fuel tmp res hp hptmp htmp with ⟨htot1, hdv1, hnd1⟩
          have hgdiv_lt : g / p < 2 ^ fuel :=
            lt_of_le_of_lt (Nat.div_le_self g p) hg
          have hgdiv_ne0 : g / p ≠ 0 := by
            intro h0; have := Nat.mul_div_cancel' hpg; rw [h0, mul_zero] at this; exact hg0 this.symm
          rcases divOut_dvd_and_not_dvd p fuel (g / p) hp.two_le hgdiv_lt with ⟨hg'dvd0, hg'nd, k, hgk0⟩
          have hg'dvd : divOut p fuel (g / p) ∣ g := dvd_trans hg'dvd0 (Nat.div_dvd_of_dvd hpg)
          have hgk : g = p ^ (k + 1) * divOut p fuel (g / p) := by
            calc g = p * (g / p) := (Nat.mul_div_cancel' hpg).symm
              _ = p * (p ^ k * divOut p fuel (g / p)) := congrArg (p * ·) hgk0
              _ = p ^ (k + 1) * divOut p fuel (g / p) := by rw [pow_succ', mul_assoc]
          have htmp1_lt : (stripDiv p fuel tmp res).1 < 2 ^ fuel :=
            lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdv1) htmp
          have htmp1_ne0 : (stripDiv p fuel tmp res).1 ≠ 0 := by
            intro h0; rw [h0] at hdv1; exact htmp0 (Nat.eq_zero_of_zero_dvd hdv1)
          have hg'_lt : divOut p fuel (g / p) < 2 ^ fuel :=
            lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg'dvd) hg
          have hg'_ne0 : divOut p fuel (g / p) ≠ 0 := by
            intro h0; rw [h0] at hg'dvd; exact hg0 (Nat.eq_zero_of_zero_dvd hg'dvd)
          have hg'_dvd_tmp1 : divOut p fuel (g / p) ∣ (stripDiv p fuel tmp res).1 := by
            have hcop : Nat.Coprime (divOut p fuel (g / p)) p :=
              (hp.coprime_iff_not_dvd.mpr (hg'nd hgdiv_ne0)).symm
            have htmp_eq : ∃ m, tmp = p ^ m * (stripDiv p fuel tmp res).1 :=
              stripDiv_eq_pow_mul p fuel tmp res hp hptmp htmp
            rcases htmp_eq with ⟨m, hm_eq⟩
            have hd_tmp : divOut p fuel (g / p) ∣ p ^ m * (stripDiv p fuel tmp res).1 := by
              rw [← hm_eq]; exact dvd_trans hg'dvd hg_dvd_tmp
            exact (hcop.pow_right m).dvd_of_dvd_mul_left hd_tmp
          have hsub' : ∀ q, q.Prime → q ∣ divOut p fuel (g / p) → q ∈ tl := by
            intro q hq hqg'
            have hmem := hsub q hq (dvd_trans hqg' hg'dvd)
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact absurd hqg' (hg'nd hgdiv_ne0)
            · exact htl
          rcases ih _ _ _ htmp1_lt htmp1_ne0 hg'_lt hg'_ne0 hg'_dvd_tmp1 htl_pr hsorted.2 hsub' with ⟨htot2, hdv2, hnd2⟩
          refine ⟨htot2.trans htot1, dvd_trans hdv2 hdv1, fun q hq hqg => ?_⟩
          by_cases hqp : q = p
          · subst hqp
            intro hq2
            exact hnd1 htmp0 (dvd_trans hq2 hdv2)
          · rw [hgk] at hqg
            rcases hq.dvd_mul.mp hqg with hqp_pow | hqg'
            · have hd1 : q ∣ p := hq.dvd_of_dvd_pow hqp_pow
              rcases hp.eq_one_or_self_of_dvd q hd1 with h1 | h2
              · exact absurd h1 hq.ne_one
              · exact absurd h2 hqp
            · exact hnd2 q hq hqg'
        | false =>
          have hsub' : ∀ q, q.Prime → q ∣ g → q ∈ tl := by
            intro q hq hqg
            have hmem := hsub q hq hqg
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact absurd (Nat.mod_eq_zero_of_dvd hqg) (beq_false hmod)
            · exact htl
          exact ih tmp res g htmp htmp0 hg hg0 hg_dvd_tmp htl_pr hsorted.2 hsub'

private def fastAfter7Aux (fuel gfuel P : ℕ) (l : List ℕ) (tmp res : ℕ) : ℕ :=
  match Nat.beq tmp 1 with
  | true => res
  | false =>
    match Nat.ble 121 tmp with
    | false => Nat.mul res (Nat.sub tmp 1)
    | true =>
      let g := gcdFuel gfuel tmp (Nat.mod P tmp)
      match Nat.beq g 1 with
      | true => Nat.mul res (Nat.sub tmp 1)
      | false =>
        match Nat.ble 121 g with
        | false =>
          let r5 := stripDiv g fuel tmp res
          match Nat.beq r5.1 1 with
          | true => r5.2
          | false => Nat.mul r5.2 (Nat.sub r5.1 1)
        | true =>
          let r5 := stripMedFuel fuel l tmp res g
          match Nat.beq r5.1 1 with
          | true => r5.2
          | false => Nat.mul r5.2 (Nat.sub r5.1 1)

private def fastTotientAux (fuel gfuel P : ℕ) (l : List ℕ) (n : ℕ) : ℕ :=
  let (t1, r1) :=
    match Nat.beq (Nat.mod n 2) 0 with
    | true => stripDiv 2 fuel n 1
    | false => (n, 1)
  let (t2, r2) :=
    match Nat.beq (Nat.mod t1 3) 0 with
    | true => stripDiv 3 fuel t1 r1
    | false => (t1, r1)
  let (t3, r3) :=
    match Nat.beq (Nat.mod t2 5) 0 with
    | true => stripDiv 5 fuel t2 r2
    | false => (t2, r2)
  match Nat.beq (Nat.mod t3 7) 0 with
  | true =>
    let r4 := stripDiv 7 fuel t3 r3
    fastAfter7Aux fuel gfuel P l r4.1 r4.2
  | false =>
    fastAfter7Aux fuel gfuel P l t3 r3

-- Fast specialized version with ZERO pair allocation on common path
private def fastAfter7 (tmp res : ℕ) : ℕ := fastAfter7Aux 18 36 P_med medPrimes tmp res

private def fast7 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 7) 0 with
  | true => let r := stripDiv 7 18 tmp res; fastAfter7 r.1 r.2
  | false => fastAfter7 tmp res

private def fast5 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 5) 0 with
  | true => let r := stripDiv 5 18 tmp res; fast7 r.1 r.2
  | false => fast7 tmp res

private def fast3 (tmp res : ℕ) : ℕ :=
  match Nat.beq (Nat.mod tmp 3) 0 with
  | true => let r := stripDiv 3 18 tmp res; fast5 r.1 r.2
  | false => fast5 tmp res

private def fastTotient (n : ℕ) : ℕ :=
  match Nat.beq (Nat.mod n 2) 0 with
  | true => let r := stripDiv 2 18 n 1; fast3 r.1 r.2
  | false => fast3 n 1

private theorem prime_of_no_small_7 (x : ℕ) (h2 : 2 ≤ x) (hlt : x < 121)
    (h2d : ¬ 2 ∣ x) (h3d : ¬ 3 ∣ x) (h5d : ¬ 5 ∣ x) (h7d : ¬ 7 ∣ x) : x.Prime := by
  by_contra hnp
  have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hmsq : x.minFac * x.minFac ≤ x := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm11 : x.minFac < 11 := by nlinarith
  have h2l := hmp.two_le
  interval_cases h : x.minFac
  · exact h2d hmdvd
  · exact h3d hmdvd
  · exact absurd hmp (by decide)
  · exact h5d hmdvd
  · exact absurd hmp (by decide)
  · exact h7d hmdvd
  · exact absurd hmp (by decide)
  · exact absurd hmp (by decide)
  · exact absurd hmp (by decide)

private theorem prime_of_no_small_439 (l : List ℕ)
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 479 → q ∈ l)
    (x : ℕ) (h2 : 2 ≤ x) (hlt : x < 229441)
    (h2d : ¬ 2 ∣ x) (h3d : ¬ 3 ∣ x) (h5d : ¬ 5 ∣ x) (h7d : ¬ 7 ∣ x)
    (hmed : ∀ q ∈ l, ¬ (q ∣ x)) : x.Prime := by
  by_contra hnp
  have hmp : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hmsq : x.minFac * x.minFac ≤ x := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm479 : x.minFac < 479 := by nlinarith
  by_cases h11 : 11 ≤ x.minFac
  · exact hmed x.minFac (hl_compl _ hmp h11 hm479) hmdvd
  · have h2l := hmp.two_le
    interval_cases h : x.minFac
    · exact h2d hmdvd
    · exact h3d hmdvd
    · exact absurd hmp (by decide)
    · exact h5d hmdvd
    · exact absurd hmp (by decide)
    · exact h7d hmdvd
    · exact absurd hmp (by decide)
    · exact absurd hmp (by decide)
    · exact absurd hmp (by decide)

private theorem dvd_P_med_of_mem (q : ℕ) (hq : q ∈ medPrimes) : q ∣ P_med := by
  rw [P_med_eq]
  exact List.dvd_prod hq

private theorem prime_dvd_P_med_mem (q : ℕ) (hq : q.Prime) (hdvd : q ∣ P_med) : q ∈ medPrimes := by
  rw [P_med_eq] at hdvd
  have hgo : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → q ∣ l.prod → q ∈ l := by
    intro l hpr hdl
    induction l with
    | nil => simp at hdl; exact absurd hdl hq.ne_one
    | cons p tl ih =>
      simp only [List.prod_cons] at hdl
      rcases hq.dvd_mul.mp hdl with h1 | h2
      · have hp := hpr p (List.mem_cons_self ..)
        rcases hp.eq_one_or_self_of_dvd q h1 with hq1 | rfl
        · exact absurd hq1 hq.ne_one
        · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) h2)
  exact hgo medPrimes medPrimes_prime hdvd

private theorem fastAfter7Aux_eq (fuel gfuel P : ℕ) (l : List ℕ)
    (hgf : gfuel = 2 * fuel)
    (hl_pr : ∀ q ∈ l, q.Prime) (hl_sorted : l.Pairwise (· < ·))
    (hl_compl : ∀ q, q.Prime → 11 ≤ q → q < 479 → q ∈ l)
    (hP1 : ∀ q ∈ l, q ∣ P) (hP2 : ∀ q, q.Prime → q ∣ P → q ∈ l)
    (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_lt : t4 < 2 ^ fuel) (ht4_hi : t4 < 229000)
    (hno2 : ¬ 2 ∣ t4) (hno3 : ¬ 3 ∣ t4) (hno5 : ¬ 5 ∣ t4) (hno7 : ¬ 7 ∣ t4) :
    fastAfter7Aux fuel gfuel P l t4 r4 = r4 * t4.totient := by
  simp only [fastAfter7Aux]
  cases h41 : Nat.beq t4 1 with
  | true =>
    have ht4_1 : t4 = 1 := beq_true h41
    rw [ht4_1, Nat.totient_one, mul_one]
  | false =>
    have ht4_ne1 : t4 ≠ 1 := beq_false h41
    cases h4121 : Nat.ble 121 t4 with
    | false =>
      have ht4_lt121 : t4 < 121 := ble_false h4121
      have hp4' : t4.Prime := prime_of_no_small_7 t4 (by omega) ht4_lt121 hno2 hno3 hno5 hno7
      change r4 * (t4 - 1) = r4 * t4.totient
      rw [Nat.totient_prime hp4']
    | true =>
      have hrem_lt : P % t4 < 2 ^ fuel :=
        lt_trans (Nat.mod_lt P (by omega)) ht4_lt
      have hgcd_eq0 : gcdFuel gfuel t4 (Nat.mod P t4) = Nat.gcd t4 P := by
        rw [hgf]
        have h1 := gcdFuel_eq fuel t4 (P % t4) hrem_lt
        have h2 : Nat.gcd t4 (P % t4) = Nat.gcd t4 P := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact h1.trans h2
      generalize gcdFuel gfuel t4 (Nat.mod P t4) = g at hgcd_eq0 ⊢
      have hg_dvd_t4 : g ∣ t4 := hgcd_eq0 ▸ Nat.gcd_dvd_left t4 P
      have hg_dvd_P : g ∣ P := hgcd_eq0 ▸ Nat.gcd_dvd_right t4 P
      have hg_ne0 : g ≠ 0 := fun h => ht4_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hg_dvd_t4))
      have hg_lt : g < 2 ^ fuel := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg_dvd_t4) ht4_lt
      dsimp only
      cases hg1 : Nat.beq g 1 with
      | true =>
        have hg_1 : g = 1 := beq_true hg1
        have hno_med : ∀ q ∈ l, ¬ (q ∣ t4) := by
          intro q hq hqt4
          have hqg : q ∣ g := hgcd_eq0.symm ▸ Nat.dvd_gcd hqt4 (hP1 q hq)
          rw [hg_1] at hqg
          exact (hl_pr q hq).not_dvd_one hqg
        have hp4' : t4.Prime := prime_of_no_small_439 l hl_compl t4 (by omega) (by omega) hno2 hno3 hno5 hno7 hno_med
        change r4 * (t4 - 1) = r4 * t4.totient
        rw [Nat.totient_prime hp4']
      | false =>
        have hg_ne1 : g ≠ 1 := beq_false hg1
        cases hg121 : Nat.ble 121 g with
        | false =>
          have hg_lt121 : g < 121 := ble_false hg121
          have hg_prime : g.Prime := prime_of_no_small_7 g (by omega) hg_lt121
            (fun h => hno2 (dvd_trans h hg_dvd_t4))
            (fun h => hno3 (dvd_trans h hg_dvd_t4))
            (fun h => hno5 (dvd_trans h hg_dvd_t4))
            (fun h => hno7 (dvd_trans h hg_dvd_t4))
          have hsp5 := stripDiv_spec g fuel t4 r4 hg_prime hg_dvd_t4 ht4_lt
          generalize stripDiv g fuel t4 r4 = p5 at hsp5 ⊢
          rcases p5 with ⟨t5, r5⟩
          rcases hsp5 with ⟨ht5, hd5, hnd5⟩
          have ht5_ne0 : t5 ≠ 0 := fun h => ht4_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hd5))
          have ht5_le : t5 ≤ t4 := Nat.le_of_dvd (by omega) hd5
          dsimp only
          cases h51 : Nat.beq t5 1 with
          | true =>
            have ht5_1 : t5 = 1 := beq_true h51
            rw [← ht5, ht5_1, Nat.totient_one, mul_one]
          | false =>
            have ht5_ne1 : t5 ≠ 1 := beq_false h51
            have hno_med : ∀ q ∈ l, ¬ (q ∣ t5) := by
              intro q hq hqt5
              have hqg : q ∣ g := hgcd_eq0.symm ▸ Nat.dvd_gcd (dvd_trans hqt5 hd5) (hP1 q hq)
              rcases hg_prime.eq_one_or_self_of_dvd q hqg with h1 | rfl
              · exact absurd h1 (hl_pr q hq).ne_one
              · exact hnd5 ht4_ne0 hqt5
            have hp5' : t5.Prime := prime_of_no_small_439 l hl_compl t5 (by omega) (by omega)
              (fun h => hno2 (dvd_trans h hd5))
              (fun h => hno3 (dvd_trans h hd5))
              (fun h => hno5 (dvd_trans h hd5))
              (fun h => hno7 (dvd_trans h hd5)) hno_med
            change r5 * (t5 - 1) = r4 * t4.totient
            rw [← ht5, Nat.totient_prime hp5']
        | true =>
          have hsub : ∀ q, q.Prime → q ∣ g → q ∈ l := fun q hq hqg =>
            hP2 q hq (dvd_trans hqg hg_dvd_P)
          have hsp5 := stripMedFuel_spec fuel l t4 r4 g ht4_lt ht4_ne0 hg_lt hg_ne0 hg_dvd_t4 hl_pr hl_sorted hsub
          generalize stripMedFuel fuel l t4 r4 g = p5 at hsp5 ⊢
          rcases p5 with ⟨t5, r5⟩
          rcases hsp5 with ⟨ht5, hd5, hnd5⟩
          have ht5_ne0 : t5 ≠ 0 := fun h => ht4_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hd5))
          have ht5_le : t5 ≤ t4 := Nat.le_of_dvd (by omega) hd5
          dsimp only
          cases h51 : Nat.beq t5 1 with
          | true =>
            have ht5_1 : t5 = 1 := beq_true h51
            rw [← ht5, ht5_1, Nat.totient_one, mul_one]
          | false =>
            have ht5_ne1 : t5 ≠ 1 := beq_false h51
            have hno_med : ∀ q ∈ l, ¬ (q ∣ t5) := by
              intro q hq hqt5
              have hqg : q ∣ g := hgcd_eq0.symm ▸ Nat.dvd_gcd (dvd_trans hqt5 hd5) (hP1 q hq)
              exact hnd5 q (hl_pr q hq) hqg hqt5
            have hp5' : t5.Prime := prime_of_no_small_439 l hl_compl t5 (by omega) (by omega)
              (fun h => hno2 (dvd_trans h hd5))
              (fun h => hno3 (dvd_trans h hd5))
              (fun h => hno5 (dvd_trans h hd5))
              (fun h => hno7 (dvd_trans h hd5)) hno_med
            change r5 * (t5 - 1) = r4 * t4.totient
            rw [← ht5, Nat.totient_prime hp5']

private theorem fastAfter7_eq (t4 r4 : ℕ) (ht4_ne0 : t4 ≠ 0) (ht4_hi : t4 < 229000)
    (hno2 : ¬ 2 ∣ t4) (hno3 : ¬ 3 ∣ t4) (hno5 : ¬ 5 ∣ t4) (hno7 : ¬ 7 ∣ t4) :
    fastAfter7 t4 r4 = r4 * t4.totient :=
  fastAfter7Aux_eq 18 36 P_med medPrimes rfl medPrimes_prime medPrimes_sorted prime_11_479_mem
    dvd_P_med_of_mem prime_dvd_P_med_mem t4 r4 ht4_ne0 (by omega) ht4_hi hno2 hno3 hno5 hno7

private theorem fast7_eq (t3 r3 : ℕ) (ht3_ne0 : t3 ≠ 0) (ht3_hi : t3 < 229000)
    (hno2 : ¬ 2 ∣ t3) (hno3 : ¬ 3 ∣ t3) (hno5 : ¬ 5 ∣ t3) :
    fast7 t3 r3 = r3 * t3.totient := by
  simp only [fast7]
  cases hm : Nat.beq (Nat.mod t3 7) 0 with
  | false =>
    exact fastAfter7_eq t3 r3 ht3_ne0 ht3_hi hno2 hno3 hno5 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 7 ∣ t3 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 7 18 t3 r3 (by decide) hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 7 18 t3 r3).1 ≤ t3 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 7 18 t3 r3).1 ≠ 0 := fun h => ht3_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fastAfter7_eq _ _ hne0 (by omega)
      (fun h => hno2 (dvd_trans h hdv)) (fun h => hno3 (dvd_trans h hdv))
      (fun h => hno5 (dvd_trans h hdv)) (hnd ht3_ne0), htot]

private theorem fast5_eq (t2 r2 : ℕ) (ht2_ne0 : t2 ≠ 0) (ht2_hi : t2 < 229000)
    (hno2 : ¬ 2 ∣ t2) (hno3 : ¬ 3 ∣ t2) :
    fast5 t2 r2 = r2 * t2.totient := by
  simp only [fast5]
  cases hm : Nat.beq (Nat.mod t2 5) 0 with
  | false =>
    exact fast7_eq t2 r2 ht2_ne0 ht2_hi hno2 hno3 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 5 ∣ t2 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 5 18 t2 r2 Nat.prime_five hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 5 18 t2 r2).1 ≤ t2 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 5 18 t2 r2).1 ≠ 0 := fun h => ht2_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast7_eq _ _ hne0 (by omega)
      (fun h => hno2 (dvd_trans h hdv)) (fun h => hno3 (dvd_trans h hdv)) (hnd ht2_ne0), htot]

private theorem fast3_eq (t1 r1 : ℕ) (ht1_ne0 : t1 ≠ 0) (ht1_hi : t1 < 229000)
    (hno2 : ¬ 2 ∣ t1) :
    fast3 t1 r1 = r1 * t1.totient := by
  simp only [fast3]
  cases hm : Nat.beq (Nat.mod t1 3) 0 with
  | false =>
    exact fast5_eq t1 r1 ht1_ne0 ht1_hi hno2 (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h))
  | true =>
    have hd : 3 ∣ t1 := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 3 18 t1 r1 Nat.prime_three hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 3 18 t1 r1).1 ≤ t1 := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 3 18 t1 r1).1 ≠ 0 := fun h => ht1_ne0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast5_eq _ _ hne0 (by omega) (fun h => hno2 (dvd_trans h hdv)) (hnd ht1_ne0), htot]

private theorem fastTotient_eq (n : ℕ) (hlo : 2 ≤ n) (hhi : n < 229000) :
    fastTotient n = n.totient := by
  have hn0 : n ≠ 0 := by omega
  simp only [fastTotient]
  cases hm : Nat.beq (Nat.mod n 2) 0 with
  | false =>
    rw [fast3_eq n 1 hn0 hhi (fun h => beq_false hm (Nat.mod_eq_zero_of_dvd h)), one_mul]
  | true =>
    have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hm)
    have hsp := stripDiv_spec 2 18 n 1 Nat.prime_two hd (by omega)
    rcases hsp with ⟨htot, hdv, hnd⟩
    have hle : (stripDiv 2 18 n 1).1 ≤ n := Nat.le_of_dvd (by omega) hdv
    have hne0 : (stripDiv 2 18 n 1).1 ≠ 0 := fun h => hn0 (Nat.eq_zero_of_zero_dvd (h ▸ hdv))
    dsimp only
    rw [fast3_eq _ _ hne0 (by omega) (hnd hn0), htot, one_mul]

private def edgeJ (dst ix t : ℕ) : Bool :=
  Nat.ble 2 t && Nat.ble t 228999 &&
    Nat.beq (getJ dst (ix % 256)) (fastTotient t + 1)

private def checkJ (v dst : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, s, _ => Nat.beq s 0
  | n+1, s, ix =>
    edgeJ dst ix (v + (s % 262144 - 1)) &&
    checkJ v dst n (s / 262144) (ix / 256)

private theorem check_sound (v dst n s ix : ℕ) (h : checkJ v dst n s ix = true) :
    ∀ x, InJ s x → InJ dst (v+x).totient := by
  induction n generalizing s ix with
  | zero =>
    rw [checkJ] at h
    have h0 := beq_true h
    rintro x ⟨i,hi⟩
    simp [getJ,h0] at hi
  | succ n ih =>
    simp only [checkJ,edgeJ,Bool.and_eq_true] at h
    obtain ⟨⟨⟨lo,hi⟩,out⟩,rest⟩ := h
    rintro x ⟨i,he⟩
    cases i with
    | zero =>
      have hz : s % 262144 = x+1 := by simpa [getJ] using he
      rw [hz,Nat.add_sub_cancel] at lo hi out
      refine ⟨ix % 256,?_⟩
      rw [← fastTotient_eq _ (ble_true lo) (by have := ble_true hi; omega)]
      exact beq_true out
    | succ i =>
      apply ih _ _ rest
      refine ⟨i,?_⟩
      simpa only [getJ,Nat.div_div_eq_div_mul,pow_succ'] using he

private def traceJ : List ℕ → List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], [], s, d => Nat.beq s d
  | v::vs, (n,t,ix)::r, s, d => checkJ v t n s ix && traceJ vs r t d
  | _, _, _, _ => false

private theorem trace_sound (ks : List ℕ) (r : List (ℕ × ℕ × ℕ)) (s d : ℕ)
    (h : traceJ ks r s d = true) :
    ∀ x, InJ s x → InJ d (ks.reverse.foldr (fun i y => (i + y).totient) x) := by
  induction ks generalizing s r with
  | nil =>
    cases r with
    | nil =>
      simp only [ traceJ] at h
      have he := beq_true h
      simp [he]
    | cons => simp [traceJ] at h
  | cons k ks ih =>
    cases r with
    | nil => simp [traceJ] at h
    | cons a r =>
      obtain ⟨n,t,ix⟩ := a
      simp only [traceJ,Bool.and_eq_true] at h
      intro x hx
      rw [List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil]
      exact ih r t h.2 _ (check_sound _ _ _ _ _ h.1 x hx)

private theorem link_of_trace {s d : ℕ} {qs : List ℕ} (r : List (ℕ × ℕ × ℕ))
    (h : traceJ qs.reverse r s d = true) : Link qs s d := by
  have he := trace_sound _ _ _ _ h
  rw [List.reverse_reverse] at he
  exact he

private theorem append_link {xs ys : List ℕ} {s t u : ℕ}
    (h : Link xs t u) (k : Link ys s t) : Link (xs ++ ys) s u := by
  intro x hx
  rw [List.foldr_append]
  exact h _ (k _ hx)

private def img101 : ℕ := 792463425
private def img116 : ℕ := 490997057
private def img131 : ℕ := 1442582841
private def img146 : ℕ := 954469605
private def img161 : ℕ := 1765019805
private def img176 : ℕ := 2114196581
private def img191 : ℕ := 1132728489
private def img206 : ℕ := 2278823409
private def img221 : ℕ := 1730418401
private def img236 : ℕ := 607276183590709
private def img251 : ℕ := 806975269247655
private def img266 : ℕ := 886414810812545
private def img281 : ℕ := 841198200952129
private def img296 : ℕ := 644384655941169
private def img311 : ℕ := 809724595675009
private def img326 : ℕ := 886965367219257
private def img341 : ℕ := 1113326746345633
private def img356 : ℕ := 434202610027180334833
private def img371 : ℕ := 373565985216475180745
private def img386 : ℕ := 441011514727850057277
private def img401 : ℕ := 340059040985831977885
private def img416 : ℕ := 519878951625698326345
private def img431 : ℕ := 529391090050720347631
private def img446 : ℕ := 404694829281275295857
private def img461 : ℕ := 225337740033214239646952777
private def img476 : ℕ := 230352864199068552453174713
private def img491 : ℕ := 155899952804739696252167997
private def img506 : ℕ := 172503923710860673134375585
private def img521 : ℕ := 193999989303558621991548453
private def img536 : ℕ := 48526179872522805125116894397215
private def img551 : ℕ := 58001318909250901736470631167185
private def img566 : ℕ := 35178664505262295485393266824721
private def img581 : ℕ := 46097328349540745912786876645409
private def img596 : ℕ := 31662909542365810504290424599537
private def img611 : ℕ := 56897148476711033938803735935121
private def img626 : ℕ := 40942542134715199351250302028785
private def img641 : ℕ := 87179693668441294163404998868593
private def img656 : ℕ := 58439634006050862777230759836541
private def img671 : ℕ := 49023781371178917523358551915065
private def img686 : ℕ := 55141759238540842359772951107169
private def img701 : ℕ := 51866168317290624260800930669065
private def img716 : ℕ := 63223039077993077517538801505377
private def img731 : ℕ := 15795341477385412565692262132775931405
private def img746 : ℕ := 15586360932198463378665257490891167465
private def img761 : ℕ := 15752502946042245980210639212915217793
private def img776 : ℕ := 16328855193812340798924700761093605121
private def img791 : ℕ := 5776057204551073743573325857820104617906247
private def img806 : ℕ := 1391592858930608164206638015127744389915928185537
private def img821 : ℕ := 1745641084779735851389225303703440191707926516611
private def img836 : ℕ := 2255034349987688647399861821364373342546649446041
private def img851 : ℕ := 1469200498761963207760323755736489046032868212441
private def img866 : ℕ := 384884771798067238609152327379248931002398787423729929
private def img881 : ℕ := 445239078555829200899684633614708486273024384462771729
private def img896 : ℕ := 148960480702245051037503432765818545004811436073482254059793
private def img911 : ℕ := 103463762275034769161684210135202369778017614871355373940833
private def img926 : ℕ := 41329343348630801404941006482271551569408154986537258871507146625
private def img941 : ℕ := 26399270154660458250171053833951543521849177157737632090380587169
private def img956 : ℕ := 24460497448808023752053125859286596092347235669669137472703718937
private def img971 : ℕ := 41016006239275860123548447305218838227163583471227805043214554385
private def img986 : ℕ := 23386260101809768931144222350281357183140486705430536500802261749
private def img1001 : ℕ := 10877636968679154349279358296112320060983629686660659739701088178430145
private def img1016 : ℕ := 2110974689025693471497507602685543244142109511061683495614885679008460338721
private def img1031 : ℕ := 634130109219535661899718656318765323254948495915619635802479318153012504482308521
private def img1046 : ℕ := 630497393583004777712381852056149218078474239640787603575499357839165635594325633
private def img1061 : ℕ := 678391865738957136599676113093965774824137148872113603000395840172256061168056697
private def img1076 : ℕ := 92942961505545822730872968618679306189954591721333482516130819625335917663329169193409
private def img1091 : ℕ := 173973791096908617531503354569966831900466740592911433922309121880872222092662497649729
private def img1106 : ℕ := 45913539782907559596456064428209027267976915338554455441433120522228987736020609328086282945
private def img1121 : ℕ := 11921234151052333805513741795365460334440741475989331627269485549682960310627010438065454783430961
private def img1134 : ℕ := 1478781647023779784609776678322598439649929836552860726678410818490226630529568832940982220021181428479075745
private def img1146 : ℕ := 824811398272568150390996301422737732013180895542360537664724740110269729030247182965406402860645035245072369
private def img1158 : ℕ := 232297412421327885316101110903754036725026316448795439020013269440562206237424511010701445392903556921800230467321
private def img1170 : ℕ := 272922771934436987261834905830660746990541936131981874451767937633085735624828020814940982629418055205121681559573
private def tr86 : List (ℕ × ℕ × ℕ) := [(2,818153793,256),
   (2,927729473,256),
   (2,1034683569,256),
   (2,623117889,256),
   (2,699664333,256),
   (2,533988577,256),
   (2,608437617,256),
   (2,707527977,256),
   (2,774112925,256),
   (2,870057897,256),
   (2,887359541,256),
   (2,925108635,256),
   (2,1017382737,256),
   (2,1108609197,256),
   (2,2401,0)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link86 : Link pp86 img101 img86 :=
  link_of_trace tr86 (by decide +kernel)

private def tr101 : List (ℕ × ℕ × ℕ) := [(2,624166593,256),
   (2,553912133,1),
   (2,585369569,256),
   (2,623118617,1),
   (2,641992905,256),
   (2,767297289,256),
   (2,594282465,1),
   (2,715393353,256),
   (2,743704653,1),
   (2,830736801,256),
   (2,948176789,256),
   (2,629410127,256),
   (2,696518769,256),
   (2,809765409,256),
   (2,792463425,1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link101 : Link pp101 img116 img101 :=
  link_of_trace tr101 (by decide +kernel)

private def tr116 : List (ℕ × ℕ × ℕ) := [(2,1501827985,256),
   (2,1019481185,256),
   (2,1174671025,256),
   (2,884214089,256),
   (2,938740617,256),
   (2,931400873,256),
   (2,994315697,256),
   (2,903089249,1),
   (2,1048841105,256),
   (2,1191970761,256),
   (2,1333528897,256),
   (2,1176767313,256),
   (2,1313606729,256),
   (2,1449921393,256),
   (2,490997057,256)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link116 : Link pp116 img131 img116 :=
  link_of_trace tr116 (by decide +kernel)

private def tr131 : List (ℕ × ℕ × ℕ) := [(2,893651497,1),
   (2,822348753,1),
   (2,969149873,1),
   (2,1142164097,256),
   (2,973344019,256),
   (2,660867329,1),
   (2,830212761,256),
   (2,918817121,256),
   (2,868486113,256),
   (2,1033637463,256),
   (2,1197215081,256),
   (2,1061949185,1),
   (2,1168380105,1),
   (2,1286869793,1),
   (2,1442582841,1)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link131 : Link pp131 img146 img131 :=
  link_of_trace tr131 (by decide +kernel)

private def tr146 : List (ℕ × ℕ × ℕ) := [(2,1925452719,256),
   (2,2127826401,256),
   (2,1862537265,256),
   (2,1384385057,256),
   (2,1582566465,256),
   (2,1615072617,256),
   (2,1094978809,256),
   (2,1029966177,256),
   (2,1186204481,256),
   (2,855902561,256),
   (2,962857929,256),
   (2,1151076273,256),
   (2,1336674933,256),
   (2,1013189621,256),
   (2,954469605,256)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link146 : Link pp146 img161 img146 :=
  link_of_trace tr146 (by decide +kernel)

private def tr161 : List (ℕ × ℕ × ℕ) := [(2,1875122133,256),
   (2,1828985169,1),
   (2,1648628369,1),
   (2,1604588825,256),
   (2,1828984945,256),
   (2,2052332485,256),
   (2,2272534285,256),
   (2,1661212129,256),
   (2,1501827261,256),
   (2,1264847969,1),
   (2,1480330841,256),
   (2,1629753741,256),
   (2,1842091191,256),
   (2,1642335617,256),
   (2,1765019805,256)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link161 : Link pp161 img176 img161 :=
  link_of_trace tr161 (by decide +kernel)

private def tr176 : List (ℕ × ℕ × ℕ) := [(2,1390152753,256),
   (2,1006898273,1),
   (2,1183060011,256),
   (2,1436291057,256),
   (2,1640239979,256),
   (2,1552683665,1),
   (2,1800672657,256),
   (2,1321472801,1),
   (2,1519654277,256),
   (2,1636046065,1),
   (2,1876692065,256),
   (2,2115244015,256),
   (2,1877217169,256),
   (2,1944326919,256),
   (2,2114196581,256)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link176 : Link pp176 img191 img176 :=
  link_of_trace tr176 (by decide +kernel)

private def tr191 : List (ℕ × ℕ × ℕ) := [(2,2488537553,256),
   (2,2212763127,256),
   (2,1698961597,1),
   (2,1854149177,256),
   (2,1438913829,1),
   (2,1691097305,1),
   (2,1938037001,1),
   (2,2208046137,256),
   (2,1238110233,256),
   (2,1505497985,256),
   (2,1772361595,256),
   (2,1358172745,256),
   (2,1491341341,1),
   (2,1195642193,256),
   (2,1132728489,256)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link191 : Link pp191 img206 img191 :=
  link_of_trace tr191 (by decide +kernel)

private def tr206 : List (ℕ × ℕ × ℕ) := [(2,1881414531,256),
   (2,2139362665,256),
   (2,1982075213,256),
   (2,1887704535,256),
   (2,2189694953,256),
   (2,2114197961,256),
   (2,2319719797,256),
   (2,2372149719,256),
   (2,2000952713,256),
   (2,2291409373,256),
   (2,1707350017,1),
   (2,1749293429,1),
   (2,1708398657,1),
   (2,1994134269,256),
   (2,2278823409,256)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link206 : Link pp206 img221 img206 :=
  link_of_trace tr206 (by decide +kernel)

private def tr221 : List (ℕ × ℕ × ℕ) := [(3,593807247939633,131328),
   (3,682318217092409,131328),
   (3,725748281513385,66048),
   (3,813572055898791,131328),
   (3,692763413977281,131328),
   (3,677369937662897,131328),
   (3,2328106805,65792),
   (2,2595494921,256),
   (2,2917932065,256),
   (2,3045335277,256),
   (2,3265534241,256),
   (2,3229883873,256),
   (2,2322866289,1),
   (2,2637438385,256),
   (2,1730418401,256)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link221 : Link pp221 img236 img221 :=
  link_of_trace tr221 (by decide +kernel)

private def tr236 : List (ℕ × ℕ × ℕ) := [(3,903732376379431,131328),
   (3,999802191224021,131073),
   (3,1029214434501177,131328),
   (3,1123497381471953,131073),
   (3,1043232830266113,131328),
   (3,1137103824232033,131328),
   (3,796667712644017,131328),
   (3,888064880941885,131328),
   (3,979187100032897,131328),
   (3,1069897056787793,131328),
   (3,1014233475323265,66048),
   (3,640536054863525,66048),
   (3,486604408100961,131073),
   (3,523438231132989,131073),
   (3,607276183590709,513)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link236 : Link pp236 img251 img236 :=
  link_of_trace tr236 (by decide +kernel)

private def tr251 : List (ℕ × ℕ × ℕ) := [(3,593806716311125,131328),
   (3,596280661513297,131328),
   (3,698398112223589,131328),
   (3,631190675788425,66048),
   (3,385998509051089,131328),
   (3,460215929279119,131328),
   (3,517940156044485,66048),
   (3,604801634407873,131073),
   (3,498011887900865,513),
   (3,597380393343601,131073),
   (3,618408641304553,513),
   (3,606176203249425,66048),
   (3,682867362634765,131073),
   (3,709255890212121,131328),
   (3,806975269247655,131328)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link251 : Link pp251 img266 img251 :=
  link_of_trace tr251 (by decide +kernel)

private def tr266 : List (ℕ × ℕ × ℕ) := [(3,931908121006521,131328),
   (3,1041859703215457,131328),
   (3,1083916358523805,66048),
   (3,1063848434213073,66048),
   (3,1004475139761313,131328),
   (3,1112364705651585,131328),
   (3,1187544223716633,131328),
   (3,1294609509784367,131328),
   (3,910467398899241,66048),
   (3,1016845211800049,131328),
   (3,1122810928041153,131328),
   (3,1209260331764929,131328),
   (3,875832893772467,131328),
   (3,783472641970277,131328),
   (3,886414810812545,131328)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link266 : Link pp266 img281 img266 :=
  link_of_trace tr266 (by decide +kernel)

private def tr281 : List (ℕ × ℕ × ℕ) := [(3,648507665159953,258),
   (3,631328014081459,66048),
   (3,747876355675633,131073),
   (3,716678055074957,66048),
   (3,832126450933381,131073),
   (3,904144665977605,131328),
   (3,772615863805433,513),
   (3,799141778957953,513),
   (3,765331719334273,513),
   (3,857690452795121,131328),
   (3,969428161011377,131073),
   (3,1080753909929673,131328),
   (3,953347798736155,131328),
   (3,801615389136369,131328),
   (3,841198200952129,131328)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link281 : Link pp281 img296 img281 :=
  link_of_trace tr281 (by decide +kernel)

private def tr296 : List (ℕ × ℕ × ℕ) := [(3,935481209790185,131328),
   (3,904556322230817,66048),
   (3,609337676667187,66048),
   (3,733033206652729,131328),
   (3,743341143893345,513),
   (3,773577351894945,66048),
   (3,765331320872369,131328),
   (3,860988782158705,131073),
   (3,771928721465473,131073),
   (3,864699466129845,66048),
   (3,798316657123337,131328),
   (3,846145869063893,131328),
   (3,757634433293921,131328),
   (3,679019156872297,513),
   (3,644384655941169,513)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link296 : Link pp296 img311 img296 :=
  link_of_trace tr296 (by decide +kernel)

private def tr311 : List (ℕ × ℕ × ℕ) := [(3,816458613662637,131073),
   (3,898097677083281,131328),
   (3,1007773032913937,131328),
   (3,1028114257025521,131073),
   (3,1140813809848545,131328),
   (3,725748668438605,131328),
   (3,837074160980865,131328),
   (3,908267907979991,131328),
   (3,623494105407117,131073),
   (3,593807074924845,66048),
   (3,689465076750841,131328),
   (3,801615751944289,131328),
   (3,795843091505061,66048),
   (3,851093327455953,131073),
   (3,809724595675009,65538)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link311 : Link pp311 img326 img311 :=
  link_of_trace tr311 (by decide +kernel)

private def tr326 : List (ℕ × ℕ × ℕ) := [(3,1254339566116993,131328),
   (3,461865012694401,131328),
   (3,569067541106337,131328),
   (3,643285060425085,131328),
   (3,765331382211073,131328),
   (3,793369313023057,66048),
   (3,779350427573291,66048),
   (3,832951020689169,131328),
   (3,831301722839665,131328),
   (3,910466184648441,131073),
   (3,1047355904499393,131328),
   (3,961594518152835,131328),
   (3,1097521481131297,131328),
   (3,821956533561185,131073),
   (3,886965367219257,513)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link326 : Link pp326 img341 img326 :=
  link_of_trace tr326 (by decide +kernel)

private def tr341 : List (ℕ × ℕ × ℕ) := [(4,389130425252884783541,33751296),
   (4,427717321836338096659,50462976),
   (4,420763790400518107759,33751296),
   (4,404694860343255775537,50462976),
   (4,386824531116711755593,33751296),
   (4,330186991447258180817,33619971),
   (4,368233365640210293185,50397696),
   (4,312136574724062062265,16974336),
   (4,1143014205170113,513),
   (3,1266709644454377,131328),
   (3,1308491633140801,131328),
   (3,967367660415057,131328),
   (3,1092712531243121,131328),
   (3,989631846030657,131328),
   (3,1113326746345633,131073)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link341 : Link pp341 img356 img341 :=
  link_of_trace tr341 (by decide +kernel)

private def tr356 : List (ℕ × ℕ × ℕ) := [(4,320819462166142001601,50462976),
   (4,313217336517115258697,33751296),
   (4,347624992289638329961,50462976),
   (4,311524180969993286953,33620736),
   (4,351840539524975048097,50462976),
   (4,392120832310195269585,50397696),
   (4,401812503804454910077,50462976),
   (4,441660205698222664529,50462721),
   (4,384806867356886512625,50462976),
   (4,424546757049158216705,50332161),
   (4,456576508919531446925,50462976),
   (4,496136278953890687537,50462976),
   (4,394174412028811419233,33751296),
   (4,395291360812063267873,33751296),
   (4,434202610027180334833,50462976)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link356 : Link pp356 img371 img356 :=
  link_of_trace tr356 (by decide +kernel)

private def tr371 : List (ℕ × ℕ × ℕ) := [(4,477400596142744676013,50397696),
   (4,520094883475683027217,50462976),
   (4,321251665892971128109,50462721),
   (4,363585597910458576475,50397696),
   (4,374430300173373814369,50397696),
   (4,324278351475348091793,50462976),
   (4,328169538793666521089,33555201),
   (4,370179276372054384009,50462976),
   (4,411792669420445509263,50462976),
   (4,403181638498484759809,16974336),
   (4,444542763447554946177,50462976),
   (4,479923075105006304629,50462976),
   (4,521104147190512892569,50462721),
   (4,510908131912601320789,50462976),
   (4,373565985216475180745,33620736)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link371 : Link pp371 img386 img371 :=
  link_of_trace tr371 (by decide +kernel)

private def tr386 : List (ℕ × ℕ × ℕ) := [(4,373565992088192168193,50462976),
   (4,417989647247290939169,50462976),
   (4,454198680609263724385,50462721),
   (4,470411776157636374767,33751296),
   (4,440795949975697893109,50462976),
   (4,418529999486794870905,33751296),
   (4,316496013671010152305,50462721),
   (4,275855485003584777449,16973826),
   (4,310010889718421269553,50332161),
   (4,353245467444653596305,50462976),
   (4,388697850440239556591,50462976),
   (4,392372659917585389921,50397696),
   (4,435391207659540847553,50462976),
   (4,409882983060474176553,50462976),
   (4,441011514727850057277,50462976)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link386 : Link pp386 img401 img386 :=
  link_of_trace tr386 (by decide +kernel)

private def tr401 : List (ℕ × ℕ × ℕ) := [(4,420763541359118527405,33751296),
   (4,442957460092894846561,50462976),
   (4,489939190626167037681,50462976),
   (4,536632689684307519761,50462976),
   (4,378321683343210722095,50462976),
   (4,387292978596178307285,33751296),
   (4,419610880302945415889,16974336),
   (4,453982527894371187911,50462976),
   (4,499883109467629565873,50332161),
   (4,390859728895393153177,33751296),
   (4,369530643126914658977,33751296),
   (4,376592180139687949273,16974336),
   (4,354542663567126313473,33751296),
   (4,361892557950065329025,33751041),
   (4,340059040985831977885,33619971)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link401 : Link pp401 img416 img401 :=
  link_of_trace tr401 (by decide +kernel)

private def tr416 : List (ℕ × ℕ × ℕ) := [(4,578246325175121096561,50462721),
   (4,590171259953406553705,33751296),
   (4,616400251671422449385,50462976),
   (4,336095808166172041953,50462976),
   (4,373565942059232406885,50462976),
   (4,404982979392637776417,33751041),
   (4,385635381803495465625,33751296),
   (4,373565907425518954737,50397696),
   (4,389130360656952046157,50397696),
   (4,403397947758164587529,50462976),
   (4,446920589832625600697,33751296),
   (4,447857521212184609105,50462976),
   (4,424798795763382760049,50462976),
   (4,472464964038342487297,50462721),
   (4,519878951625698326345,50462976)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link416 : Link pp416 img431 img416 :=
  link_of_trace tr416 (by decide +kernel)

private def tr431 : List (ℕ × ℕ × ℕ) := [(4,449658648114458016025,50332161),
   (4,428690017167895441921,50462976),
   (4,470843865673956074185,50397696),
   (4,493542180831753413777,50397696),
   (4,536992722569513938813,50462976),
   (4,503269910808010963555,50397696),
   (4,442453249900203489129,50462976),
   (4,492461410928422041797,50462976),
   (4,542289401033606841235,50462976),
   (4,557745598273896074081,33751041),
   (4,560339251095929111777,50462976),
   (4,417665403192916325645,50462976),
   (4,431284331071605582457,16974336),
   (4,480427797672780639057,50462976),
   (4,529391090050720347631,50462976)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link431 : Link pp431 img446 img431 :=
  link_of_trace tr431 (by decide +kernel)

private def tr446 : List (ℕ × ℕ × ℕ) := [(5,228775676011349996013366641,17230332160),
   (5,242649871067863569859356141,17213620480),
   (5,166610369627799603487449105,17230332160),
   (5,180380810396116611726844513,17230332160),
   (5,155276636457467518501789305,17230266880),
   (5,153576627325830184801935449,17230266880),
   (5,165193615366811527525182377,17230332160),
   (5,169330460395126338317725073,17230201345),
   (5,142809465291713087864060111,17230332160),
   (5,587361111366472837897,12918456321),
   (4,638810387441776862353,50462721),
   (4,544775137337324875699,50462976),
   (4,595971533434416018441,50462721),
   (4,396912624793298414945,50462721),
   (4,404694829281275295857,33751296)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link446 : Link pp446 img461 img446 :=
  link_of_trace tr446 (by decide +kernel)

private def tr461 : List (ℕ × ℕ × ℕ) := [(5,225998822413981766490272657,17230331905),
   (5,240477653282816623429042059,17230332160),
   (5,247872934319181456073833113,17230332160),
   (5,238692671926728753659790977,17213620480),
   (5,186859980869586960911716961,12952142080),
   (5,185103212979812971822992129,12952142080),
   (5,159243513547053651661706577,8657240320),
   (5,173495653458827302956456537,17230331905),
   (5,187709977869455422231168017,17230332160),
   (5,179984189329957632182860561,12952142080),
   (5,178510809473445762953397959,12952142080),
   (5,192536291430085892340200961,17230201345),
   (5,204578198743883664810326069,17230332160),
   (5,211378371459367913844917001,17230331905),
   (5,225337740033214239646952777,17230331905)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link461 : Link pp461 img476 img461 :=
  link_of_trace tr461 (by decide +kernel)

private def tr476 : List (ℕ × ℕ × ℕ) := [(5,165023512535641188127224289,17196778240),
   (5,175110469076225261046609193,17213424385),
   (5,147909608555206748072587745,17213620225),
   (5,148098499755975960650068441,17230332160),
   (5,150516404898077232328882925,17213620480),
   (5,162700167493671866918520653,17230266880),
   (5,177651236812096924107424161,17230201345),
   (5,177717375595577868308205051,17230332160),
   (5,188994355411419812003070369,17230201345),
   (5,162983550735733729127579185,17213620480),
   (5,177717379919043128073661697,17230332160),
   (5,192441774781739502560622895,17230332160),
   (5,203444892613536804328195411,17230332160),
   (5,215798483356813228750678865,17213620480),
   (5,230352864199068552453174713,17230332160)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link476 : Link pp476 img491 img476 :=
  link_of_trace tr476 (by decide +kernel)

private def tr491 : List (ℕ × ℕ × ℕ) := [(5,188219796731686698373886481,17213620480),
   (5,131929233832213099775278859,17213620480),
   (5,128925759713961441717668865,4362208000),
   (5,125714528888337919486740593,17230266370),
   (5,141326732036449925117789537,17230201345),
   (5,155163288421337355906208325,17213620480),
   (5,134583221774150854504636199,4345561600),
   (5,150025385969942238679293053,17230332160),
   (5,165410914662265775320224809,17230332160),
   (5,146285238136406774257039185,4328719360),
   (5,149156416854015965531487693,17230266880),
   (5,138946690998533642487344529,12952142080),
   (5,152216540382707084330023137,17230332160),
   (5,151687685488840601833320013,17230332160),
   (5,155899952804739696252167997,8657240320)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link491 : Link pp491 img506 img491 :=
  link_of_trace tr491 (by decide +kernel)

private def tr506 : List (ℕ × ℕ × ℕ) := [(5,134781553600408056835097513,8657240320),
   (5,145246342154121652290734849,8657240065),
   (5,132325924110212736489899521,12918718465),
   (5,146115202246570045714223685,17230332160),
   (5,135159354160054734487310617,67305985),
   (5,151243729428364220702148761,17230266370),
   (5,165193661087805059522375073,17230332160),
   (5,163210321532687332624574269,17230332160),
   (5,153519989841561493153526889,17230332160),
   (5,169434425596951241129476499,17230266880),
   (5,185301630194131780144221875,17230332160),
   (5,197201813442864375851659505,12952142080),
   (5,141109570732107536007442745,8640528640),
   (5,156891779721948022972890441,17230332160),
   (5,172503923710860673134375585,12952142080)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link506 : Link pp506 img521 img506 :=
  link_of_trace tr506 (by decide +kernel)

private def tr521 : List (ℕ × ℕ × ℕ) := [(6,39773920844054387691092743302977,5510510280705),
   (6,42485004326084669068339105250587,3320076960000),
   (6,43774954564098665709298503141245,5514771759105),
   (6,45493215933662676637050187568463,4419555098880),
   (6,37258405603578840952882759746061,2220548686080),
   (6,36936555794937659738861537083249,3320043536385),
   (6,38595386267180010532489998380729,3320043536640),
   (6,42947996724665296254914635505393,5514788471040),
   (6,40853409299569998574767672402969,5514788471040),
   (6,39932370576661396175059104838083,5510510215680),
   (6,44252790947416471151333474580065,5514788340225),
   (6,48560838717998029529848163353593,5514788405760),
   (6,42279512541460307463891023316201,5510510150145),
   (6,177651223553215121424924129,4410931478530),
   (5,193999989303558621991548453,17230331905)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link521 : Link pp521 img536 img521 :=
  link_of_trace tr521 (by decide +kernel)

private def tr536 : List (ℕ × ℕ × ℕ) := [(6,47835363429135794421477153188001,5506215248640),
   (6,50539029612793380970467038607095,5506215248640),
   (6,55067417676585767718806989583681,5514788470785),
   (6,38238871549601497683573311026665,4419571810560),
   (6,41640719443943664394693038585873,4419571810560),
   (6,45478350707984068530255716170765,5514788405760),
   (6,37139570764506624337261885667553,1112480678400),
   (6,41615977265929806340126094405153,5501920412160),
   (6,45235727295703112184867626169245,5514788471040),
   (6,47062929334341965662458906688333,5501920412160),
   (6,51509603495230681161546219145557,5506198667520),
   (6,55943895488441833869556679197057,5514788471040),
   (6,40482030744583887526336953329793,4411015430400),
   (6,44121574290133484888172670498105,4419571810560),
   (6,48526179872522805125116894397215,5514788471040)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link536 : Link pp536 img551 img536 :=
  link_of_trace tr536 (by decide +kernel)

private def tr551 : List (ℕ × ℕ × ℕ) := [(6,38550827622775980141944178495649,5514788405760),
   (6,43227768311893538902275458352217,5510443303425),
   (6,43527365564673251661509640340081,5514788471040),
   (6,45515499421205977513565148687137,3320076894720),
   (6,46072576462210938065624210093425,3320076960000),
   (6,47100059384653899950751241483633,4419555098625),
   (6,50410328673641950423668396146125,5514788471040),
   (6,50598507856629961051650432189793,5514788471040),
   (6,52277167602566931608024148890601,5514788471040),
   (6,51697757470174056387917904097953,5514754981890),
   (6,54866899441277828464014209071169,5514788470785),
   (6,46250828985429808066027523949453,4419555098880),
   (6,50826225468462338893392817443037,5510510280960),
   (6,53450669647708969091355662627777,5514738205185),
   (6,58001318909250901736470631167185,5501886858240)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link551 : Link pp551 img566 img551 :=
  link_of_trace tr551 (by decide +kernel)

private def tr566 : List (ℕ × ℕ × ℕ) := [(6,45508080337900710295175734513517,4419571810560),
   (6,43943309904402427973991803404065,1116742156800),
   (6,42220093025186707922888515925057,3320043536640),
   (6,47033197532134868691274896253937,5506215248640),
   (6,47835391527344125899268536152629,5510460080640),
   (6,47538275708073693836733835394817,5506215378945),
   (6,48281057969485023613721306746391,5514788471040),
   (6,53049587218630016034642329883817,5506215378945),
   (6,57815661895082499106403041171009,5497625444865),
   (6,62576795672855050815496762186761,5514788471040),
   (6,47899785140602415083871510217745,4419538321920),
   (6,44121568283283174998617044046591,3302913999360),
   (6,48850504947422176338273076794345,5506165113600),
   (6,33485157998054917192226879851937,2211925262340),
   (6,35178664505262295485393266824721,3320009982210)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link566 : Link pp566 img581 img566 :=
  link_of_trace tr566 (by decide +kernel)

private def tr581 : List (ℕ × ℕ × ℕ) := [(6,31405417796996722346900129595297,5510510215680),
   (6,36381953972704105204059773093377,5514771759105),
   (6,37585206001168305875769574569929,5510476661760),
   (6,41358466187060038880846357479661,5514771759360),
   (6,32326449294650774884176793712921,4402425495555),
   (6,29345478459747114663125084030689,3320043536640),
   (6,33277188321581421181803830720945,21542077185),
   (6,38214104532002918300559563046129,5514788470785),
   (6,39499087482816127451217212491745,3315798769920),
   (6,36337385335612160280384734770545,2216287077120),
   (6,32970175395059021022916373660887,5514788405760),
   (6,34911279515476925713760968263717,5501920412160),
   (6,39100478270431493242002231023485,4419571745280),
   (6,43955697625700753235378128568857,5514788471040),
   (6,46097328349540745912786876645409,2220548686080)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link581 : Link pp581 img596 img581 :=
  link_of_trace tr581 (by decide +kernel)

private def tr596 : List (ℕ × ℕ × ℕ) := [(6,53985529994646025986464008122501,4419571745280),
   (6,58291065220729147463658450992729,4419571745280),
   (6,52980273097912999131085387614929,2220565201665),
   (6,46448918394568637057726858680293,5514788471040),
   (6,51556678481002954952888195239137,5514738139395),
   (6,56644631451386960346622938339001,5514788470785),
   (6,59880568557421533978932405881985,4419571810560),
   (6,31553948718154005485328615613441,5514788405760),
   (6,36619616283939855285749556720637,5514788471040),
   (6,37882334438520698947719961786289,5514738205185),
   (6,42930645021777433229187619239425,5510510215680),
   (6,31979802282916841083013763970849,5506198667265),
   (6,30320968920452175180133422084481,3320009982465),
   (6,31375696601267692367448694339577,5501903700480),
   (6,31662909542365810504290424599537,3307208705025)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link596 : Link pp596 img611 img596 :=
  link_of_trace tr596 (by decide +kernel)

private def tr611 : List (ℕ × ℕ × ℕ) := [(6,45666508952024566767155427957609,5501903700480),
   (6,50940153523388911773455766284989,5506215379200),
   (6,52886212086196314575513609066409,5501920215810),
   (6,57476454376684229764790268218017,5510459819010),
   (6,62727806705352602528824149956761,5510510215680),
   (6,66345087523054752341602884399297,5514788470785),
   (6,70167854061845946277555852819809,5514771759360),
   (6,51029314957209959474992346574529,4419571810560),
   (6,56250943171676087581406954012475,5510510280960),
   (6,49172368167490133295741245076765,5501903700480),
   (6,53866619059296317455125784577423,5501903700480),
   (6,59065987058307533592083155932233,5514771759360),
   (6,60833785155084717503426744045393,5514788471040),
   (6,65981152333826391378371990018529,5510510215680),
   (6,56897148476711033938803735935121,5506215379200)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link611 : Link pp611 img626 img611 :=
  link_of_trace tr611 (by decide +kernel)

private def tr626 : List (ℕ × ℕ × ℕ) := [(6,92651378139239748852045040606929,5510510280705),
   (6,65404335441801677258241398296737,5514738205185),
   (6,70192669663248107687932192905873,5514738205185),
   (6,75627247166715535103082679781377,5514771759105),
   (6,54025095397705137344311292348225,5514788405760),
   (6,45807646394622520708328493173673,4419555098880),
   (6,50261752294786924540681243607937,5501920412160),
   (6,40333467475144643506285654069853,3320043536640),
   (6,45703671851268572558533655814289,5514788470785),
   (6,47832924383664949777155462816033,3302913999360),
   (6,47090150764194984136302020286977,4419521478915),
   (6,44537528716914318572059447550997,4419571679490),
   (6,47231278422101215093884543325681,4419571679490),
   (6,42688032584397564636882205426801,1108185711360),
   (6,40942542134715199351250302028785,3315748634880)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link626 : Link pp626 img641 img626 :=
  link_of_trace tr626 (by decide +kernel)

private def tr641 : List (ℕ × ℕ × ℕ) := [(6,49410082406095251329767926675521,3320043536385),
   (6,54460880609325614581453281315303,5514788471040),
   (6,59496842015273268447216107013857,5514788471040),
   (6,61636011677928115748018438035285,5514788471040),
   (6,61955390253396371095705813281007,4419571810560),
   (6,67516224314546203600090898391545,5501920412160),
   (6,71901007366973572882420151380325,5514788470785),
   (6,77449475788737395255299686036689,5514738205185),
   (6,82995457166512076747551080210145,5514788405760),
   (6,67592928428683299532681743461569,3320076959745),
   (6,72019817876392484433405189314169,5514788405250),
   (6,77528672065756029603866397138529,5514788405760),
   (6,83032574476071742665084551065535,5514788471040),
   (6,81705513048787796449543611248289,5514788471040),
   (6,87179693668441294163404998868593,5514788405760)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link641 : Link pp641 img656 img641 :=
  link_of_trace tr641 (by decide +kernel)

private def tr656 : List (ℕ × ℕ × ℕ) := [(6,54787651954813471015904390433237,5501920346880),
   (6,60544086511306588422426266456985,5514788471040),
   (6,53034764182545751400934334021665,5514771759360),
   (6,58085520224327251101488353923651,5506165113600),
   (6,62413378010655064972134328843001,5514771759105),
   (6,45755675032659638217573838111245,4419571745280),
   (6,50227098814002818596055196914713,5510510280960),
   (6,42836595589479617954159903659897,4402425561600),
   (6,48526189714114375426534983100449,5514788471040),
   (6,54208356170082052042937184576673,5514788340225),
   (6,59880619068000396231090771352893,5514754981890),
   (6,65533020759645807426825917581601,5514788470785),
   (6,64696175654313060822591665878865,5514788470785),
   (6,70326337153275478314104218994561,5514771759360),
   (6,58439634006050862777230759836541,4419571810560)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link656 : Link pp656 img671 img656 :=
  link_of_trace tr656 (by decide +kernel)

private def tr671 : List (ℕ × ℕ × ℕ) := [(6,55282878745536346464001506693761,8674083585),
   (6,55040239891077863837534241709409,2220565397760),
   (6,53926079348506918386169331073201,5510460080130),
   (6,57748860772203174934503896663921,5514771628800),
   (6,63639001948168104262653710193977,5514771759360),
   (6,62096487102449243556404820988065,4419521544705),
   (6,63938564227043385988064545628161,5514738205185),
   (6,69791557332077463462637404969873,5514754982400),
   (6,75637132496660539658250350257473,5514738205185),
   (6,73089383752090693328040643286017,5510460080130),
   (6,78910152769277989592161537251201,5497625379585),
   (6,56476220982360300428180125925697,5497625444865),
   (6,61700350039459283498153358934433,5514788340225),
   (6,44923731384616769898461639489025,5510510280705),
   (6,49023781371178917523358551915065,5501903700480)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link671 : Link pp671 img686 img671 :=
  link_of_trace tr671 (by decide +kernel)

private def tr686 : List (ℕ × ℕ × ℕ) := [(6,57971709350658025761815881086285,5514788471040),
   (6,59449796818154757784847117473945,2203402371840),
   (6,58560929349110557007624473433425,2220498354945),
   (6,56946671745054134128526325212421,5514754982400),
   (6,63022448136817460505014656332785,5514788405760),
   (6,54906534433292678251567275859585,5514754981890),
   (6,59422553627639291897035194918041,5510510150145),
   (6,53926109382799254870213536270049,5501920215810),
   (6,56778325613465894999492652189673,5514788471040),
   (6,58432199338936202283079756438245,4419555098880),
   (6,55203670521017665003765636033987,5506198667520),
   (6,61165589362982220522531269665505,5501920412160),
   (6,65914316813243729431290003611073,5514771628800),
   (6,57615163446475603512284672192213,3320043536640),
   (6,55141759238540842359772951107169,1108185646080)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link686 : Link pp686 img701 img686 :=
  link_of_trace tr686 (by decide +kernel)

private def tr701 : List (ℕ × ℕ × ℕ) := [(6,69439997670996952789176086193761,5514771628800),
   (6,63433473980848168508705120477329,2220548424705),
   (6,64265390711288377185027506858793,5514788405760),
   (6,70465000094883392620282128924345,5514788471040),
   (6,56362366993363380628610791789449,4411015365120),
   (6,62549614912189428621779274061905,5514788471040),
   (6,67493947854104654390138370284645,5510510280960),
   (6,63136417134664178090033713276729,5506215379200),
   (6,68707154177845780037404233850497,5514788340225),
   (6,70435319568100221679372291301713,5506215378945),
   (6,67325562876211119100182816647425,3320026759170),
   (6,73460815065461075788026840640729,5514788340225),
   (6,78962211457614051388394194626185,5510510280960),
   (6,54817429951309663858776917429953,5510510215680),
   (6,51866168317290624260800930669065,4406720398080)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link701 : Link pp701 img716 img701 :=
  link_of_trace tr701 (by decide +kernel)

private def tr716 : List (ℕ × ℕ × ℕ) := [(7,16439191190096033745323812777427224169,1693269415362561),
   (7,16041984006033685655575993340515337449,851043541910016),
   (7,11250124364653114236081491049730824451,1127008092685056),
   (7,12058827875966511119299711459085533441,1132518485000961),
   (7,13370538198227493596292322630879688865,1694364648734976),
   (7,15027529019583020711543072342025718931,1692169937223936),
   (7,16682573955225971078989178711043232433,1694364648734976),
   (7,14222075529230933009262163796792468321,851022084047361),
   (7,15585056425620071300948123176132691441,1694351763963906),
   (7,14315531881299847270816771066079496145,1413989150163456),
   (7,13680775704744815085056404230955617985,1692169937093121),
   (7,45904213726906408367579256873225,567356673949697),
   (6,52155834773302216479602461930201,5514771759360),
   (6,56986300607387677740087432738097,5514788471040),
   (6,63223039077993077517538801505377,5497625444865)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link716 : Link pp716 img731 img716 :=
  link_of_trace tr716 (by decide +kernel)

private def tr731 : List (ℕ × ℕ × ℕ) := [(7,16356108943880541259387749618048854943,569568565330176),
   (7,18074765760199806594398762827811932929,1694356008600321),
   (7,16361314313405101602316315979774445253,1413980610560001),
   (7,16675440486685080865235293973707507993,288089310429696),
   (7,18022832066072641439293663294391594241,1691061852374016),
   (7,17933264598647921491555746458840088705,1692165608898816),
   (7,19632447192025963219914037504796541681,1694364648734976),
   (7,21330329755256859515291810610893051745,1694364615246336),
   (7,13317965056091251970643289309930871297,1408491675910656),
   (7,12267171751062035817036051932567067761,1132518501908481),
   (7,13604190598704376305343601661586990241,1694360370544641),
   (7,14350587238484858351634972372690553793,1132518501908736),
   (7,16034195917322199677561700175708442689,1694364648604161),
   (7,14580349174705253690176522177405542633,1692165658968576),
   (7,15795341477385412565692262132775931405,1413989183652096)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link731 : Link pp731 img746 img731 :=
  link_of_trace tr731 (by decide +kernel)

private def tr746 : List (ℕ × ℕ × ℕ) := [(7,16940246990157078211101756084455760993,1694356075643136),
   (7,18529084396807252096491548731553108657,1694364648669696),
   (7,18439521846483957245160469672191347457,1688858534347521),
   (7,20195822958630816999195353854793503661,1694364648734721),
   (7,17991699634512164089014410605928671105,1694364648734976),
   (7,19479296970194795407459498404413203369,1694364632023296),
   (7,18225352837152157612350508913169552049,1694364648669696),
   (7,19973216434726930244383551041282265217,1694364648734976),
   (7,13922222049452452734664754190765802413,1132509945528576),
   (7,13785923217056140822586327450505201353,1129224295547136),
   (7,14983402674178746071310544347420973209,1132518501843456),
   (7,16713737332904156154624024876593465633,1694364648604161),
   (7,17353039448113935970476290731363556849,1694356075643136),
   (7,14697176720586548316175018034546896297,1132518501843456),
   (7,15586360932198463378665257490891167465,1410699205149696)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link746 : Link pp746 img761 img746 :=
  link_of_trace tr746 (by decide +kernel)

private def tr761 : List (ℕ × ℕ × ℕ) := [(7,16472943496536280007695469005805734657,1694347485708546),
   (7,16289914051820742232768284652286005801,568473348669441),
   (7,18081263301465657565313160226221081457,1694364648734976),
   (7,17913815156865395574257501137155676415,1132505650626816),
   (7,18536884884795241059144802565511474817,1691070425661696),
   (7,18471979975754664322152697613105520761,1692169937093121),
   (7,16739050319841627516970884617463945129,1129224295481346),
   (7,12225632465050894857176171191002746777,1409599726945281),
   (7,14003342536985803583148352707167015113,1691061835858176),
   (7,12899328100008885432762458145177224221,1413976298750976),
   (7,12289881005916408041583755238522508505,1132505566872321),
   (7,14057863288092973174270489978648942113,1692169937158146),
   (7,15823897862226279953905952382597752921,1692169937223936),
   (7,14523225142144360328673731242191252913,288093555131136),
   (7,15752502946042245980210639212915217793,1692152774001156)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link761 : Link pp761 img776 img761 :=
  link_of_trace tr761 (by decide +kernel)

private def tr776 : List (ℕ × ℕ × ℕ) := [(8,5464698698621371369941491558632179364029737,434321399541399808),
   (8,5444618695139236740349670341395194740756161,362264909326712833),
   (8,4410161007138106904131246213179329773588593,289081428300398593),
   (8,4890981825772480018165707863283231423221441,506095323924529408),
   (8,20328232530032454603805709300652073657,433757354371121920),
   (7,21190148163567326576774882054382053213,1694364648734976),
   (7,23020434460112376610026047286480763533,1693269432009216),
   (7,14377845029201096343269129522195486657,1408491675910656),
   (7,16202290863290214518511520031360970167,1694364648734976),
   (7,14884097446597346532798783774158776769,1132501355659776),
   (7,15771984658562906628444556094923365057,569568565329921),
   (7,15168377870922549631575459778959527185,1410699255415296),
   (7,16527466030249961822609712363444920369,1413989183651841),
   (7,17249192530525423688833890954355963371,1694364648734976),
   (7,16328855193812340798924700761093605121,1693260875694336)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link776 : Link pp776 img791 img776 :=
  link_of_trace tr776 (by decide +kernel)

private def tr791 : List (ℕ × ℕ × ℕ) := [(9,1521070766070513589916487267628615167552344318319,147646576449500349696),
   (9,1099899077534587805179528783920826052231715648337,147791258994132123906),
   (9,1183883802371763977620172074738187972167340423649,111258901016972886786),
   (9,910966584369668427106694572452426121733835345441,110898609748365869316),
   (9,1021756950065874798706006571697529085708478987745,74365410696317174016),
   (9,1087410659373452442173756107116522138431707698261,55918669916880896256),
   (9,1215461891517980271565312201541125994083578046841,148008272898312765696),
   (9,1275139016932228133399148078081565989855715162977,74365409592493867776),
   (9,1350202899577988888464287558309939128803522800709,129705083257420251651),
   (9,1158327401204451509522329096349455622221516261089,74005128223735808001),
   (9,1264746670605026669728654363730233244835358459041,55918665523079152896),
   (9,1308902538104519046216457527119808713633959271141,129705360338679234816),
   (9,1399353760369899920552271151647587443128490279169,129704518117050613761),
   (9,1526200788342550202835455657291098896492802619925,148080050112590578176),
   (9,5776057204551073743573325857820104617906247,129560682200649826560)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link791 : Link pp791 img806 img791 :=
  link_of_trace tr791 (by decide +kernel)

private def tr806 : List (ℕ × ℕ × ℕ) := [(9,1877258864047072151120097660732683009728318827153,148007431771883963136),
   (9,1070461745422937122454085381063813852839700354661,147936215308552962816),
   (9,1201590627407143230225488824486213037381973721585,148080049000227537666),
   (9,1225631012441028042708513282907563081072755626185,129705363628640764416),
   (9,1251901144642205999865773098685431437397045044845,148008269586893177856),
   (9,1382716919378382461335600393839418372417091034861,147864159900703654146),
   (9,1008911652264980538287544785122132292567674677457,147934247187067765506),
   (9,1107927383576844688917678502283549785423136188229,148008268487415038721),
   (9,1195123284714550286779648254910199818634492410953,129705362520556110336),
   (9,1191777858511982097194915973112163327901836790769,92811033259576198656),
   (9,1109220552871501933376350695178067349364403888513,55917262550604185856),
   (9,1227816412480902879465937604859479234737565098609,148078925307934146561),
   (9,1342710119544190034769724828835590579659819215945,148008271781654954496),
   (9,1472500825296268209992158320071773339604757019457,148080050112590578176),
   (9,1391592858930608164206638015127744389915928185537,19024051480132125696)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link806 : Link pp806 img821 img806 :=
  link_of_trace tr806 (by decide +kernel)

private def tr821 : List (ℕ × ℕ × ℕ) := [(9,2048842176432518312272263929184304736056262297073,148080050108279029761),
   (9,2124307650459797270648482269802684062805814701057,147936217494724935936),
   (9,2085237059799119145364700562882301399597219872401,147936211997200221186),
   (9,2220065987292791982329246226235775478827317493249,147934810136970789636),
   (9,2251956566924932450245306586475276218804421821849,148080045714577686531),
   (9,2361140746425135744980282551289462782059760355977,148080049017323651841),
   (9,1996389960087651025301640707761739185869811903501,148080046818350662656),
   (9,2130417950004619436614656469131315723519899496817,148079769737125429761),
   (9,2264356384070385225817186238977004488927156668201,148080046818367570176),
   (9,1485079147935351826893942008537106578910986135497,129561811390518329856),
   (9,1607375199717195648761248851288184306809613611817,74365128117617623296),
   (9,1461171320913811396324736645919510838036319721625,148080050112590643456),
   (9,1509341380737929576752032076072011645774251454411,148079769737092071936),
   (9,1641496100912631810564468830877613229553081400417,148079205696217022976),
   (9,1745641084779735851389225303703440191707926516611,148080047917879132416)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link821 : Link pp821 img836 img821 :=
  link_of_trace tr821 (by decide +kernel)

private def tr836 : List (ℕ × ℕ × ℕ) := [(9,1464919225272619255403663149123108820888460745217,129703957357547291136),
   (9,1603139771280900518071851167977104670363696259553,148079488266427105536),
   (9,1723429192068961188828490893075054428920509392193,148079200198725992706),
   (9,1751261047129950609341160644820993222687943052753,148079202376290927876),
   (9,1888678714419762585920247479932534264109216327139,148080045718855877376),
   (9,2025828820575227878539925367411187585932922224105,148080050108312453376),
   (9,2148929456576517718646976671893425630467433196005,148080049004522504961),
   (9,2150892327091994994051637336057959871868955807601,148080050112590512641),
   (9,2154280081187787610815885170277253061162263925641,111258899921823269376),
   (9,2271225709641082729423776331782297499987672847857,148080050112590643456),
   (9,2378535533892147643705545349603243633267833063733,147936214209074889216),
   (9,2514570060205855057816106162539865394759145378697,147935937119259722241),
   (9,2494142807296512696112923152696221879108436248865,148079769737125560576),
   (9,2119490345977381034429084856635658698559277261033,148008271781654954496),
   (9,2255034349987688647399861821364373342546649446041,148080050112590643456)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link836 : Link pp836 img851 img836 :=
  link_of_trace tr836 (by decide +kernel)

private def tr851 : List (ℕ × ℕ × ℕ) := [(10,1072602898716917411786413764320290102811749019401,37871455510261305311233),
   (9,1177773467263670685602538799799934106600172963889,92812153670498255616),
   (9,1244363922205144689732306683816673047261382729513,129705083257420448256),
   (9,1338607001907788024280469918191968176165582301009,74365133593600393986),
   (9,1478566148190943433742736635159806530028812126977,148078643828662404096),
   (9,1565538876838371613983036525222073640246992196129,148079488266443686401),
   (9,1668033265107587657158508668870551099171102021985,148079206791483752961),
   (9,1643145474215094115082947606321757361219582581897,147864158814043504641),
   (9,1461171925595089982889211488041901543471582567169,148078924199849362176),
   (9,1562328594462712754332598219259484475980958166329,148080046818350858241),
   (9,1570357307822585096687552179073180277940182875505,148080049004522700801),
   (9,1620221256859322951292268227270811501078206776657,129705358131082887681),
   (9,1204266931209251399398189083169386638559758543825,129489754900236730371),
   (9,1342888596457580247181238669694017724384023964625,148008270695027966721),
   (9,1469200498761963207760323755736489046032868212441,148078925316507238401)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link851 : Link pp851 img866 img851 :=
  link_of_trace tr851 (by decide +kernel)

private def tr866 : List (ℕ × ℕ × ℕ) := [(10,390613847422392145255199504028166345089282829864693209,37945458376763718566400),
   (10,428145246934847821008440859439635363136590856521546881,42649378395939364078080),
   (10,465536332120210196141801143879659546676622023612199641,42630860155026891932160),
   (10,463291596734105975328505750710740166821557042889910193,42649378110074980926210),
   (10,500577445238860518982014294302184934874201024878637185,42649377832998034014720),
   (10,533958245219337488182916973174340697315088943172321601,42649378395939397566720),
   (10,557014976581209145045300650037212946300471252905390497,42612557245765759729920),
   (10,594195706241725805072712662638830342060245196564892281,42649378115559604093440),
   (10,631364273431187621902040203525471571614575365300974905,42594109379073498546180),
   (10,435651718444716260314546803841608745263199981622559505,42648944926678631842560),
   (10,472727051304506882115954646203757430354408895632669153,42649377271143297450240),
   (10,436914556481102896344083745665360324773155171574512613,42649378111174475777025),
   (10,366200893832826757220313966703896528156649950598686161,42630788097437149036800),
   (10,403159477028525503364440833108708161451551581337320721,42649376987460757946880),
   (10,384884771798067238609152327379248931002398787423729929,23778069855565659505665)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link866 : Link pp866 img881 img866 :=
  link_of_trace tr866 (by decide +kernel)

private def tr881 : List (ℕ × ℕ × ℕ) := [(11,155090468898872821988268794183969901589257988804400852017851,12131870753389858516960000),
   (11,110102554284291358324181851783644930525626761346894316998837,12131796822578759591068675),
   (11,380512165404971723631777460335412698848298721784146519,8500278694910080799932928),
   (10,392110530804485896997105529780230982600284694868428545,23741394510512188948740),
   (10,378617818433883426440615510948545198283858724786570673,37945458657126248612610),
   (10,350767435026013555028441486983362480885316889967094977,37945242481049995511040),
   (10,359045334449649395972188138298480497795794936764073169,42648946332949691957760),
   (10,312323960725716483460931419622725308691188682299049537,42630643415996356953090),
   (10,292681388353900525209286909939767637554879149911603845,28463472482621711188995),
   (10,307413404605894630634252580720269272070764807097447105,23778431545387388240385),
   (10,339402763683591558970100906277012704453949378542206225,28500510083775329271810),
   (10,374058026810264188517347353733981008948927867156455873,42631002584646479250435),
   (10,402843907300459765613014432658640246815659100018590113,42649306618712268406785),
   (10,437054740036130728271021923107753076642258828154133203,42649378395935119376640),
   (10,445239078555829200899684633614708486273024384462771729,42612556686105717572610)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link881 : Link pp881 img896 img881 :=
  link_of_trace tr881 (by decide +kernel)

private def tr896 : List (ℕ × ℕ × ℕ) := [(11,97346007034112929151665940006296273830599485677321427650689,9704574523628895674237440),
   (11,104058354503370442276830285139876776187745881156081535973457,4882982934297298591547905),
   (11,107068204063796939168625826743185900068736708723342647255457,9718796747978057151742720),
   (11,115919930671478825153487255240271021829492016062286988079665,9718796604704012634227200),
   (11,125274306790253004885523794066652518923921795090153327067969,12127203654803426635874305),
   (11,124961687334061029473967954806138816235695746764331729325121,8505167081244085077541120),
   (11,134175080527600887948787958189518702345217665773767578912001,12131907574542231144628480),
   (11,133255590428867479841880584307629429423992518575723454425597,12131907573980372113096960),
   (11,142640553975987197756185773268302989560803671109838911595905,9714092684968506609959680),
   (11,152810182459192046927241763243600044708584804029358935408493,12131889056303509072380160),
   (11,162952250576081184306518031627994058704702268404692832000327,12131852234871869047701760),
   (11,157327947464690629739861002472219861318355311771382238710721,12131870753392057490014720),
   (11,157567020896349944982726813341469579141263908176624433256321,12122462770363309878346240),
   (11,167650839041370746621731713598570875840861505408423067676513,12108277440063051028168960),
   (11,148960480702245051037503432765818545004811436073482254059793,12127074671430839971283200)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link896 : Link pp896 img911 img896 :=
  link_of_trace tr896 (by decide +kernel)

private def tr911 : List (ℕ × ℕ × ℕ) := [(12,42640575914330761615084134362803860588773609770901594743775715521,3407980941700852552101593601),
   (12,45052600382673458344873679377753438684787635271295123829107747793,3416462311689599191181557761),
   (12,31861256438167898384880895831692246088080103047000711615922599457,3416448126287800959731236866),
   (12,34601884721148677449130797759202636603623847499446504157677379849,3415253404316724233391898626),
   (12,37067735640314978901115138797532288020682080261496279698619791841,3408009275685826579958858241),
   (12,36908651394473857123516802120533740184745465346251112602862382149,3412835552821613470175789571),
   (12,39636433469249382168651655355550151052683409140133055192858118193,3416466978788188904434499586),
   (12,39097316145759894065539730372208294757617661805221550235492573869,3416467015465505373529702656),
   (12,40784609386110339791455868687814851306196685577831614544947209753,3416452866740745434732626176),
   (12,36012008053445010813314625831475183475033919013708817397170077465,3416467015537561855187943936),
   (12,147734470472901328475357695681718943828580614396985675638357,3104549894959991341300580608),
   (11,101882214880808097757887971701606500024403229569342493720741,12108314260931753967420160),
   (11,108760042872095301410723710040983270154705107426982096038685,10913573843955366013960705),
   (11,119055387189254157903198808600747631867097667843191029920329,12131907430709613278855680),
   (11,103463762275034769161684210135202369778017614871355373940833,12112981359522558158897920)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link911 : Link pp911 img926 img911 :=
  link_of_trace tr911 (by decide +kernel)

private def tr926 : List (ℕ × ℕ × ℕ) := [(12,29194542569801218623895920633960161895588657495715007195003509249,3405586720054797641758081536),
   (12,31634683841108600123620650600832381280436840018770157559826635201,3416462311617823063480206081),
   (12,34425142399718970028521129268126937950306165800057710610242360993,3416467015609057594489111041),
   (12,25068729836979637656700811300574887417396375800524733620235295869,3104550042533943931010351106),
   (12,26688528412195261233922010910016137658080092736903163906815194513,2797506422324923810751774976),
   (12,28459379531352130678641258520031305906108743248152004894264682753,2798710644152739855190852611),
   (12,27623761698201533106677277540644496391014369087992992612042962753,2481957967871507834983416066),
   (12,26032895520071035950300149245441934083162730984422438393355724097,3108186154045284717554566146),
   (12,28462580951300336511149635629743818302124013296160579419961055025,3416467015609333584809426946),
   (12,31222502117939261053224221609080502715847413465705502364131422727,3416462311689598095948185856),
   (12,33746208841667530474030181143856980898001423458277332314998735345,3416467015392041512709980161),
   (12,36502894992897957202798842282121635439460879964433512362781471209,3412811775041400083914753026),
   (12,36233729091347485908927581497330109861047893171464546058527607609,3414053904711558449288249856),
   (12,38581468810641294716821755813235390818982560823566218987648087621,3412844905320293704843396611),
   (12,41329343348630801404941006482271551569408154986537258871507146625,3416466997233801593580749316)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link926 : Link pp926 img941 img926 :=
  link_of_trace tr926 (by decide +kernel)

private def tr941 : List (ℕ × ℕ × ℕ) := [(12,23614439603194916641878418240158044758126998437604406388362339265,3108181486803428626300862976),
   (12,26449089126597561402761773670828858490015824844996736490982896565,3416467015393443390068687616),
   (12,26032896770579364850325968285274086813945894707361300729099998705,1869018409721923076282712576),
   (12,27204347255015162386755879883463782653671795372978932576273326273,3414053904783335659187471106),
   (12,29278908052375921142535446209885618017339749251788390691412140889,3414053868033962712779325696),
   (12,26899843339602214891333322846569837925185525453158533736197017953,2178536439432170669258966016),
   (12,29611554066103975236827534191941556748811993505262331859489278529,2489225597582308786822972161),
   (12,24499861613510393177791023402071206475901428807650775287433812481,3108176764652555601683939841),
   (12,27074184366179144216339376616031176388911666245790806883758793833,3409218164756068249823805696),
   (12,29882318204236166902406329505942072007972898134968828389941861921,3416467015609057611652137216),
   (12,26148596125876239905849414375487653888852386461681451433638253665,3412844886874111468808372226),
   (12,28419182259049452975497087354548169974696535922148218633443363873,2489225652777860679522583041),
   (12,31219280885838111496962043881714187724554280470016294493935658017,3416462311399679978104816641),
   (12,31907861990671801475540890596779866352521077051012121346565228977,3416462219600276589492830466),
   (12,26399270154660458250171053833951543521849177157737632090380587169,1870255614832264566607643136)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link941 : Link pp941 img956 img941 :=
  link_of_trace tr941 (by decide +kernel)

private def tr956 : List (ℕ × ℕ × ℕ) := [(12,35131410182794448283426622596109163592979908053807382174745533249,3416467015609336891850228481),
   (12,36445880914713048593238343767411853656074007766167824036410990881,3108186227687868751597798146),
   (12,39342391128590464831562647516273893826695381587386303332722440609,3416457589394891349675868416),
   (12,42237290266625751890589419323942932242316968161019109176760361945,3406800349937144748805652736),
   (12,32087856338276044512255057939451349759430061374384824218623962533,2173700754312512822619472896),
   (12,29976333339220760300504167163466636859359476221094409129529992193,3411602996795458746937967616),
   (12,32629395390956329663924937413552014324458468747451477852106817025,3414053904639499768606884096),
   (12,35505018487507963831979050204351917702620211408211520841299819305,3416467015392885924805345536),
   (12,33109868542019242366047792206740228703618788130396307234723487361,2797506348393557449997550081),
   (12,33100221347755279117813110201640860951834188267851904338595434609,3108157819845550788464476161),
   (12,35962972913111341311210310973035255525661669984552916581127318025,3412844978674080010608116736),
   (12,25912376429529246850476162583934344517593557751288638706305749633,3103364599418412528461742336),
   (12,28443298228052281706269914011823539149002882289793486961849429573,3415262812012368125032137216),
   (12,25888267120826119526852644646209343936638905117326508400142736385,3415253404171771208865808896),
   (12,24460497448808023752053125859286596092347235669669137472703718937,3098519580461856637075850241)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link956 : Link pp956 img971 img956 :=
  link_of_trace tr956 (by decide +kernel)

private def tr971 : List (ℕ × ℕ × ℕ) := [(12,26346251270801493285274262775200823940788573959682953692735379101,3416462311689599191148004096),
   (12,29299008533664822655450275413702147191183244440282526680533474921,3416462311545766577593909761),
   (12,32250958833401784476776409728898758403969874832677856213379342721,3415234514707246031392931841),
   (12,34720024397936522664543238296231634595870237719527671877679217421,3416467015609337987117154816),
   (12,31576849273960509389468812007288984475370294487542054309698234637,2798710625778056661236449281),
   (12,31274746913878316525947484387568540291513967589019866955306534309,3100946839870193622115877376),
   (12,31817891482419078459611856193873436352339037947346674207816980161,3415262793781516453625987841),
   (12,31586484229718216772465583678166746369300403169175141472616613657,3406795645658243882503439361),
   (12,30709104722325248764245712541034684178356561718209581494340716289,3108190931535827026181423616),
   (12,32660737854924514414587303628566804057247231672454281560584389633,3105782432468182216212481026),
   (12,35004459462837339650916818192905212230795365492775735876657636913,2179740550866071511493510401),
   (12,37915390796750262638379669424387000896151464607125079896302581401,3416466886482689122619425536),
   (12,37679985471636734368820651632138946498528947993760554335017924525,3416452867028971404247892226),
   (12,39266041753153125446342717247487968136831398250246449551758362129,3416467015321387995003945216),
   (12,41016006239275860123548447305218838227163583471227805043214554385,3416462311689593697901740801)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link971 : Link pp971 img986 img971 :=
  link_of_trace tr971 (by decide +kernel)

private def tr986 : List (ℕ × ℕ × ℕ) := [(13,10144024824691352539547749891260713988938921822835605290415663407715425,875229680867911151244689015553),
   (13,8381727791769942459757338082272987374616391677706761035889082410231645,875227263034502775856769008128),
   (13,7337449805169314672654943722027416269554347087879980163037289878158345,953227175823806362858083844098),
   (13,8127084152111371374337075749642487893280509380549182268561926962572361,954150776279261258504831370243),
   (13,8915663382750520734139369313012464544155989473963242527474734445389697,954154417186421381523510198273),
   (13,8391410387300247148609199165706559773535485976054391030680674684398553,716776987393972131753238003713),
   (13,8961362433318897544199341800149656469747712981410851859716784064328129,954142327965549946342054625793),
   (13,9748678964181028323322515206346997016684023843010925741413225646544529,954153212872720129786472825088),
   (13,10073881426265858001874419529636118706506547127461857902808276778372369,953528184222899487575378297088),
   (13,6756123847646935660389453644826575714000331426886473015977891707770097,952910441981793813903119221248),
   (13,6430076658390052504536106079820159127416936492516065794155463565400889,872444344113574110247696597248),
   (13,7212758895618283975717343452381244625079795580787214278205712768458097,954148344260521461321958818048),
   (13,5729115268256786092521486565182193685949120353433965614013770291764481,873690718354735594659547119618),
   (13,6440185953836892179377216341958201275594078415848166088484868973689331,953846122231832809243282702848),
   (13,23386260101809768931144222350281357183140486705430536500802261749,636933467397140801368109351425)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link986 : Link pp986 img1001 img986 :=
  link_of_trace tr986 (by decide +kernel)

private def tr1001 : List (ℕ × ℕ × ℕ) := [(14,1927775133342786989158779216390649291773379044375190374333295468563871862089,244421678862872322613248482541826),
   (14,7751750979897247872487295383303440301858608587911063160446600118304641,183495833601200600797017886819072),
   (13,8020715897269731274432097177420990262918598312424443641507272414496441,953841314807485352580500160768),
   (13,7733425340332521431623709632422220103536740905222468528054978590573185,479096117184264727634305351938),
   (13,7289848603539473707240960139262983552512302959320253974220523047254041,478787836377752399154147033858),
   (13,7064479870314372563229019087979048776515522980358535561585451121545829,557397061928794176818078024193),
   (13,7557343439354419901975529973888194685653392383480982395413785582265185,796006377576307509695753682948),
   (13,8354770687796151355800302262319215724394064784695374575791107809240769,954148377280193916216237162498),
   (13,8852688252146255921937044025920418424311025716930909465357856777986433,954154403038201023639154983168),
   (13,9055942729831624213755074630482200911935496507732288021641034236981077,874309707171468348831882739713),
   (13,9730996929844569312760019768726960927509883066978891100365134571532777,954154417186781388014411055873),
   (13,10398258641331173332255416141892027656767149823013584699391952575299017,954151999298465125948098544128),
   (13,11192304663131027169681076392345616846233049826384402507936459137507185,953536641870735090326930784768),
   (13,10084843631425281188684876234923368101904670596901982873812948274670341,954153212983328257350115131648),
   (13,10877636968679154349279358296112320060983629686660659739701088178430145,954154407760422831656420901633)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1001 : Link pp1001 img1016 img1001 :=
  link_of_trace tr1001 (by decide +kernel)

private def tr1016 : List (ℕ × ℕ × ℕ) := [(15,528049983406805290437137768226073269277970340536530591504718764483007327370505637,62572346237983896198899800951948800),
   (15,534650099696307392328108951826046261470440460321389108121786026722701079747005409,57400015189538154457138297347310080),
   (15,523143305165110754469730443031508099246735993217270308115363499968618823672952569,57358975620325711243841504666779650),
   (15,2092092024104524047961016473874884605971623964946589834245452069806488715137,67723919509107234346723064412373250),
   (14,2305108335940835609718828212043565159684139522270766856050831305293994171813,264625167352297108651794610913536),
   (14,2517738148507026992402507679999263604809704750256024666499216344955186612293,264625474400492109352298153510146),
   (14,2730257532714291693304611123070303435630575837916494325764058768910789677633,264625479264584638431688256520961),
   (14,2090711644926653474573307946994826253851528308710774944105091118970681200905,223902821483976076644766412178691),
   (14,2302899684858732059842707768639807328927669040119878441633237336742368145537,264625168566055685854165423161346),
   (14,2514921658681343333336940663638483876738681301250577641531162966597915411265,264545944034930782552776906048001),
   (14,2125220200999472385283572858094035563805974623960433461181483972557946524369,183574135731222370627662872052481),
   (14,2336911372485965582399089795162578303854164645663112191669454120594746678021,264625479264640120526198202892546),
   (14,2548050272408813944068331947394945666802116292550468989076566339960361484065,263991959827554091968021357987331),
   (14,1931419358196943934835289204766115967700671916870592688196845197456958588553,203778254066203309239755541381376),
   (14,2110974689025693471497507602685543244142109511061683495614885679008460338721,264546554547265769623555571450371)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1016 : Link pp1016 img1031 img1016 :=
  link_of_trace tr1016 (by decide +kernel)

private def tr1031 : List (ℕ × ℕ × ℕ) := [(15,687669653717112276158717599721408716190353323818650206272619268122834850856335961,72896012559977442602240193779991555),
   (15,619800762531890224068794118287273756501031665529554905824383850708348483713401857,67784210287511530263327229191194370),
   (15,660023836067549842284604271623214773550284673423025143496182094847424992997833929,72774318733424162703855124492910850),
   (15,651773800609760623150594089165532419251876270878528571933285384211659393964726161,72956383503456948383188229738790915),
   (15,620075805407424896369218941259898245340895266549692605717200443851459975039968613,72936578312465996916979754049012480),
   (15,671140058178539787966913721801227733042798322073667069437507777081693224818737833,72916058536322256118139401741205760),
   (15,666971759736872578986661552745038700424356408234057262343217291709304420178354945,72956780571496733452981260343706880),
   (15,657853095328027196535549461075353759225074916160886137455780238528149308546770865,72895855653462092307755550149771520),
   (15,714504491930848480492907522240367093614016983738361291119173484695364586770301161,72956304889433491370608702775362305),
   (15,615212568026999367910405102332164196292981758520612291526397734593099457156640609,67784765185643343806431962647757570),
   (15,519336606274574046806307375959258335364645504645657039421837185771700326397932321,72875335561836120575679791414445315),
   (15,528368315910845584724521508498972012217210702143113897898432464441166907054518273,72875335253564758942114465760609280),
   (15,570835279642653668510915255013287582295507217419597781793496581986721366756588161,72956781498723929328286228379926530),
   (15,577999837753749991845120813562177562371792156268927623810873982691193125496710897,67784766741526022227980390167150850),
   (15,634130109219535661899718656318765323254948495915619635802479318153012504482308521,72855446205434256047846727423624705)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1031 : Link pp1031 img1046 img1031 :=
  link_of_trace tr1031 (by decide +kernel)

private def tr1046 : List (ℕ × ℕ × ℕ) := [(15,730310366043033100960487025571585952124257369216932109194982692332034481011848017,72956781495130135006163765951857665),
   (15,636214800807989186336839841997101288925089945700020493689417236331466017121533261,57380048762896919085991538199037185),
   (15,665669387337061699975331200324660397412742896604310370382256282387937587204747549,67784767048607457829158327347642370),
   (15,723637978916464887515770032071398360349545335925977724007623403769920825552305089,72956702580074703960409641662480640),
   (15,781591562898140008329545676547070176959745045790885568636912805731486125185593473,72936578009016097673490910538629380),
   (15,789943154793507022606559004412385142650387421010539981297982947188561280650999713,72936578002999858041362618782056450),
   (15,664887918224861683799865274019158326682160234031722528627487246655845932061721089,72956781498752245152494741769749250),
   (15,722422211121814052308476582641365317630823850928881899252947406845194438650929423,72936577387656634017150473091744000),
   (15,763021904836839661532079977030482542476715554066104911197375156685704956798596353,72814883243146511563029411929326080),
   (15,808701271387101779551252215377228119096623831585110440063860321466036776660669441,72834928588446140767613581760267520),
   (15,866105418605793907172558011771668760104126843363537391087693748165028154882431773,72956623353121152408607489580336130),
   (15,791506492438740605092174811881566148178380892231781128178452190207427567797174145,72855448681319093660158093225689600),
   (15,832438813666925540820762955438543600008208688165026666047164463194255202736970469,72936578317292236943391592034730240),
   (15,589333310938192096597193614876850226195082875607973728571892424334452865460632033,67724077348866019646212523780540160),
   (15,630497393583004777712381852056149218078474239640787603575499357839165635594325633,72955830453711359594658658196324610)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1046 : Link pp1046 img1061 img1046 :=
  link_of_trace tr1046 (by decide +kernel)

private def tr1061 : List (ℕ × ℕ × ℕ) := [(16,92954403515531332316129904163685850885511262488713579654842064917496056807358250368841,20011376083211677426702335531236589570),
   (16,98577478095901177082993815766268642941887402870499763912488436330956285635292943376179,19990627415553639466513288801265648640),
   (16,114069549452299350326890162251825059656584956279717881284279496504897476369065389087377,19995820189027561196692240906145759490),
   (16,123877791580831128475333151538162538747732834437173996964379544394521804868312025555441,20011335995618345804478567440252797440),
   (16,115697368248662869980072187238638745449728334077347156814266482416660733944397976327805,14699676760421574727268618198071772160),
   (16,126533859327240968688956243238465106938007777710494549612231198030908439759679561954249,20006203832306532118386393430079374080),
   (16,534013278321722361720863926893213730498707350579719031727750185869419505833498369,18676935588622298405175552545795802114),
   (15,592705617447392583474854356396723814147168383478836898510171587342559254392630921,72956780571510881961013155132015105),
   (15,595238699979619134787542275098158090646019545918749211074236583671028483157682001,62592549419443978268158350046790145),
   (15,642655361421196672082904817687965886597318999311207254172625972981659132877892705,72936578004175616832715074287304705),
   (15,622507731806058179926791763817316559264892292419761217398198033502656961765996533,72956781498747541376026713291686400),
   (15,675134916232242053283692390815586488490263978080413881497228573695977806978382137,72895615813459979090496903639532800),
   (15,728023134535634044956995778052486820017741366144718735806342305061406253715318081,72956623353088095772014232906171395),
   (15,620075852339395679166463201456198330566741085252198303648478472057165756950142161,72956227212299173392125544068482050),
   (15,678391865738957136599676113093965774824137148872113603000395840172256061168056697,72956702576452703775375642151027200)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1061 : Link pp1061 img1076 img1061 :=
  link_of_trace tr1061 (by decide +kernel)

private def tr1076 : List (ℕ × ℕ × ℕ) := [(16,168445555780945188640269466232726593043945709295363284831559112577691739033752763144593,10680859985526633679162950291957088515),
   (16,182856196805586361430638106363620801210804698127919104645595621427043499988795655493697,19980040396366934982284110448698786050),
   (16,164173209975805560411066944578779995668737093683488111250595648329688696102797458056409,18676916097877758117678776012406719490),
   (16,173636163104460354013981717573608816691657703925476049774133686464325253645830350738417,4065853109511132567711501134313357570),
   (16,189321744550420197597403792888173666285124652108607793052334197600765165266095339516989,20011376717964214254851702837175517440),
   (16,178485252154883658788491263893425541156450797466548738201979644481445702164950735440393,17358133068597008168680675607702537475),
   (16,171837673456108587370473049016947427316572509001490366909654432721436189152868586267905,18630165144658944066509109408815449605),
   (16,169743190828993125143700995621787266170054999499489131796689921282010297963206856186521,18687238970687383405639931785537324545),
   (16,172702691889987476418555962606504838296491151782241984040883781432679008976995615012385,18687299979768448629319601604003889410),
   (16,177210258107017073879254248728013599256952549318121101419891824156831663729607147026913,19985293220138466894365525235267666945),
   (16,175260051309109086580738661770270264414940854470559275637190435029240498207062092968077,20011356357253694118846438757336810755),
   (16,158633533127727299818611693450256780046284318747088230615235896176373149197603151575425,14699677393012580284556388201079833345),
   (16,164461508612830941234643961272769356332688962162202771479412757415053203037322341550785,16018541155167145711512768630394716930),
   (16,79469491788309358959980856497491091413351032535268231552366241341470284597048606211841,17321807665730927547087029410568995845),
   (16,92942961505545822730872968618679306189954591721333482516130819625335917663329169193409,13370449319233819899593972472537744900)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1076 : Link pp1076 img1091 img1076 :=
  link_of_trace tr1076 (by decide +kernel)

private def tr1091 : List (ℕ × ℕ × ℕ) := [(17,46009032856152423761665540654184520842647769682409318033606778550653611069343984151708340481,5125555359701102472238133873476724982016),
   (17,50201468513122217209760904790070185655740624825351153679920790646498623710348600237600578625,5461875963633696088793355738362188923136),
   (17,47988365859790017518383647855540580158413603931430025357421459129449109898477208825380499009,3764404981013362911247677782679712235521),
   (17,44770693854167049609651742363641435615601104543137906582707701925337378624183738481837900825,4785236666351358752279050960688440934656),
   (17,45926471188788368130430413065131224531197683574673457634087652042378468844456249001867772921,4783974898204506670091699529510826345216),
   (17,45111862655916459095096267701862624855893126050737652371289812593308660589981400854045172513,4431729520045400888642513033094676677376),
   (17,156265899857220775041181842426787386429465374549514198214650119454867712960658493701057,4774665049011935899520376159983059862021),
   (16,166282818638676171911747715812536866023295794668155696594507858324428485894886035583429,17358133304115100680121884928418775810),
   (16,182157947710474848017897812771727986922313171640185631372230176984351842278398824315765,20011234661558127391473494187529209090),
   (16,137138900488422309041013169944654256500152433665123944966192411329004204829442929090417,16008155851487846193435449519390065155),
   (16,141194983261155786748999328451101801953580057139397270143481891106211030002217446040561,19985395109720674604681534286512390400),
   (16,150528926460357740801540751709261028307290330205207425737239980855373892827079710636133,18687340623508746584750873792156401920),
   (16,158481745880588227710213987928176802392860835899324264161522930182369124296060580430597,17358132749828657052878309778899861760),
   (16,158235141398455968268855430547918785842431483736667638971591852524761867515149292446587,17332192261307320574793363690933715200),
   (16,173973791096908617531503354569966831900466740592911433922309121880872222092662497649729,20000930323806944784813740813279692035)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1091 : Link pp1091 img1106 img1091 :=
  link_of_trace tr1091 (by decide +kernel)

private def tr1106 : List (ℕ × ℕ × ℕ) := [(18,12849474980743370337896656590722668673737806247609699375987951473152230912420383588721833829234689,1486369407615732323945474995398077243850753),
   (18,13225975298366193017657750911118327817301705539120931655959527833514282886714262834519174619102145,876917031976799397950116825710294095758338),
   (18,51831684224563963227612492330469931785089594229732574669914576670285014264332612660852189921,1398920821788696286112179835517953756037121),
   (17,55645175063622839749115413572630421009687250024560228981130041703530504174406000197882906513,5464529246896526800417585953211377123586),
   (17,57288347280017336736694718108452616768865317427835650538402910891339256577269836491069355313,5464529247452664109511552179223973135106),
   (17,46453603950748826644799222806942875991684814192135648768526490294924610382748713353107236865,3759140153703782047083350198747226374146),
   (17,40558344687516414714696679333572869528079891917945311903068844898325107220149303527927470989,5461870831709008088493375506554628014336),
   (17,44803508559549776993359374080202985808460374943276100308829037311439512649246502704002661605,5464518680475096762500687363085307085056),
   (17,45007419487015239899022056616195376459320391360787801117829618601821238702883748095896361517,4445016587107375112289418524188024832001),
   (17,48611031952387757191443380367292955204129146662304928554591444350889923257426141534866407509,5464529247215914102737712070371802350081),
   (17,48089828883481739113695426867196465362353265266443130706230401884855280222760780525149126977,4091447152411104317985172149652628375296),
   (17,51402017763691585000993370861831921454247434283396813801781565892043927811188694313022549065,5464472152549791273879958160924861334016),
   (17,54749990198896582577568535203953378523612060140827752523167862793949795663437024842404887777,5460546775966592071080406456383838617601),
   (17,58957360828768614813978384917782752992965455223154530091153860468747921051576772413487347353,5464529247453287905752631260886469706241),
   (17,45913539782907559596456064428209027267976915338554455441433120522228987736020609328086282945,5453869502567230481518025323075772612866)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1106 : Link pp1106 img1121 img1106 :=
  link_of_trace tr1106 (by decide +kernel)

private def tr1121 : List (ℕ × ℕ × ℕ) := [(20,5810480247520383512054752463689191882485673568874667850299007186356296451339484847517761899071554225425,103120127747724918572820830175583738390590653440),
   (19,6066389715502399992909468319131037817835001182455799600072592015204868628606892499517921449125989352977,402899107717686990703004678576175035654931456),
   (19,5359359237973412855919662590344368381421236727751981133273056066658373215766521338570890702854211006913,402813013625693947967770559638898522638714116),
   (19,5616496011462127641524452800196040709083446201394712946851739328106773859655192215758835591237168562609,402899786942849203417796506583466829471285761),
   (19,5457784397844974464945403498859001260572748475603567020807644124071064310729588598077498368191419932937,402551679415787760165917797213610568547631616),
   (19,17365492934003984117153234366290981116066186180022163019775795493869751071265687946201150083330093,380250236377953838604524343833151390578312192),
   (18,18494764801961616267704345732646840572190612413629128127128227442697136731821822025767748985189345,1486373390026608539719761083062531502899458),
   (18,19281943010862038583462738523210224842851571214542362210840942572159521326438520480079032233522721,1485013589888333558125918621482593896432128),
   (18,14924971798672905353530521856298650162927088378316855104671150981798123956212387057779961891159649,1486370716095217992038609771768967631995393),
   (18,13777193589188442226469888999027677974680232626271267287491070408548610607833385715302647509327405,1399600062385506734763974807149639897252608),
   (18,14528902509920380864675060289165600335959554672219005624355366302174660519591868278609059086888345,876928974178444379972574561932403464732928),
   (18,10888699171123242112071062948049164301878333045029509815512794340641734301633155747611344835477473,1485688848094548946927337138293155660234753),
   (18,11921234151052333805513741795365460334440741475989331627269485549682960310627010438065454783430961,1484670659409608088483876386966243786162688)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1121 : Link pp1121 img1134 img1121 :=
  link_of_trace tr1121 (by decide +kernel)

private def tr1134 : List (ℕ × ℕ × ℕ) := [(20,834057210362664503879830848880486890524369174211053771386158911979940265627402674062146524544222179434457825,108828861949636976153662282619754501406197874690),
   (20,912735155871080451180207622527965752738782302631390404147461411373947866198535986794182371566272710348927681,108628503687995920089913107419936594203116570625),
   (20,985105994469769611133290739859605888784363712828308720620666404276534830375205927149527368846871918977248737,108806909650913311940883594792206541544065729280),
   (20,1063586949616764870478855395124163185401206206005868923623608073535924313505834643735997897179983792188979281,108873723413103848395824529118388038770257690625),
   (20,1113793286958150531470230112048740474093765643301765794973347688935279005695079227136333351642207004141062849,108873548841577638420534718752260711622895731970),
   (20,1083691159454515097881060625569655314588134143772851967336471161943973607615107305150250549054971068956310545,108873463437318506865906116081563681648342599430),
   (20,1154251689029329008677735669461224457867671759826230974702030331049101472050108207172519474758449825797409233,103187034406986108401533066266275325911088170500),
   (20,1232517570444265789914424777992990224706375151822900573246446216012040936763206578072171022488250024875814777,108873462758145267859138428843276496154424442885),
   (20,1253553326883649825273568346424911538003873456773380323774778768287404001674684826505487286274424515726708609,108873724431292553855530689717407250910424531200),
   (20,1331657080525648208514145536699128774956403465567608364119655527465659639887571712892550513334574786388725257,108873723749398652705716509332901027565730464000),
   (20,1409707666068095255576789485412890764247866352145200733432099570566726276721249472486210660976535825553855137,108873637660612923223568038707536064637655188480),
   (20,1478781647023779784609776678322598439649929836552860726678410818490226630529568832940982220021181428479075745,108851510448798204760011129922732242215228211715)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1134 : Link pp1134 img1146 img1134 :=
  link_of_trace tr1134 (by decide +kernel)

private def tr1146 : List (ℕ × ℕ × ℕ) := [(21,249249242631725973139527310666422332744306033914082608498676997087231384715847176454914441895363696858111316103241,29316092895827496552579101257239134831427337781760),
   (21,221898173158018745995142830437491593329658455147417865669527692326860727293440883054064517407291228186453911317673,27883113824477298443416654531838216626512102293505),
   (21,242720414230234408637789892089357677082359886228338695911884288482038703531683021711271032345464950495375387815993,29259002288155796886496683250415527538058454041600),
   (21,244495930448579977608168149974788281820679436406853459081265620539912149862179536654323612683842422103371480338329,27883113476375078051262935321386702684288807337985),
   (21,253645823037043016158598777725158572417473278206724623641036373924365488791225101880859418189166159601125493600961,14729620949616853401688104000796865769686532752640),
   (21,274425800484965675310576755104112759669729523342482856618258071264743251840013444701421483487034635923380370697169,29338906470701098395214849806005705384517376934400),
   (21,295182299011278985209784665932226247407547151410472835811423687712757726414307257448542732060000037509960848140065,29338906471048021710136008516657546313620500447745),
   (21,235749936332934324858228605783827401293742230007778863085331694999341721444813761064894321615022359153845723236397,26404351672733745494266695882333860304341681898240),
   (21,256487566532649921702675609582097799296167769070721409323322759151082366446475119901773589017138058447464574511697,29321801884556615603003919745343617294584441341445),
   (21,254021587449621404616922471083023571542156172837389449339426709316372413166910663890222935705910438369970435162753,29338884256057967307531974912276485721063808107265),
   (21,249601630863841976902025733479125574674177231302747819863697697305494914112858943861892543689292802804338944934913,23498386078593901901277304610583483332791204315395),
   (21,824811398272568150390996301422737732013180895542360537664724740110269729030247182965406402860645035245072369,27837419684691087387321968690753362033591626171907)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1146 : Link pp1146 img1158 img1146 :=
  link_of_trace tr1146 (by decide +kernel)

private def tr1158 : List (ℕ × ℕ × ℕ) := [(21,294083118673956634008033264863078774853480809012972798038465169486227492967171847045985296655254151758990503334625,29338905774493993942889631599316815644656996122625),
   (21,274120365132527175646712231003427057726932070904257817486085225754743057423721975908061292374365541418533665404431,23498542183808977741349595017540628826511435170560),
   (21,268159788677005873069730327482768722542289269051269368974051858555030979481371164447896010368492655521183719265913,29327488663054353288067353506759209973142754951680),
   (21,247953008799906673921825194408053447259542467390254430682458178659359803592660258964902761036276910516732160150689,29327510615341134467393233666500631574002216208130),
   (21,269019462877459271850558888543557884286079180698794712353106920367850424738794200116407486005131956503358816422593,29338906383251193725174440840632537185413616500740),
   (21,271579321434635065198349024835142848329930320869829071678821392599196875727207312107710002375740801514402084070017,23498631213913006196760286620520344143236230808065),
   (21,231715032506421755728907741556380453756191297801017629104556293340236581356349426579422220087651891176274441574369,26387402234571478195928960397538949497458914690565),
   (21,206562091668814274910026820872841188611084549151297607972607298979023907563997965019706704239747518643237569204033,17589848152262453639107312526342355513478479939075),
   (21,227558142452389856996770424220113849512533629779488530609256073908705387686102951310010530170837674390689354649169,29338906471046692482298058542682845756763803026435),
   (21,203105061660015267049828945289880624314496167492365182648107023390666737116258885707150924286731594501551955413457,10265146264276889000960363619489638350181659837440),
   (21,211343680521878907905678843690057356923524197220847985421171249736996474952815801890767661538206464071988833197301,17641228982781439256261542269253476947409202775040),
   (21,232297412421327885316101110903754036725026316448795439020013269440562206237424511010701445392903556921800230467321,29338704893901609069739371434252715478357668724740)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1158 : Link pp1158 img1170 img1158 :=
  link_of_trace tr1158 (by decide +kernel)

private def tr1170 : List (ℕ × ℕ × ℕ) := [(21,222954982021739255034431671953331172400309081631162523371489180020841631337909566655099027079447964191080101208289,29327510875665110307076367938293195197812354122240),
   (21,244387848269165714022347971847853790009710194481699989993006978586783268972527426979677764478768723672171519694329,29276129525542873887375405726876404378217081930240),
   (21,265778412457327731975916580029349614692757291205832205618131931011688420870903944143970524696101414767557892928049,29310383470169166921622943394234040388534021456640),
   (21,246121065886528648449358222708992318005743645727226031556372976744528867442097467362039500977310243084895789540353,29333219606803130984210341249104039416854921413120),
   (21,262946106386912348152944920931879267577567442832914365694596805048133635804990259574353398821042788180375388849633,29338906210039462379894452641661263920359519944960),
   (21,276473748251969035811675554487246148073534603456158538880486347745297922363739209596249528557508657349746315534417,29333219780339142097949304549551656789464833917440),
   (21,294454164732598312241044454867076485485981259295360557595224905124327314689746910146008688077344082215265269749729,29316092025381255558662583737687859141613241633025),
   (21,265764336736954069295179202768066638892089862011676986661209868300054770263765154759234190078648227751908065181329,27883047009699588042088527437927072237906123097090),
   (21,286999939777791922380218413127785484942077625123663654674066409645365229917211311827452019113050521405341404272249,29338906470711711450470304321766904060647106084865),
   (21,264186202325088432150558641103477553211397006604573396553901684219314887694657389865026045499065053303272986949653,29333219781009072987778017840110901698130482561280),
   (21,259423296167211475706914603629593713934446711637828358796863702866161578727025234376031741086637385587308527653873,29333152444248830036782641473379854096805864604680),
   (21,272922771934436987261834905830660746990541936131981874451767937633085735624828020814940982629418055205121681559573,29338660723211316035593847024781384753236133872385)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem link1170 : Link pp1170 img1182 img1170 :=
  link_of_trace tr1170 (by decide +kernel)

private theorem runqsJ0 : Link qsJ0 img116 img86 :=
  append_link link86 link101
private theorem runqsJ1 : Link qsJ1 img146 img116 :=
  append_link link116 link131
private theorem runqsJ2 : Link qsJ2 img176 img146 :=
  append_link link146 link161
private theorem runqsJ3 : Link qsJ3 img206 img176 :=
  append_link link176 link191
private theorem runqsJ4 : Link qsJ4 img236 img206 :=
  append_link link206 link221
private theorem runqsJ5 : Link qsJ5 img266 img236 :=
  append_link link236 link251
private theorem runqsJ6 : Link qsJ6 img296 img266 :=
  append_link link266 link281
private theorem runqsJ7 : Link qsJ7 img326 img296 :=
  append_link link296 link311
private theorem runqsJ8 : Link qsJ8 img356 img326 :=
  append_link link326 link341
private theorem runqsJ9 : Link qsJ9 img386 img356 :=
  append_link link356 link371
private theorem runqsJ10 : Link qsJ10 img416 img386 :=
  append_link link386 link401
private theorem runqsJ11 : Link qsJ11 img446 img416 :=
  append_link link416 link431
private theorem runqsJ12 : Link qsJ12 img476 img446 :=
  append_link link446 link461
private theorem runqsJ13 : Link qsJ13 img506 img476 :=
  append_link link476 link491
private theorem runqsJ14 : Link qsJ14 img536 img506 :=
  append_link link506 link521
private theorem runqsJ15 : Link qsJ15 img566 img536 :=
  append_link link536 link551
private theorem runqsJ16 : Link qsJ16 img596 img566 :=
  append_link link566 link581
private theorem runqsJ17 : Link qsJ17 img626 img596 :=
  append_link link596 link611
private theorem runqsJ18 : Link qsJ18 img656 img626 :=
  append_link link626 link641
private theorem runqsJ19 : Link qsJ19 img686 img656 :=
  append_link link656 link671
private theorem runqsJ20 : Link qsJ20 img716 img686 :=
  append_link link686 link701
private theorem runqsJ21 : Link qsJ21 img746 img716 :=
  append_link link716 link731
private theorem runqsJ22 : Link qsJ22 img776 img746 :=
  append_link link746 link761
private theorem runqsJ23 : Link qsJ23 img806 img776 :=
  append_link link776 link791
private theorem runqsJ24 : Link qsJ24 img836 img806 :=
  append_link link806 link821
private theorem runqsJ25 : Link qsJ25 img866 img836 :=
  append_link link836 link851
private theorem runqsJ26 : Link qsJ26 img896 img866 :=
  append_link link866 link881
private theorem runqsJ27 : Link qsJ27 img926 img896 :=
  append_link link896 link911
private theorem runqsJ28 : Link qsJ28 img956 img926 :=
  append_link link926 link941
private theorem runqsJ29 : Link qsJ29 img986 img956 :=
  append_link link956 link971
private theorem runqsJ30 : Link qsJ30 img1016 img986 :=
  append_link link986 link1001
private theorem runqsJ31 : Link qsJ31 img1046 img1016 :=
  append_link link1016 link1031
private theorem runqsJ32 : Link qsJ32 img1076 img1046 :=
  append_link link1046 link1061
private theorem runqsJ33 : Link qsJ33 img1106 img1076 :=
  append_link link1076 link1091
private theorem runqsJ34 : Link qsJ34 img1134 img1106 :=
  append_link link1106 link1121
private theorem runqsJ35 : Link qsJ35 img1158 img1134 :=
  append_link link1134 link1146
private theorem runqsJ36 : Link qsJ36 img1182 img1158 :=
  append_link link1158 link1170
private theorem runqsJ37 : Link qsJ37 img146 img86 :=
  append_link runqsJ0 runqsJ1
private theorem runqsJ38 : Link qsJ38 img206 img146 :=
  append_link runqsJ2 runqsJ3
private theorem runqsJ39 : Link qsJ39 img266 img206 :=
  append_link runqsJ4 runqsJ5
private theorem runqsJ40 : Link qsJ40 img326 img266 :=
  append_link runqsJ6 runqsJ7
private theorem runqsJ41 : Link qsJ41 img386 img326 :=
  append_link runqsJ8 runqsJ9
private theorem runqsJ42 : Link qsJ42 img446 img386 :=
  append_link runqsJ10 runqsJ11
private theorem runqsJ43 : Link qsJ43 img506 img446 :=
  append_link runqsJ12 runqsJ13
private theorem runqsJ44 : Link qsJ44 img566 img506 :=
  append_link runqsJ14 runqsJ15
private theorem runqsJ45 : Link qsJ45 img626 img566 :=
  append_link runqsJ16 runqsJ17
private theorem runqsJ46 : Link qsJ46 img686 img626 :=
  append_link runqsJ18 runqsJ19
private theorem runqsJ47 : Link qsJ47 img746 img686 :=
  append_link runqsJ20 runqsJ21
private theorem runqsJ48 : Link qsJ48 img806 img746 :=
  append_link runqsJ22 runqsJ23
private theorem runqsJ49 : Link qsJ49 img866 img806 :=
  append_link runqsJ24 runqsJ25
private theorem runqsJ50 : Link qsJ50 img926 img866 :=
  append_link runqsJ26 runqsJ27
private theorem runqsJ51 : Link qsJ51 img986 img926 :=
  append_link runqsJ28 runqsJ29
private theorem runqsJ52 : Link qsJ52 img1046 img986 :=
  append_link runqsJ30 runqsJ31
private theorem runqsJ53 : Link qsJ53 img1106 img1046 :=
  append_link runqsJ32 runqsJ33
private theorem runqsJ54 : Link qsJ54 img1158 img1106 :=
  append_link runqsJ34 runqsJ35
private theorem runqsJ55 : Link qsJ55 img206 img86 :=
  append_link runqsJ37 runqsJ38
private theorem runqsJ56 : Link qsJ56 img326 img206 :=
  append_link runqsJ39 runqsJ40
private theorem runqsJ57 : Link qsJ57 img446 img326 :=
  append_link runqsJ41 runqsJ42
private theorem runqsJ58 : Link qsJ58 img566 img446 :=
  append_link runqsJ43 runqsJ44
private theorem runqsJ59 : Link qsJ59 img686 img566 :=
  append_link runqsJ45 runqsJ46
private theorem runqsJ60 : Link qsJ60 img806 img686 :=
  append_link runqsJ47 runqsJ48
private theorem runqsJ61 : Link qsJ61 img926 img806 :=
  append_link runqsJ49 runqsJ50
private theorem runqsJ62 : Link qsJ62 img1046 img926 :=
  append_link runqsJ51 runqsJ52
private theorem runqsJ63 : Link qsJ63 img1158 img1046 :=
  append_link runqsJ53 runqsJ54
private theorem runqsJ64 : Link qsJ64 img326 img86 :=
  append_link runqsJ55 runqsJ56
private theorem runqsJ65 : Link qsJ65 img566 img326 :=
  append_link runqsJ57 runqsJ58
private theorem runqsJ66 : Link qsJ66 img806 img566 :=
  append_link runqsJ59 runqsJ60
private theorem runqsJ67 : Link qsJ67 img1046 img806 :=
  append_link runqsJ61 runqsJ62
private theorem runqsJ68 : Link qsJ68 img1182 img1046 :=
  append_link runqsJ63 runqsJ36
private theorem runqsJ69 : Link qsJ69 img566 img86 :=
  append_link runqsJ64 runqsJ65
private theorem runqsJ70 : Link qsJ70 img1046 img566 :=
  append_link runqsJ66 runqsJ67
private theorem runqsJ71 : Link qsJ71 img1046 img86 :=
  append_link runqsJ69 runqsJ70
private theorem runqsJ72 : Link qsJ72 img1182 img86 :=
  append_link runqsJ71 runqsJ68

end FoldJ0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a380414_R2_H3_R1_H4_R1.H4 := FoldJ0.runqsJ72
