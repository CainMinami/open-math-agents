import OMAReductions.R_oeis_a321855_R1_H2_R1_H1_R1
import Mathlib

/-! `6 ≤ i ≤ 1000`: the first 1002 primes are pinned by a kernel-checked table (`tabL`, each entry
prime by trial division below `90 ^ 2`, each gap composite). For each `i` a listed partner `j`
has `p_i p_j - 2` certified prime by odd trial division. -/

namespace OMA.P_oeis_a321855_R1_H2_R1_H1_R1_H1

/-- Trial-division primality test below `90 ^ 2`. -/
def primeB (m : ℕ) : Bool :=
  decide (m < 90 * 90) && decide (2 ≤ m) &&
    (List.range 90).all (fun d => decide (d < 2) || m % d != 0 || m == d)

lemma primeB_sound {m : ℕ} (h : primeB m = true) : m.Prime := by
  unfold primeB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hm, h2⟩, h⟩ := h
  have hm := of_decide_eq_true hm
  have h2 := of_decide_eq_true h2
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hlt : m.minFac < 90 := by
    by_contra hge
    push Not at hge
    nlinarith [Nat.mul_le_mul hge hge]
  rcases h _ hlt with (h | h) | h
  · exact absurd hpp.two_le (by omega)
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · exact hp (h ▸ hpp)

lemma np_of_dvd {m d : ℕ} (h2 : 2 ≤ d) (hlt : d < m) (hd : m % d = 0) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

/-- A compositeness certificate: a small factor. -/
def compB (m : ℕ) : Bool :=
  (decide (7 < m) && (m % 2 == 0 || m % 3 == 0 || m % 5 == 0 || m % 7 == 0)) ||
    (List.range 90).any (fun d => decide (2 ≤ d) && decide (d < m) && m % d == 0)

lemma compB_sound {m : ℕ} (h : compB m = true) : ¬ m.Prime := by
  unfold compB at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Bool.and_eq_true] at h
    obtain ⟨h7, h⟩ := h
    have h7 := of_decide_eq_true h7
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · exact np_of_dvd (d := 2) (by norm_num) (by omega) h
    · exact np_of_dvd (d := 3) (by norm_num) (by omega) h
    · exact np_of_dvd (d := 5) (by norm_num) (by omega) h
    · exact np_of_dvd (d := 7) (by norm_num) (by omega) h
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    obtain ⟨d, _, ⟨h2, hlt⟩, hd⟩ := h
    exact np_of_dvd h2 hlt hd

/-- Every number strictly between `a` and `b` is composite. -/
def gapOK (a b : ℕ) : Bool := (List.range' (a + 1) (b - a - 1)).all compB

/-- One linear pass over a table of consecutive primes. -/
def chain : List ℕ → Bool
  | [] => true
  | [a] => primeB a
  | a :: b :: t => primeB a && decide (a < b) && gapOK a b && chain (b :: t)

lemma chain_spec : ∀ (L : List ℕ), chain L = true → ∀ j, j < L.length →
    primeB (L.getD j 0) = true ∧ (j + 1 < L.length →
      L.getD j 0 < L.getD (j + 1) 0 ∧ gapOK (L.getD j 0) (L.getD (j + 1) 0) = true)
  | [], _, j, hj => absurd hj (by simp)
  | [a], h, j, hj => by
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    exact ⟨h, fun h' => absurd h' (by simp)⟩
  | a :: b :: t, h, j, hj => by
    simp only [chain, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hpa, hab⟩, hg⟩, hrest⟩ := h
    cases j with
    | zero => exact ⟨hpa, fun _ => ⟨of_decide_eq_true hab, hg⟩⟩
    | succ j =>
      have := chain_spec (b :: t) hrest j (by simp only [List.length_cons] at hj ⊢; omega)
      simp only [List.getD_cons_succ, List.length_cons] at this ⊢
      exact ⟨this.1, fun h' => this.2 (by omega)⟩

lemma count_gap {a : ℕ} : ∀ d : ℕ, (∀ m, a ≤ m → m < a + d → ¬ m.Prime) →
    Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    rw [← Nat.add_assoc, Nat.count_succ, ih (fun m h1 h2 => h m h1 (by omega)),
      if_neg (h (a + d) (by omega) (by omega)), Nat.add_zero]

lemma count_table (L : List ℕ) (J : ℕ) (h0 : L.getD 0 0 = 2)
    (hp : ∀ j < J, (L.getD j 0).Prime)
    (hstep : ∀ j, j + 1 < J → L.getD j 0 < L.getD (j + 1) 0 ∧
      ∀ m, L.getD j 0 < m → m < L.getD (j + 1) 0 → ¬ m.Prime) :
    ∀ j < J, Nat.count Nat.Prime (L.getD j 0) = j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [h0]
    decide
  | succ j ih =>
    intro hj
    obtain ⟨hlt, hgap⟩ := hstep j hj
    have hc := count_gap (a := L.getD j 0 + 1) (L.getD (j + 1) 0 - (L.getD j 0 + 1))
      (fun m h1 h2 => hgap m (by omega) (by omega))
    rw [Nat.add_sub_cancel' (by omega)] at hc
    rw [hc, Nat.count_succ, if_pos (hp j (by omega)), ih (by omega)]

set_option maxRecDepth 100000 in
/-- Primes, block 0. -/
def tab0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]

set_option maxRecDepth 100000 in
/-- Primes, block 1. -/
def tab1 : List ℕ := [2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133]

set_option maxRecDepth 100000 in
/-- Primes, block 2. -/
def tab2 : List ℕ := [6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933]

/-- The first 1002 primes. -/
def tabL : List ℕ := tab0 ++ tab1 ++ tab2

set_option maxRecDepth 100000 in
lemma tabL_length : tabL.length = 1002 := by decide +kernel

lemma chain_append : ∀ (A : List ℕ) (b : ℕ) (t : List ℕ), chain (A ++ [b]) = true →
    chain (b :: t) = true → chain (A ++ b :: t) = true
  | [], _, _, _, h => h
  | [a], b, t, h1, h2 => by
    simp only [List.singleton_append, chain, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, b, t, h1, h2 => by
    simp only [List.cons_append, chain, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, chain_append (a' :: A) b t h1.2 h2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma blk0 : chain (tab0 ++ [2749]) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma blk1 : chain (tab1 ++ [6143]) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma blk2 : chain tab2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma tabL_chain : chain tabL = true := by
  have c2 : chain tab2 = true := blk2
  have c1 : chain (tab1 ++ tab2) = true := chain_append tab1 6143 _ blk1 c2
  have c0 : chain (tab0 ++ tab1 ++ tab2) = true := chain_append tab0 2749 _ blk0 c1
  exact c0

set_option maxRecDepth 100000 in
lemma nth_tab : ∀ j < 1002, Nat.nth Nat.Prime j = tabL.getD j 0 := by
  have hs := chain_spec tabL tabL_chain
  rw [tabL_length] at hs
  have hp : ∀ j < 1002, (tabL.getD j 0).Prime := fun j hj => primeB_sound (hs j hj).1
  have hc := count_table tabL 1002 (by decide +kernel) hp (by
    intro j hj
    obtain ⟨hlt, hg⟩ := (hs j (by omega)).2 hj
    refine ⟨hlt, fun m h1 h2 => compB_sound ?_⟩
    exact List.all_eq_true.mp hg m (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
  intro j hj
  have h := Nat.nth_count (hp j hj)
  rwa [hc j hj] at h

/-- Odd trial division from `d` upward, stopping once `d * d > m`. -/
def td (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if m < d * d then true else m % d != 0 && td m fuel (d + 2)

lemma td_sound {m : ℕ} : ∀ fuel d, td m fuel d = true → ∀ k, d ≤ k → k * k ≤ m →
    (k - d) % 2 = 0 → m % k ≠ 0
  | 0, _, h => by simp [td] at h
  | fuel + 1, d, h => by
    intro k hdk hk hpar
    unfold td at h
    split_ifs at h with hlt
    · exact absurd (Nat.mul_le_mul hdk hdk) (by omega)
    · rw [Bool.and_eq_true, bne_iff_ne] at h
      rcases Nat.eq_or_lt_of_le hdk with rfl | hlt'
      · exact h.1
      · exact td_sound fuel (d + 2) h.2 k (by omega) hk (by omega)

/-- Primality by odd trial division. -/
def pB (m : ℕ) : Bool := decide (2 < m) && m % 2 == 1 && td m 685 3

lemma pB_sound {m : ℕ} (h : pB m = true) : m.Prime := by
  unfold pB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h2, hodd⟩, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hd := Nat.minFac_dvd m
  have hne2 : m.minFac ≠ 2 := by
    intro h2'
    rw [h2'] at hd
    omega
  have h3 : 3 ≤ m.minFac := by have := hpp.two_le; omega
  have hodd' : m.minFac % 2 = 1 := hpp.eq_two_or_odd.resolve_left hne2
  exact td_sound 685 3 h m.minFac h3 (by rw [← pow_two]; exact hsq) (by omega)
    (Nat.mod_eq_zero_of_dvd hd)

/-- Row check for consecutive `i`: witness `j` with `p_i p_j - 2` prime. -/
def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | i, j :: t => decide (j ≤ i) && j != 3 && j != 5 && decide (i < 1002) && decide (j < 1002) &&
      pB (tabL.getD i 0 * tabL.getD j 0 - 2) && chk (i + 1) t

/-- Every `i` in `[a, b)` has a good partner. -/
def Cov (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → ∃ j ≤ i, j ≠ 3 ∧ j ≠ 5 ∧
  (Nat.nth Nat.Prime i * Nat.nth Nat.Prime j - 2).Prime

lemma chk_cov : ∀ (L : List ℕ) (a : ℕ), chk a L = true → Cov a (a + L.length)
  | [], a, _ => fun i h1 h2 => absurd h2 (by simp; omega)
  | j :: t, a, h => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hj, h3⟩, h5⟩, hi⟩, hjJ⟩, hp⟩, hrest⟩ := h
    intro i ha hb
    rcases Nat.eq_or_lt_of_le ha with rfl | hlt
    · refine ⟨j, hj, h3, h5, ?_⟩
      rw [nth_tab _ hi, nth_tab _ hjJ]
      exact pB_sound hp
    · exact chk_cov t (a + 1) hrest i hlt (by simp only [List.length_cons] at hb; omega)

lemma cov_trans {a b c : ℕ} (h1 : Cov a b) (h2 : Cov b c) : Cov a c := fun i ha hc => by
  rcases Nat.lt_or_ge i b with h | h
  · exact h1 i ha h
  · exact h2 i h hc

/-- Witnesses for `6 ≤ i < 106`. -/
def w0 : List ℕ := [2, 7, 1, 4, 7, 1, 4, 1, 1, 1, 2, 1, 1, 1, 11, 7, 4, 2, 20, 2, 1, 8, 7, 1, 1, 2, 1, 18, 2, 10, 11, 1, 1, 2, 6, 1, 1, 1, 2, 7, 1, 10, 9, 7, 2, 2, 17, 1, 1, 1, 4, 1, 1, 4, 18, 1, 1, 2, 1, 2, 1, 1, 1, 11, 4, 4, 7, 1, 17, 2, 9, 7, 1, 11, 6, 10, 1, 1, 17, 1, 2, 7, 1, 18, 1, 2, 1, 1, 7, 4, 2, 8, 1, 1, 7, 1, 12, 2, 7, 11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b0 : Cov 6 106 := chk_cov w0 6 (by decide +kernel)

/-- Witnesses for `106 ≤ i < 206`. -/
def w1 : List ℕ := [1, 1, 6, 1, 13, 10, 2, 11, 7, 2, 11, 8, 8, 4, 28, 1, 1, 2, 7, 9, 7, 2, 1, 10, 10, 4, 1, 1, 1, 18, 2, 7, 1, 6, 13, 4, 1, 2, 7, 4, 1, 2, 7, 4, 7, 4, 1, 1, 1, 1, 28, 2, 11, 2, 2, 1, 7, 15, 6, 14, 1, 11, 10, 1, 6, 1, 2, 11, 7, 27, 10, 1, 1, 11, 1, 1, 13, 2, 1, 4, 7, 11, 11, 4, 1, 2, 1, 1, 1, 4, 7, 1, 9, 2, 2, 1, 1, 21, 6, 14]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b1 : Cov 106 206 := chk_cov w1 106 (by decide +kernel)

/-- Witnesses for `206 ≤ i < 306`. -/
def w2 : List ℕ := [17, 1, 4, 7, 1, 8, 1, 1, 14, 7, 13, 2, 1, 2, 7, 24, 2, 10, 9, 36, 1, 2, 1, 2, 1, 17, 7, 1, 1, 2, 7, 4, 4, 4, 1, 1, 11, 7, 1, 2, 11, 2, 10, 12, 1, 1, 9, 10, 8, 2, 1, 7, 1, 1, 1, 1, 11, 1, 9, 10, 2, 8, 1, 1, 13, 7, 13, 18, 18, 1, 2, 10, 7, 1, 4, 37, 6, 1, 13, 22, 10, 6, 17, 9, 1, 2, 1, 1, 10, 2, 1, 4, 4, 11, 10, 22, 10, 1, 20, 7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b2 : Cov 206 306 := chk_cov w2 206 (by decide +kernel)

/-- Witnesses for `306 ≤ i < 406`. -/
def w3 : List ℕ := [1, 10, 2, 17, 2, 2, 15, 1, 2, 11, 4, 22, 1, 4, 7, 18, 1, 1, 6, 1, 7, 1, 1, 1, 1, 1, 18, 2, 7, 22, 17, 6, 1, 7, 10, 2, 6, 13, 1, 6, 17, 1, 15, 1, 17, 1, 2, 11, 7, 1, 4, 12, 8, 2, 1, 1, 6, 6, 18, 1, 16, 1, 1, 1, 7, 2, 2, 17, 1, 2, 2, 13, 2, 11, 2, 2, 7, 22, 18, 2, 1, 18, 17, 1, 10, 2, 14, 7, 2, 11, 7, 9, 1, 1, 18, 2, 7, 1, 4, 13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b3 : Cov 306 406 := chk_cov w3 306 (by decide +kernel)

/-- Witnesses for `406 ≤ i < 506`. -/
def w4 : List ℕ := [1, 4, 35, 9, 20, 14, 1, 7, 13, 1, 4, 7, 1, 1, 2, 11, 1, 4, 10, 2, 1, 2, 26, 4, 1, 2, 17, 1, 1, 8, 17, 1, 1, 11, 2, 2, 7, 12, 10, 2, 24, 9, 7, 21, 11, 4, 6, 9, 1, 1, 24, 2, 20, 1, 10, 1, 2, 1, 18, 10, 7, 1, 6, 20, 17, 1, 4, 7, 1, 10, 2, 21, 2, 8, 13, 6, 1, 4, 10, 1, 11, 15, 11, 1, 7, 6, 7, 1, 6, 20, 1, 2, 7, 1, 2, 13, 4, 7, 1, 6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b4 : Cov 406 506 := chk_cov w4 406 (by decide +kernel)

/-- Witnesses for `506 ≤ i < 606`. -/
def w5 : List ℕ := [1, 1, 1, 11, 6, 2, 11, 6, 1, 7, 2, 30, 2, 21, 1, 7, 2, 1, 24, 9, 11, 38, 2, 8, 1, 1, 7, 1, 11, 1, 30, 2, 10, 1, 1, 2, 10, 4, 6, 7, 1, 1, 11, 9, 9, 1, 9, 1, 4, 17, 7, 4, 21, 7, 6, 2, 12, 1, 17, 26, 1, 10, 2, 2, 1, 6, 18, 18, 1, 8, 8, 10, 2, 7, 1, 20, 1, 12, 1, 23, 17, 4, 6, 1, 1, 1, 10, 4, 7, 18, 2, 1, 6, 4, 8, 1, 7, 1, 12, 2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b5 : Cov 506 606 := chk_cov w5 506 (by decide +kernel)

/-- Witnesses for `606 ≤ i < 706`. -/
def w6 : List ℕ := [6, 1, 13, 1, 13, 1, 8, 17, 1, 8, 18, 1, 7, 4, 10, 1, 1, 7, 8, 10, 4, 4, 21, 11, 20, 14, 12, 1, 1, 2, 11, 7, 1, 1, 11, 1, 9, 7, 4, 2, 1, 1, 1, 10, 7, 8, 1, 2, 11, 17, 2, 22, 1, 2, 1, 1, 1, 6, 18, 8, 11, 26, 17, 2, 9, 1, 1, 11, 6, 2, 11, 7, 1, 1, 4, 10, 1, 18, 7, 1, 2, 18, 1, 11, 2, 13, 28, 1, 2, 10, 2, 8, 1, 2, 13, 1, 1, 12, 13, 4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b6 : Cov 606 706 := chk_cov w6 606 (by decide +kernel)

/-- Witnesses for `706 ≤ i < 806`. -/
def w7 : List ℕ := [11, 12, 1, 6, 14, 2, 13, 10, 1, 10, 33, 11, 8, 10, 7, 1, 27, 28, 1, 4, 13, 1, 9, 1, 49, 2, 11, 17, 11, 22, 1, 2, 10, 12, 1, 13, 8, 11, 2, 11, 25, 1, 7, 1, 17, 4, 6, 1, 2, 13, 7, 11, 4, 10, 1, 1, 2, 7, 7, 7, 4, 2, 1, 1, 1, 1, 7, 4, 10, 2, 1, 10, 2, 4, 13, 4, 1, 13, 8, 32, 11, 1, 6, 14, 1, 1, 7, 4, 7, 1, 6, 13, 9, 1, 1, 1, 13, 1, 2, 7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b7 : Cov 706 806 := chk_cov w7 706 (by decide +kernel)

/-- Witnesses for `806 ≤ i < 906`. -/
def w8 : List ℕ := [2, 10, 24, 1, 11, 7, 6, 1, 14, 13, 18, 1, 16, 10, 25, 2, 15, 2, 1, 17, 6, 2, 1, 11, 37, 11, 16, 24, 7, 13, 4, 60, 18, 1, 1, 1, 2, 17, 21, 9, 10, 1, 2, 7, 13, 16, 2, 1, 10, 18, 4, 14, 10, 11, 24, 9, 1, 1, 1, 11, 4, 10, 14, 8, 1, 2, 1, 4, 24, 1, 11, 1, 7, 4, 1, 2, 2, 4, 1, 24, 6, 1, 1, 1, 8, 10, 9, 7, 1, 4, 1, 1, 10, 11, 1, 4, 6, 36, 11, 4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b8 : Cov 806 906 := chk_cov w8 806 (by decide +kernel)

/-- Witnesses for `906 ≤ i < 1001`. -/
def w9 : List ℕ := [1, 28, 2, 6, 2, 2, 1, 7, 2, 11, 1, 1, 1, 13, 4, 17, 18, 6, 13, 1, 1, 1, 4, 7, 15, 7, 1, 1, 1, 9, 1, 7, 10, 10, 20, 4, 2, 1, 7, 7, 1, 6, 24, 2, 11, 1, 1, 2, 11, 1, 1, 11, 19, 20, 1, 9, 8, 4, 28, 1, 8, 1, 7, 22, 4, 7, 1, 1, 1, 1, 35, 4, 21, 1, 6, 41, 10, 1, 7, 11, 12, 6, 2, 4, 4, 1, 1, 11, 1, 10, 4, 2, 1, 4, 7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b9 : Cov 906 1001 := chk_cov w9 906 (by decide +kernel)

lemma all : Cov 6 1001 := cov_trans (cov_trans (cov_trans (cov_trans (cov_trans (cov_trans (cov_trans (cov_trans (cov_trans (b0) b1) b2) b3) b4) b5) b6) b7) b8) b9

end OMA.P_oeis_a321855_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a321855_R1_H2_R1_H1_R1.H1 := fun i h1 h2 => OMA.P_oeis_a321855_R1_H2_R1_H1_R1_H1.all i h1 (by omega)
