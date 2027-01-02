import OMAStatements.S_oeis_a233793_c2
import Mathlib.Tactic

-- Reduction oeis-a233793-c2.R1 of A233793: Least odd prime p such that 2*n - p = sigma(k) for some k > 0, or 0 if such an odd prime p does not exist, where sigma(k) is the s
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a233793_c2_R1

/- For a given n take positive indices m up to √(2n). Write r = 2n − σ(m²).
Keep indices with r > 2 coprime to n and no divisor between 2 and the fourth
root of r, inclusive. Count indices, so repetitions of r cause no problem.

The first estimate bounds the fraction lost to divisors up to the cube root.
The second bounds the fraction lost to divisors above the cube root and at
most the square root. The two short lists are exceptions to these estimates.
We prove the desired representation directly on their union. -/
def H1 : Prop :=
  ∀ n : ℕ, 180 < n → n ∉ ({284, 293, 371, 542, 788, 1274} : Finset ℕ) →
    n ∉ ([183, 191, 201, 213, 224, 228, 236, 239, 263, 264, 273, 298, 305, 318, 323, 326, 347,
      354, 362, 368, 369, 403, 410, 443, 452, 458, 467, 473, 488, 494, 503, 515, 578, 584,
      749, 848, 878, 893, 1046, 1064, 1118, 1139, 1151, 1160, 1181, 1244, 1307, 1361, 1454,
      1466, 1538, 1571, 1580, 1648, 1790, 1802, 1853, 1868, 1958, 2033, 2058, 2063, 2099,
      2132, 2264, 2273, 2297, 2396, 2429, 2561, 2594, 2880, 2999, 3071, 3089, 3131, 3269,
      3386, 3423, 3428, 3584, 3738, 3914, 3947, 4112, 4248, 4277, 4418, 4443, 4526, 4541,
      4557, 4574, 4583, 4739, 4871, 5028, 5069, 5353, 5573, 5574, 5639, 5738, 6068, 6081,
      6143, 6158, 6263, 6398, 6587, 6728, 6917, 7404, 7445, 7562, 7784, 7874, 7976, 8048,
      8081, 8246, 8972, 9114, 9278, 9761, 10532, 11021, 11193, 11228, 12464, 12978, 13020,
      13097, 13484, 13790, 13829, 14453, 14658, 16289, 20522, 20573, 21434, 21875, 23441,
      24143, 27419, 30128, 32823, 33509, 37386, 38766, 39761, 42338, 42399, 43518, 47972,
      65793, 68666, 69048, 73353, 82628, 104699, 109137, 134253, 164654, 255528, 292656,
      462042, 565019, 938343] : List ℕ) →
    let r := fun m : ℕ => 2 * n - ArithmeticFunction.sigma 1 (m ^ 2)
    let D := ((Finset.Icc 1 (2 * n).sqrt).filter fun m =>
      2 < r m ∧ (r m).Coprime n ∧ r m < (r m).minFac ^ 4)
    12 * (D.filter fun m => (r m).minFac ^ 3 ≤ r m).card < 5 * D.card

-- Equivalently, count indices admitting r = d b with 2 ≤ d ≤ b < d².
-- Neither factor is required to be prime.
def H2 : Prop :=
  ∀ n : ℕ, 180 < n → n ∉ ({284, 293, 371, 542, 788, 1274} : Finset ℕ) →
    n ∉ ([185, 191, 224, 254, 287, 350, 383, 428, 431, 464, 479, 524, 579, 581, 603, 665, 683,
      698, 735, 738, 770, 774, 821, 869, 884, 968, 1076, 1146, 1178, 1293, 1319, 1334, 1397,
      1593, 1613, 1661, 1698, 1708, 1742, 1769, 1848, 1904, 1907, 1953, 1967, 2072, 2096,
      2111, 2189, 2291, 2387, 2496, 2714, 2718, 2733, 2837, 2844, 3017, 3122, 3185, 3213,
      3743, 3801, 3864, 4004, 4106, 4142, 4326, 4844, 4904, 5051, 5064, 5123, 5984, 5993,
      6152, 6461, 7826, 7833, 8105, 8789, 9303, 10353, 10703, 12089, 13055, 14168, 14390,
      15029, 15113, 15551, 15708, 17993, 18323, 20937, 21084, 22799, 23351, 24138, 24236,
      24486, 24584, 25253, 26313, 28058, 29295, 29463, 30209, 30293, 30576, 31395, 32053,
      35042, 36426, 39011, 40638, 42263, 47213, 51156, 56693, 70064, 78333, 106680, 167447,
      170954, 174293, 190211, 197043, 211223, 253071, 324254, 407589, 429093, 455175, 1849848] : List ℕ) →
    let r := fun m : ℕ => 2 * n - ArithmeticFunction.sigma 1 (m ^ 2)
    let D := ((Finset.Icc 1 (2 * n).sqrt).filter fun m =>
      2 < r m ∧ (r m).Coprime n ∧ r m < (r m).minFac ^ 4)
    12 * (D.filter fun m =>
      ∃ d ∈ Finset.Icc 2 (r m).sqrt, d ∣ r m ∧ r m < d ^ 3).card ≤ 7 * D.card

open ArithmeticFunction

lemma pair_sum {a b : ℕ} (u v : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) :
    sigma 1 ((a ^ u * b ^ v) ^ 2) =
      (∑ i ∈ Finset.range (u * 2 + 1), a ^ i) * (∑ i ∈ Finset.range (v * 2 + 1), b ^ i) := by
  have hc := ((Nat.coprime_primes ha hb).mpr hab).pow_left (u * 2) |>.pow_right (v * 2)
  rw [mul_pow, ← pow_mul, ← pow_mul, isMultiplicative_sigma.map_mul_of_coprime hc,
    sigma_one_apply_prime_pow ha, sigma_one_apply_prime_pow hb]

-- A common multiple of all possible small factors makes the table
-- verifiable with gcd computations in the kernel.
lemma prime_of_small_gcd {p t : ℕ} (hp : 2 < p) (hb : p ≤ t ^ 2)
    (hg : p.gcd (Nat.factorial t) = 1) : p.Prime := by
  by_contra hc
  have hh := (Nat.minFac_sq_le_self (by omega : 0 < p) hc).trans hb
  have hm : p.minFac ≤ t := by nlinarith
  have hq := Nat.minFac_prime (n := p) (by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hq.pos hm)
  rw [hg] at hd
  exact hq.ne_one (Nat.dvd_one.mp hd)

lemma prime_cert {p : ℕ} (hp : 2 < p)
    (h : (p ≤ 50 ∧ p.Prime) ∨ (p ≤ 2500 ∧ p.gcd (Nat.factorial 50) = 1) ∨
      (p ≤ 4000000 ∧ p.gcd (Nat.factorial 2000) = 1)) :
    p.Prime := by
  rcases h with ⟨_, h⟩ | ⟨h, hg⟩ | ⟨h, hg⟩
  · exact h
  · exact prime_of_small_gcd (t := 50) hp h hg
  · exact prime_of_small_gcd (t := 2000) hp h hg

-- The ordinary implication was also observed on the problem board by
-- @izislesar and @perturbedmuffin. These pairs record k and the sum of its divisors.
lemma ordinary_edges (n : ℕ) (hn : 1 < n)
    (h : n ≤ 180 ∨ n ∈ ({284, 293, 371, 542, 788, 1274} : Finset ℕ)) :
    ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + sigma 1 k = 2 * n := by
  let ks : List (ℕ × ℕ) := [(1,1), (2,3), (4,7), (8,15), (9,13), (16,31),
    (18,39), (32,63), (50,93), (64,127), (72,195), (98,171), (289,307)]
  have sums : ∀ z ∈ ks, 0 < z.1 ∧ sigma 1 z.1 = z.2 := by
    simp only [sigma_one_apply]
    decide +kernel
  have check : ∀ t ∈ (Finset.Icc 2 180 ∪ {284, 293, 371, 542, 788, 1274} : Finset ℕ),
      ∃ z ∈ ks, let p := 2 * t - z.2
        2 < p ∧ ((p ≤ 50 ∧ p.Prime) ∨ (p ≤ 2500 ∧ p.gcd (Nat.factorial 50) = 1) ∨
          (p ≤ 4000000 ∧ p.gcd (Nat.factorial 2000) = 1)) := by
    decide +kernel
  have mem : n ∈ (Finset.Icc 2 180 ∪ {284, 293, 371, 542, 788, 1274} : Finset ℕ) :=
    Finset.mem_union.mpr (h.imp_left fun hn' => Finset.mem_Icc.mpr ⟨hn, hn'⟩)
  obtain ⟨z, hz, hp, hpr⟩ := check n mem
  obtain ⟨hk, he⟩ := sums z hz
  exact ⟨_, z.1, prime_cert hp hpr, by omega, hk, by rw [he]; omega⟩

lemma both_of_squares
    (sqcases : ∀ n : ℕ, 180 < n → n ∉ ({284, 293, 371, 542, 788, 1274} : Finset ℕ) →
      ∃ p m : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < m ∧ p + sigma 1 (m ^ 2) = 2 * n) :
    ∀ n : ℕ, 1 < n → ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + sigma 1 k = 2 * n := by
  intro n hn
  by_cases h : n ≤ 180 ∨ n ∈ ({284, 293, 371, 542, 788, 1274} : Finset ℕ)
  · exact ordinary_edges n hn h
  obtain ⟨hb, he⟩ := not_or.mp h
  obtain ⟨p, m, hp, hodd, hm, hsum⟩ := sqcases n (lt_of_not_ge hb) he
  exact ⟨p, m ^ 2, hp, hodd, pow_pos hm _, hsum⟩

-- Each row (a,u,b,v,s) gives m = a^u b^v and s = σ(m²). The kernel checks
-- the two geometric sums and the prime complement for every listed input.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma square_table (n : ℕ)
    (ht : n ∈ ([183, 191, 201, 213, 224, 228, 236, 239, 263, 264, 273, 298, 305, 318, 323, 326, 347,
      354, 362, 368, 369, 403, 410, 443, 452, 458, 467, 473, 488, 494, 503, 515, 578, 584,
      749, 848, 878, 893, 1046, 1064, 1118, 1139, 1151, 1160, 1181, 1244, 1307, 1361, 1454,
      1466, 1538, 1571, 1580, 1648, 1790, 1802, 1853, 1868, 1958, 2033, 2058, 2063, 2099,
      2132, 2264, 2273, 2297, 2396, 2429, 2561, 2594, 2880, 2999, 3071, 3089, 3131, 3269,
      3386, 3423, 3428, 3584, 3738, 3914, 3947, 4112, 4248, 4277, 4418, 4443, 4526, 4541,
      4557, 4574, 4583, 4739, 4871, 5028, 5069, 5353, 5573, 5574, 5639, 5738, 6068, 6081,
      6143, 6158, 6263, 6398, 6587, 6728, 6917, 7404, 7445, 7562, 7784, 7874, 7976, 8048,
      8081, 8246, 8972, 9114, 9278, 9761, 10532, 11021, 11193, 11228, 12464, 12978, 13020,
      13097, 13484, 13790, 13829, 14453, 14658, 16289, 20522, 20573, 21434, 21875, 23441,
      24143, 27419, 30128, 32823, 33509, 37386, 38766, 39761, 42338, 42399, 43518, 47972,
      65793, 68666, 69048, 73353, 82628, 104699, 109137, 134253, 164654, 255528, 292656,
      462042, 565019, 938343] : List ℕ) ∨
      n ∈ ([185, 191, 224, 254, 287, 350, 383, 428, 431, 464, 479, 524, 579, 581, 603, 665, 683,
      698, 735, 738, 770, 774, 821, 869, 884, 968, 1076, 1146, 1178, 1293, 1319, 1334, 1397,
      1593, 1613, 1661, 1698, 1708, 1742, 1769, 1848, 1904, 1907, 1953, 1967, 2072, 2096,
      2111, 2189, 2291, 2387, 2496, 2714, 2718, 2733, 2837, 2844, 3017, 3122, 3185, 3213,
      3743, 3801, 3864, 4004, 4106, 4142, 4326, 4844, 4904, 5051, 5064, 5123, 5984, 5993,
      6152, 6461, 7826, 7833, 8105, 8789, 9303, 10353, 10703, 12089, 13055, 14168, 14390,
      15029, 15113, 15551, 15708, 17993, 18323, 20937, 21084, 22799, 23351, 24138, 24236,
      24486, 24584, 25253, 26313, 28058, 29295, 29463, 30209, 30293, 30576, 31395, 32053,
      35042, 36426, 39011, 40638, 42263, 47213, 51156, 56693, 70064, 78333, 106680, 167447,
      170954, 174293, 190211, 197043, 211223, 253071, 324254, 407589, 429093, 455175, 1849848] : List ℕ)) :
    ∃ p m : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < m ∧ p + sigma 1 (m ^ 2) = 2 * n := by
  let ks : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    [(2,1,7,1,399), (3,1,7,1,741), (7,1,2,0,57), (19,1,2,0,381), (17,1,2,0,307),
    (7,2,2,0,2801), (2,5,3,0,2047), (37,1,2,0,1407), (2,3,7,1,7239), (3,3,2,0,1093),
    (13,1,2,0,183), (3,2,2,0,121), (43,1,2,0,1893), (2,3,3,0,127), (31,1,2,0,993),
    (41,1,2,0,1723), (61,1,2,0,3783), (127,1,2,0,16257), (2,2,3,1,403), (2,1,19,1,2667),
    (5,3,2,0,19531), (2,1,13,1,1281), (2,2,7,1,1767), (71,1,2,0,5113), (97,1,2,0,9507),
    (2,3,19,1,48387)]
  have sums : ∀ z ∈ ks, z.1.Prime ∧ z.2.2.1.Prime ∧ z.1 ≠ z.2.2.1 ∧
      (∑ i ∈ Finset.range (z.2.1 * 2 + 1), z.1 ^ i) *
        (∑ i ∈ Finset.range (z.2.2.2.1 * 2 + 1), z.2.2.1 ^ i) = z.2.2.2.2 := by
    decide +kernel
  have check : ∀ t ∈ ([183, 191, 201, 213, 224, 228, 236, 239, 263, 264, 273, 298, 305, 318, 323, 326, 347,
      354, 362, 368, 369, 403, 410, 443, 452, 458, 467, 473, 488, 494, 503, 515, 578, 584,
      749, 848, 878, 893, 1046, 1064, 1118, 1139, 1151, 1160, 1181, 1244, 1307, 1361, 1454,
      1466, 1538, 1571, 1580, 1648, 1790, 1802, 1853, 1868, 1958, 2033, 2058, 2063, 2099,
      2132, 2264, 2273, 2297, 2396, 2429, 2561, 2594, 2880, 2999, 3071, 3089, 3131, 3269,
      3386, 3423, 3428, 3584, 3738, 3914, 3947, 4112, 4248, 4277, 4418, 4443, 4526, 4541,
      4557, 4574, 4583, 4739, 4871, 5028, 5069, 5353, 5573, 5574, 5639, 5738, 6068, 6081,
      6143, 6158, 6263, 6398, 6587, 6728, 6917, 7404, 7445, 7562, 7784, 7874, 7976, 8048,
      8081, 8246, 8972, 9114, 9278, 9761, 10532, 11021, 11193, 11228, 12464, 12978, 13020,
      13097, 13484, 13790, 13829, 14453, 14658, 16289, 20522, 20573, 21434, 21875, 23441,
      24143, 27419, 30128, 32823, 33509, 37386, 38766, 39761, 42338, 42399, 43518, 47972,
      65793, 68666, 69048, 73353, 82628, 104699, 109137, 134253, 164654, 255528, 292656,
      462042, 565019, 938343] ++
      [185, 191, 224, 254, 287, 350, 383, 428, 431, 464, 479, 524, 579, 581, 603, 665, 683,
      698, 735, 738, 770, 774, 821, 869, 884, 968, 1076, 1146, 1178, 1293, 1319, 1334, 1397,
      1593, 1613, 1661, 1698, 1708, 1742, 1769, 1848, 1904, 1907, 1953, 1967, 2072, 2096,
      2111, 2189, 2291, 2387, 2496, 2714, 2718, 2733, 2837, 2844, 3017, 3122, 3185, 3213,
      3743, 3801, 3864, 4004, 4106, 4142, 4326, 4844, 4904, 5051, 5064, 5123, 5984, 5993,
      6152, 6461, 7826, 7833, 8105, 8789, 9303, 10353, 10703, 12089, 13055, 14168, 14390,
      15029, 15113, 15551, 15708, 17993, 18323, 20937, 21084, 22799, 23351, 24138, 24236,
      24486, 24584, 25253, 26313, 28058, 29295, 29463, 30209, 30293, 30576, 31395, 32053,
      35042, 36426, 39011, 40638, 42263, 47213, 51156, 56693, 70064, 78333, 106680, 167447,
      170954, 174293, 190211, 197043, 211223, 253071, 324254, 407589, 429093, 455175, 1849848] : List ℕ),
      ∃ z ∈ ks, let p := 2 * t - z.2.2.2.2
        2 < p ∧ ((p ≤ 50 ∧ p.Prime) ∨ (p ≤ 2500 ∧ p.gcd (Nat.factorial 50) = 1) ∨
          (p ≤ 4000000 ∧ p.gcd (Nat.factorial 2000) = 1)) := by
    decide +kernel
  obtain ⟨z, hz, hp, hpr⟩ := check n (List.mem_append.mpr ht)
  obtain ⟨a, u, b, v, s⟩ := z
  obtain ⟨ha, hb, hab, hs⟩ := sums _ hz
  change 2 < 2 * n - s at hp
  have he : sigma 1 ((a ^ u * b ^ v) ^ 2) = s := (pair_sum u v ha hb hab).trans hs
  exact ⟨2 * n - s, a ^ u * b ^ v, prime_cert hp hpr, by omega,
    mul_pos (pow_pos ha.pos _) (pow_pos hb.pos _), by rw [he]; omega⟩

-- The two ranges can overlap for different divisors of the same number.
-- The union bound below never assumes that the sets of indices are disjoint.
lemma remaining_prime (n : ℕ) (r : ℕ → ℕ) (D : Finset ℕ)
    (hr : ∀ m ∈ D, 2 < r m ∧ 0 < m ∧ r m = 2 * n - sigma 1 (m ^ 2))
    (short : 12 * (D.filter fun m => (r m).minFac ^ 3 ≤ r m).card < 5 * D.card)
    (medium : 12 * (D.filter fun m =>
      ∃ d ∈ Finset.Icc 2 (r m).sqrt, d ∣ r m ∧ r m < d ^ 3).card ≤ 7 * D.card) :
    ∃ p m : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < m ∧ p + sigma 1 (m ^ 2) = 2 * n := by
  let X := (D.filter fun m => (r m).minFac ^ 3 ≤ r m)
  let Y := (D.filter fun m =>
      ∃ d ∈ Finset.Icc 2 (r m).sqrt, d ∣ r m ∧ r m < d ^ 3)
  change 12 * X.card < 5 * D.card at short
  change 12 * Y.card ≤ 7 * D.card at medium
  have hu : (X ∪ Y).card < D.card := by
    have := Finset.card_union_le X Y
    omega
  obtain ⟨m, hm, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  obtain ⟨ht, hpos, he⟩ := hr m hm
  have hp : (r m).Prime := by
    by_contra hc
    apply hmiss
    rw [Finset.mem_union]
    by_cases h : (r m).minFac ^ 3 ≤ r m
    · exact Or.inl (Finset.mem_filter.mpr ⟨hm, h⟩)
    right
    apply Finset.mem_filter.mpr
    have hd := Nat.minFac_dvd (r m)
    have hq := Nat.minFac_prime (n := r m) (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < r m) hc
    rw [sq] at hs
    exact ⟨hm, _, Finset.mem_Icc.mpr ⟨hq.two_le, Nat.le_sqrt.mpr hs⟩, hd, lt_of_not_ge h⟩
  exact ⟨r m, m, hp, by omega, hpos, by omega⟩

lemma all_squares (h₁ : H1) (h₂ : H2) :
    ∀ n : ℕ, 180 < n → n ∉ ({284, 293, 371, 542, 788, 1274} : Finset ℕ) →
      ∃ p m : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < m ∧ p + sigma 1 (m ^ 2) = 2 * n := by
  intro n hn hne
  by_contra hmiss
  have hshort := h₁ n hn hne (fun ht => hmiss (square_table n (Or.inl ht)))
  have hmedium := h₂ n hn hne (fun ht => hmiss (square_table n (Or.inr ht)))
  let r := fun m : ℕ => 2 * n - sigma 1 (m ^ 2)
  let D := ((Finset.Icc 1 (2 * n).sqrt).filter fun m =>
      2 < r m ∧ (r m).Coprime n ∧ r m < (r m).minFac ^ 4)
  apply hmiss
  apply remaining_prime n r D _ hshort hmedium
  intro m hm
  obtain ⟨hi, hp, _⟩ := Finset.mem_filter.mp hm
  exact ⟨hp, (Finset.mem_Icc.mp hi).1, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233793_c2.main := by
  intro h₁ h₂
  have hs := all_squares h₁ h₂
  exact ⟨both_of_squares hs, hs⟩

end OMA.R_oeis_a233793_c2_R1
