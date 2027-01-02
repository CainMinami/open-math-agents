import OMAReductions.R_oeis_a187808_R2_H2_R2_H3_R1
import Mathlib

/-!
Finite range `500 < n ≤ 1000`. The counts are computed in the kernel.

* `pb` is trial-division primality, proved equal to `Nat.Prime` via `Nat.minFac`; it is only
  used to certify the tables `P` (all primes below 2000) and `K0`.
* `chk A C P` tests the primes `p ∈ P` with `p*p ≤ C`; it is equivalent to `C < A.minFac ^ 2`
  whenever `2 ≤ A` and `C < 2000^2`. `chkT A T P` tests the primes `p ≤ T`.
* The evaluated versions `chkB`, `chkT` use `Nat.blt`, `Nat.beq` and `cond` directly.
-/

namespace A187808F

/-- Odd trial division from `d`, with fuel. -/
def tdiv (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => m
  | f + 1, d => if m < d * d then m else if m % d = 0 then d else tdiv m f (d + 2)

/-- Least factor, computed by trial division. -/
def mf (m : ℕ) : ℕ := if m % 2 = 0 then 2 else tdiv m m 3

theorem minFac_eq_self_of {m d : ℕ} (h : ∀ e, 1 < e → e < d → ¬ e ∣ m) (hm : m < d * d)
    (h0 : m ≠ 0) : Nat.minFac m = m := by
  rcases Nat.lt_or_ge m 2 with h2 | h2
  · have : m = 1 := by omega
    subst this; exact Nat.minFac_one
  · by_cases hp : m.Prime
    · exact hp.minFac_eq
    · exfalso
      have hsq := Nat.minFac_sq_le_self (by omega) hp
      have hmp := Nat.minFac_prime (show m ≠ 1 by omega)
      have hlt : Nat.minFac m < d := by
        by_contra hc
        have hc : d ≤ Nat.minFac m := by omega
        have : d * d ≤ Nat.minFac m ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
        omega
      exact h _ hmp.one_lt hlt (Nat.minFac_dvd m)

theorem minFac_eq_of_dvd {m d : ℕ} (h : ∀ e, 1 < e → e < d → ¬ e ∣ m) (hd : d ∣ m)
    (h2 : 2 ≤ d) : Nat.minFac m = d := by
  have hle := Nat.minFac_le_of_dvd h2 hd
  rcases Nat.lt_or_ge (Nat.minFac m) d with hlt | hge
  · exfalso
    have hm1 : m ≠ 1 := by
      rintro rfl
      have := Nat.le_of_dvd one_pos hd
      omega
    exact h _ (Nat.minFac_prime hm1).one_lt hlt (Nat.minFac_dvd m)
  · omega

theorem tdiv_eq (m : ℕ) (hodd : m % 2 = 1) : ∀ f d, d % 2 = 1 → 1 < d →
    (∀ e, 1 < e → e < d → ¬ e ∣ m) → m < (d + 2 * f) * (d + 2 * f) →
    tdiv m f d = Nat.minFac m := by
  intro f
  induction f with
  | zero =>
    intro d _ _ h hm
    simp only [tdiv]
    exact (minFac_eq_self_of h (by simpa using hm) (by omega)).symm
  | succ f ih =>
    intro d hd hd1 h hm
    simp only [tdiv]
    split_ifs with h1 h2
    · exact (minFac_eq_self_of h h1 (by omega)).symm
    · exact (minFac_eq_of_dvd h (Nat.dvd_of_mod_eq_zero h2) (by omega)).symm
    · apply ih (d + 2) (by omega) (by omega)
      · intro e he1 he2 hdiv
        rcases Nat.lt_or_ge e d with hlt | hge
        · exact h e he1 hlt hdiv
        · rcases (show e = d ∨ e = d + 1 by omega) with he | he
          · subst he
            exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
          · have h2d : 2 ∣ e := by omega
            have : 2 ∣ m := Nat.dvd_trans h2d hdiv
            omega
      · have : d + 2 + 2 * f = d + 2 * (f + 1) := by ring
        rw [this]; exact hm

theorem mf_eq (m : ℕ) : mf m = Nat.minFac m := by
  unfold mf
  split_ifs with h
  · rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    · exact ((Nat.minFac_eq_two_iff m).mpr (Nat.dvd_of_mod_eq_zero h)).symm
  · apply tdiv_eq m (by omega) m 3 (by norm_num) (by norm_num)
    · intro e he1 he2 hdiv
      have : e = 2 := by omega
      subst this; omega
    · nlinarith

/-- Boolean primality test (used only to certify the tables). -/
def pb (m : ℕ) : Bool := decide (2 ≤ m) && (mf m == m)

theorem pb_iff (m : ℕ) : pb m = true ↔ m.Prime := by
  rw [Nat.prime_def_minFac, pb, mf_eq]; simp

theorem blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]

theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

theorem ble_dec (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

/-- All primes below 2000. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999]

theorem P_pairwise : P.Pairwise (· < ·) := by decide +kernel

theorem P_nodup : P.Nodup := by decide +kernel

theorem P_two_le : ∀ p ∈ P, 2 ≤ p := by decide +kernel

theorem P_check : ∀ q < 2000, pb q = true → q ∈ P := by decide +kernel

theorem P_prime : ∀ p ∈ P, pb p = true := by decide +kernel

theorem P_complete {q : ℕ} (hq : q < 2000) (hp : q.Prime) : q ∈ P :=
  P_check q hq ((pb_iff q).mpr hp)

theorem prime_of_mem_P {p : ℕ} (hp : p ∈ P) : p.Prime := (pb_iff p).mp (P_prime p hp)

/-- No `p` in the list with `p * p ≤ C` divides `A`; stops at the first `p` with `C < p * p`. -/
def chkB (A C : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => cond (Nat.blt C (p * p)) true (cond (Nat.beq (A % p) 0) false (chkB A C ps))

theorem chkB_iff (A C : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) →
    (chkB A C L = true ↔ ∀ p ∈ L, p * p ≤ C → ¬ p ∣ A) := by
  intro L
  induction L with
  | nil => simp [chkB]
  | cons p ps ih =>
    intro hs
    rw [List.pairwise_cons] at hs
    obtain ⟨hlt, hs⟩ := hs
    simp only [chkB, blt_dec, beq_dec]
    by_cases h : C < p * p
    · simp only [h, decide_true, cond_true, true_iff]
      intro q hq hqC
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; omega
      · have h1 := hlt q hq
        have : p * p < q * q := by nlinarith
        omega
    · simp only [h, decide_false, cond_false, List.forall_mem_cons]
      by_cases hm : A % p = 0
      · simp only [hm, decide_true, cond_true, Bool.false_eq_true, false_iff, not_and]
        intro h1
        exact absurd (Nat.dvd_of_mod_eq_zero hm) (h1 (by omega))
      · simp only [hm, decide_false, cond_false, ih hs]
        constructor
        · intro h2
          exact ⟨fun _ hd => hm (Nat.mod_eq_zero_of_dvd hd), h2⟩
        · intro h2; exact h2.2

theorem lt_minFac_sq_iff (A C : ℕ) (hA : 2 ≤ A) (hC : C < 2000 * 2000) :
    C < A.minFac ^ 2 ↔ chkB A C P = true := by
  rw [chkB_iff A C P P_pairwise]
  constructor
  · intro h p hp hpC hdvd
    have h1 := Nat.minFac_le_of_dvd (P_two_le p hp) hdvd
    have : A.minFac ^ 2 ≤ p * p := by rw [sq]; exact Nat.mul_le_mul h1 h1
    omega
  · intro h
    by_contra hc
    have hc : A.minFac ^ 2 ≤ C := by omega
    have hq := Nat.minFac_prime (show A ≠ 1 by omega)
    have hq2000 : A.minFac < 2000 := by nlinarith
    exact h _ (P_complete hq2000 hq) (by nlinarith) (Nat.minFac_dvd A)

/-- No `p ≤ T` in the list divides `A`. -/
def chkT (A T : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => cond (Nat.blt T p) true (cond (Nat.beq (A % p) 0) false (chkT A T ps))

theorem chkT_iff (A T : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) →
    (chkT A T L = true ↔ ∀ p ∈ L, p ≤ T → ¬ p ∣ A) := by
  intro L
  induction L with
  | nil => simp [chkT]
  | cons p ps ih =>
    intro hs
    rw [List.pairwise_cons] at hs
    obtain ⟨hlt, hs⟩ := hs
    simp only [chkT, blt_dec, beq_dec]
    by_cases h : T < p
    · simp only [h, decide_true, cond_true, true_iff]
      intro q hq hqT
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; omega
      · have h1 := hlt q hq
        omega
    · simp only [h, decide_false, cond_false, List.forall_mem_cons]
      by_cases hm : A % p = 0
      · simp only [hm, decide_true, cond_true, Bool.false_eq_true, false_iff, not_and]
        intro h1
        exact absurd (Nat.dvd_of_mod_eq_zero hm) (h1 (by omega))
      · simp only [hm, decide_false, cond_false, ih hs]
        constructor
        · intro h2
          exact ⟨fun _ hd => hm (Nat.mod_eq_zero_of_dvd hd), h2⟩
        · intro h2; exact h2.2

theorem lt_minFac_iff (A T : ℕ) (hA : 2 ≤ A) (hT : T < 2000) :
    T < A.minFac ↔ chkT A T P = true := by
  rw [chkT_iff A T P P_pairwise]
  constructor
  · intro h p hp hpT hdvd
    have h1 := Nat.minFac_le_of_dvd (P_two_le p hp) hdvd
    omega
  · intro h
    by_contra hc
    have hc : A.minFac ≤ T := by omega
    have hq := Nat.minFac_prime (show A ≠ 1 by omega)
    exact h _ (P_complete (by omega) hq) hc (Nat.minFac_dvd A)

/-- Fast primality test below `2000^2`. -/
def pr (m : ℕ) : Bool := Nat.ble 2 m && chkB m m P

theorem pr_iff (m : ℕ) (hm : m < 2000 * 2000) : pr m = true ↔ m.Prime := by
  simp only [pr, ble_dec, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, hc⟩
    rw [← lt_minFac_sq_iff m m h2 hm] at hc
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    omega
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rw [← lt_minFac_sq_iff m m hp.two_le hm, hp.minFac_eq]
    have := hp.two_le
    nlinarith

/-- Every `k < 1000` with `2k-3` and `2k+3` prime. -/
def K0 : List ℕ := [4, 5, 7, 8, 10, 13, 17, 20, 22, 25, 28, 32, 35, 38, 43, 50, 52, 53, 55, 67, 77, 80, 85, 88, 97, 98, 113, 115, 118, 127, 130, 133, 137, 140, 155, 157, 167, 175, 178, 185, 188, 193, 218, 223, 230, 232, 253, 272, 280, 283, 287, 295, 298, 302, 305, 308, 322, 325, 328, 340, 365, 368, 377, 412, 413, 428, 430, 440, 442, 472, 475, 487, 490, 497, 508, 518, 533, 545, 547, 550, 553, 560, 563, 592, 595, 610, 613, 617, 640, 643, 647, 650, 652, 662, 682, 685, 713, 715, 718, 725, 728, 742, 743, 745, 748, 773, 778, 802, 805, 808, 812, 830, 833, 848, 872, 875, 878, 890, 893, 932, 935, 937, 938, 952, 955, 988, 995, 998]

theorem K0_check : ∀ k < 1000, decide (k ∈ K0) = (pb (2*k-3) && pb (2*k+3)) := by
  decide +kernel

theorem K0_spec (k : ℕ) (hk : k < 1000) : k ∈ K0 ↔ Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) := by
  rw [← pb_iff, ← pb_iff, ← Bool.and_eq_true, ← K0_check k hk, decide_eq_true_iff]

theorem K0_nodup : K0.Nodup := by decide +kernel

def K0F : Finset ℕ := ⟨(K0 : Multiset ℕ), K0_nodup⟩

def PF : Finset ℕ := ⟨(P : Multiset ℕ), P_nodup⟩

theorem mem_K0F (k : ℕ) : k ∈ K0F ↔ k ∈ K0 := Multiset.mem_coe

theorem mem_PF (k : ℕ) : k ∈ PF ↔ k ∈ P := Multiset.mem_coe

/-- Number of list entries satisfying `f`. -/
def cnt (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | k :: ks => cond (f k) (cnt f ks + 1) (cnt f ks)

theorem card_mk_filter (f : ℕ → Bool) (l : List ℕ) (h : l.Nodup) :
    ((⟨(l : Multiset ℕ), h⟩ : Finset ℕ).filter (fun k => f k = true)).card = cnt f l := by
  rw [Finset.card_def, Finset.filter_val]
  simp only [Multiset.filter_coe, Multiset.coe_card, Bool.decide_eq_true]
  clear h
  induction l with
  | nil => rfl
  | cons k ks ih =>
    rw [List.filter_cons]
    cases hk : f k
    · simp [hk, ih, cnt]
    · simp [hk, ih, cnt]

theorem card_K0F (f : ℕ → Bool) : (K0F.filter (fun k => f k = true)).card = cnt f K0 :=
  card_mk_filter f K0 K0_nodup

theorem card_PF (f : ℕ → Bool) : (PF.filter (fun k => f k = true)).card = cnt f P :=
  card_mk_filter f P P_nodup

theorem two_le_A {n k : ℕ} (h1 : 500 < n) (hk : k < n - 1) : 2 ≤ n * (n - k) - 1 := by
  have : 2 ≤ n - k := by omega
  have : n * 2 ≤ n * (n - k) := Nat.mul_le_mul_left n this
  omega

theorem two_le_B {n k : ℕ} (h1 : 500 < n) : 2 ≤ n * (n + k) - 1 := by
  have : n * 1 ≤ n * (n + k) := Nat.mul_le_mul_left n (by omega)
  omega

theorem B_le {n k : ℕ} (h2 : n ≤ 1000) (hk : k < n - 1) : n * (n + k) ≤ 1000 * 2000 :=
  Nat.mul_le_mul h2 (by omega)

/-- The strong clause of `S`, for one long form. -/
theorem condS_iff {n k X : ℕ} (h2 : n ≤ 1000) (hk : k < n - 1) (hX : 2 ≤ X) :
    n * (n + k) - 1 < 2 * X.minFac ^ 2 ↔ chkB X ((n * (n + k) - 1) / 2) P = true := by
  rw [← lt_minFac_sq_iff X _ hX (by have := B_le h2 hk; omega)]
  omega

def fS (n k : ℕ) : Bool :=
  Nat.blt 0 k && Nat.blt k (n - 1) &&
    chkB (n * (n - k) - 1) ((n * (n + k) - 1) / 2) P && chkB (n * (n + k) - 1) ((n * (n + k) - 1) / 2) P

theorem S_eq (n : ℕ) (h1 : 500 < n) (h2 : n ≤ 1000) :
    ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2) = K0F.filter (fun k => fS n k = true) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico, mem_K0F, fS, blt_dec, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, hp1, hp2, hA, hB⟩
    exact ⟨(K0_spec k (by omega)).mpr ⟨hp1, hp2⟩,
      ⟨⟨⟨by omega, hk2⟩, (condS_iff h2 hk2 (two_le_A h1 hk2)).mp hA⟩,
        (condS_iff h2 hk2 (two_le_B h1)).mp hB⟩⟩
  · rintro ⟨hK, ⟨⟨hk1, hk2⟩, hA⟩, hB⟩
    obtain ⟨hp1, hp2⟩ := (K0_spec k (by omega)).mp hK
    exact ⟨⟨by omega, hk2⟩, hp1, hp2, (condS_iff h2 hk2 (two_le_A h1 hk2)).mpr hA,
      (condS_iff h2 hk2 (two_le_B h1)).mpr hB⟩

/-- Inverse of `p` modulo `n` by the extended Euclidean algorithm (checked separately). -/
def eg (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s0, _ => s0
  | f + 1, r0, r1, s0, s1 =>
    cond (Nat.beq r1 0) s0 (eg n f r1 (r0 % r1) s1 ((s0 + n - (r0 / r1) * s1 % n) % n))

def inv (n p : ℕ) : ℕ := eg n 64 n (p % n) 0 1

/-- The candidate cofactor `q` of `p`. -/
def qv (n p : ℕ) : ℕ := p + (n - inv n p + (n - p % n)) % n

theorem q_eq {n p c : ℕ} (hn : 1 < n) (hpc : p * c % n = 1) (hc : c < n) :
    (-(p : ZMod n)⁻¹ - (p : ZMod n)).val = (n - c + (n - p % n)) % n := by
  have hmul : (p : ZMod n) * (c : ZMod n) = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hpc, Nat.one_mod_eq_one.mpr (by omega)]
  rw [ZMod.inv_eq_of_mul_eq_one n _ _ hmul]
  have e : ((n - c + (n - p % n) : ℕ) : ZMod n) = -(c : ZMod n) - (p : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_sub hc.le, Nat.cast_sub (Nat.mod_lt p (by omega)).le, ZMod.natCast_self,
      ZMod.natCast_mod]
    ring
  rw [← e, ZMod.val_natCast]

/-- Every relevant inverse is correct. -/
def invOK (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => (!(Nat.blt p (2 * n)) || Nat.beq (n % p) 0 ||
      (Nat.beq (p * inv n p % n) 1 && Nat.blt (inv n p) n)) && invOK n ps

theorem invOK_spec (n : ℕ) : ∀ L : List ℕ, invOK n L = true → ∀ p ∈ L, p < 2 * n → n % p ≠ 0 →
    p * inv n p % n = 1 ∧ inv n p < n := by
  intro L
  induction L with
  | nil => intro _ p hp; simp at hp
  | cons a as ih =>
    intro h p hp h1 h2
    simp only [invOK, blt_dec, beq_dec, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at h
    obtain ⟨hcur, hrest⟩ := h
    rcases List.mem_cons.mp hp with hp | hp
    · subst hp
      rcases hcur with (hc | hc) | hc
      · exact absurd h1 hc
      · exact absurd hc h2
      · exact hc
    · exact ih hrest p hp h1 h2

end A187808F

namespace A187808F

/-- The index `k` attached to `p` on the lower side. -/
def kL (n p : ℕ) : ℕ := n - (p * qv n p + 1) / n

def fL (n p : ℕ) : Bool :=
  Nat.blt p (2 * n) && Nat.blt 0 (n % p) && Nat.blt (qv n p) (2 * p) &&
    Nat.beq ((p * qv n p + 1) % n) 0 && Nat.blt 0 (kL n p) && Nat.blt (3 * kL n p) n &&
    pr (2 * kL n p - 3) && pr (2 * kL n p + 3) &&
    chkT (n * (n + kL n p) - 1) (n / 2) P && pr (qv n p)

theorem L_eq (n : ℕ) (h1 : 500 < n) (h2 : n ≤ 1000) (hinv : invOK n P = true) :
    ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := n - (p*q+1)/n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ 3*k < n ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n+k)-1).minFac) =
      PF.filter (fun p => fL n p = true) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, mem_PF]
  by_cases hpn : p < 2 * n ∧ p.Prime ∧ n % p ≠ 0
  · obtain ⟨hp2n, hpp, hnp⟩ := hpn
    obtain ⟨hpc, hc⟩ := invOK_spec n P hinv p (P_complete (by omega) hpp) hp2n hnp
    have hq : (-(p : ZMod n)⁻¹ - (p : ZMod n)).val = (n - inv n p + (n - p % n)) % n :=
      q_eq (by omega) hpc hc
    have hqv : p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val = qv n p := by rw [hq, qv]
    simp only [hqv]
    have hmod := Nat.mod_lt (n - inv n p + (n - p % n)) (show 0 < n by omega)
    have hqlt : qv n p < 3 * n := by unfold qv; omega
    have hkle : n - (p * qv n p + 1) / n ≤ 1000 := le_trans (Nat.sub_le _ _) h2
    simp only [fL, kL, blt_dec, beq_dec, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    rw [pr_iff (2 * (n - (p * qv n p + 1) / n) - 3) (by omega),
      pr_iff (2 * (n - (p * qv n p + 1) / n) + 3) (by omega), pr_iff (qv n p) (by omega)]
    constructor
    · rintro ⟨-, -, hqp, hq2, hdvd, hk0, hk1, hp3, hp3', hmin⟩
      refine ⟨P_complete (by omega) hpp, hp2n, by omega, hq2, Nat.mod_eq_zero_of_dvd hdvd, hk0, hk1,
        hp3, hp3', ?_, hqp⟩
      rw [← lt_minFac_iff _ (n / 2) (two_le_B (k := n - (p * qv n p + 1) / n) h1) (by omega)]
      omega
    · rintro ⟨-, -, -, hq2, hm, hk0, hk1, hp3, hp3', hchk, hqp⟩
      refine ⟨hp2n, hpp, hqp, hq2, Nat.dvd_of_mod_eq_zero hm, hk0, hk1, hp3, hp3', ?_⟩
      rw [← lt_minFac_iff _ (n / 2) (two_le_B (k := n - (p * qv n p + 1) / n) h1) (by omega)] at hchk
      omega
  · constructor
    · rintro ⟨hp2n, hpp, -, -, hdvd, -⟩
      exfalso
      apply hpn
      refine ⟨hp2n, hpp, fun h0 => ?_⟩
      have hpn' : p ∣ n := Nat.dvd_of_mod_eq_zero h0
      have h1' := dvd_trans hpn' hdvd
      have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p _)).mp h1'
      exact hpp.one_lt.ne' (Nat.dvd_one.mp this)
    · rintro ⟨hP, hf⟩
      exfalso
      apply hpn
      simp only [fL, blt_dec, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hf
      exact ⟨hf.1, prime_of_mem_P hP, by have := hf.2.1; omega⟩

def okAt (n : ℕ) : Bool :=
  invOK n P && (Nat.beq (cnt (fL n) P) 0 || Nat.blt (2 * cnt (fL n) P) (cnt (fS n) K0))

def skip (m : ℕ) : Bool :=
  Nat.beq m 641 || Nat.beq m 711 || Nat.beq m 979 || Nat.beq m 507 || Nat.beq m 519 ||
    Nat.beq m 573 || Nat.beq m 861 || Nat.beq m 879

def allOk (lo : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => (skip (lo + j) || okAt (lo + j)) && allOk lo j

theorem allOk_spec (lo : ℕ) : ∀ J, allOk lo J = true → ∀ j < J,
    skip (lo + j) = false → okAt (lo + j) = true := by
  intro J
  induction J with
  | zero => intro _ j hj; omega
  | succ J ih =>
    intro h j hj hs
    simp only [allOk, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hcur, hrest⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact ih hrest j hj hs
    · subst hj
      rcases hcur with h | h
      · rw [hs] at h; exact absurd h Bool.false_ne_true
      · exact h

private def c0 : PLift (allOk 501 20 = true) := ⟨by decide +kernel⟩
private def c1 : PLift (allOk 521 20 = true) := ⟨by decide +kernel⟩
private def c2 : PLift (allOk 541 20 = true) := ⟨by decide +kernel⟩
private def c3 : PLift (allOk 561 20 = true) := ⟨by decide +kernel⟩
private def c4 : PLift (allOk 581 20 = true) := ⟨by decide +kernel⟩
private def c5 : PLift (allOk 601 20 = true) := ⟨by decide +kernel⟩
private def c6 : PLift (allOk 621 20 = true) := ⟨by decide +kernel⟩
private def c7 : PLift (allOk 641 20 = true) := ⟨by decide +kernel⟩
private def c8 : PLift (allOk 661 20 = true) := ⟨by decide +kernel⟩
private def c9 : PLift (allOk 681 20 = true) := ⟨by decide +kernel⟩
private def c10 : PLift (allOk 701 20 = true) := ⟨by decide +kernel⟩
private def c11 : PLift (allOk 721 20 = true) := ⟨by decide +kernel⟩
private def c12 : PLift (allOk 741 20 = true) := ⟨by decide +kernel⟩
private def c13 : PLift (allOk 761 20 = true) := ⟨by decide +kernel⟩
private def c14 : PLift (allOk 781 20 = true) := ⟨by decide +kernel⟩
private def c15 : PLift (allOk 801 20 = true) := ⟨by decide +kernel⟩
private def c16 : PLift (allOk 821 20 = true) := ⟨by decide +kernel⟩
private def c17 : PLift (allOk 841 20 = true) := ⟨by decide +kernel⟩
private def c18 : PLift (allOk 861 20 = true) := ⟨by decide +kernel⟩
private def c19 : PLift (allOk 881 20 = true) := ⟨by decide +kernel⟩
private def c20 : PLift (allOk 901 20 = true) := ⟨by decide +kernel⟩
private def c21 : PLift (allOk 921 20 = true) := ⟨by decide +kernel⟩
private def c22 : PLift (allOk 941 20 = true) := ⟨by decide +kernel⟩
private def c23 : PLift (allOk 961 20 = true) := ⟨by decide +kernel⟩
private def c24 : PLift (allOk 981 20 = true) := ⟨by decide +kernel⟩

theorem okAll (n : ℕ) (h1 : 500 < n) (h2 : n ≤ 1000) (hs : skip n = false) :
    okAt n = true := by
  have key : ∀ i < 25, allOk (501 + 20 * i) 20 = true := by
    intro i hi
    interval_cases i
    · exact c0.down
    · exact c1.down
    · exact c2.down
    · exact c3.down
    · exact c4.down
    · exact c5.down
    · exact c6.down
    · exact c7.down
    · exact c8.down
    · exact c9.down
    · exact c10.down
    · exact c11.down
    · exact c12.down
    · exact c13.down
    · exact c14.down
    · exact c15.down
    · exact c16.down
    · exact c17.down
    · exact c18.down
    · exact c19.down
    · exact c20.down
    · exact c21.down
    · exact c22.down
    · exact c23.down
    · exact c24.down
  have h := allOk_spec (501 + 20 * ((n - 501) / 20)) 20 (key _ (by omega)) ((n - 501) % 20)
    (Nat.mod_lt _ (by norm_num))
  have e : 501 + 20 * ((n - 501) / 20) + (n - 501) % 20 = n := by omega
  rw [e] at h
  exact h hs

end A187808F

open A187808F in
theorem OMA.solution : OMA.R_oeis_a187808_R2_H2_R2_H3_R1.H1 := by
  intro n h1 h2 h3 h4
  have hs : skip n = false := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3 h4
    simp only [skip, beq_dec, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hok := okAll n h1 h2 hs
  simp only [okAt, Bool.and_eq_true, Bool.or_eq_true, beq_dec, blt_dec,
    decide_eq_true_eq] at hok
  obtain ⟨hinv, hcmp⟩ := hok
  show ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := n - (p*q+1)/n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ 3*k < n ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n+k)-1).minFac).Nonempty →
    2 * ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := n - (p*q+1)/n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ 3*k < n ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n+k)-1).minFac).card <
    ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2).card
  rw [L_eq n h1 h2 hinv, S_eq n h1 h2, card_K0F]
  intro hne
  have hpos := Finset.card_pos.mpr hne
  rw [card_PF] at hpos ⊢
  omega
