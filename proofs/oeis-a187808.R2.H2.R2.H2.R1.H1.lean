import OMAReductions.R_oeis_a187808_R2_H2_R2_H2_R1
import Mathlib

/-!
Finite range `500 < n ≤ 1000`. The counts are computed in the kernel.

* `pb` is trial-division primality, proved equal to `Nat.Prime` via `Nat.minFac`.
* `K0` lists every `k < 1000` with `2k-3` and `2k+3` prime (checked against `pb`).
* `chk A C P` tests the primes `p ∈ P` (all primes below 1500, sorted) with `p*p ≤ C`;
  it is equivalent to `C < A.minFac ^ 2` whenever `2 ≤ A` and `C < 1500^2`.
-/

namespace A187808K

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

/-- Boolean primality test. -/
def pb (m : ℕ) : Bool := decide (2 ≤ m) && (mf m == m)

theorem pb_iff (m : ℕ) : pb m = true ↔ m.Prime := by
  rw [Nat.prime_def_minFac, pb, mf_eq]; simp

/-- All primes below 1500. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499]

theorem P_pairwise : P.Pairwise (· < ·) := by decide +kernel

theorem P_two_le : ∀ p ∈ P, 2 ≤ p := by decide +kernel

theorem P_check : ∀ q < 1500, pb q = true → q ∈ P := by decide +kernel

theorem P_complete {q : ℕ} (hq : q < 1500) (hp : q.Prime) : q ∈ P :=
  P_check q hq ((pb_iff q).mpr hp)

/-- No `p` in the list with `p * p ≤ C` divides `A`; stops at the first `p` with `C < p * p`. -/
def chk (A C : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if C < p * p then true else (A % p != 0 && chk A C ps)

theorem chk_iff (A C : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) →
    (chk A C L = true ↔ ∀ p ∈ L, p * p ≤ C → ¬ p ∣ A) := by
  intro L
  induction L with
  | nil => simp [chk]
  | cons p ps ih =>
    intro hs
    rw [List.pairwise_cons] at hs
    obtain ⟨hlt, hs⟩ := hs
    simp only [chk]
    split_ifs with h
    · simp only [true_iff]
      intro q hq hqC
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; omega
      · have h1 := hlt q hq
        have : p * p < q * q := by nlinarith
        omega
    · rw [Bool.and_eq_true, ih hs, List.forall_mem_cons]
      simp only [bne_iff_ne, ne_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun _ hd => h1 (Nat.mod_eq_zero_of_dvd hd), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun hm => h1 (by omega) (Nat.dvd_of_mod_eq_zero hm), h2⟩

theorem lt_minFac_sq_iff (A C : ℕ) (hA : 2 ≤ A) (hC : C < 1500 * 1500) :
    C < A.minFac ^ 2 ↔ chk A C P = true := by
  rw [chk_iff A C P P_pairwise]
  constructor
  · intro h p hp hpC hdvd
    have h1 := Nat.minFac_le_of_dvd (P_two_le p hp) hdvd
    have : A.minFac ^ 2 ≤ p * p := by rw [sq]; exact Nat.mul_le_mul h1 h1
    omega
  · intro h
    by_contra hc
    have hc : A.minFac ^ 2 ≤ C := by omega
    have hq := Nat.minFac_prime (show A ≠ 1 by omega)
    have hq1500 : A.minFac < 1500 := by nlinarith
    exact h _ (P_complete hq1500 hq) (by nlinarith) (Nat.minFac_dvd A)

/-- Every `k < 1000` with `2k-3` and `2k+3` prime. -/
def K0 : List ℕ := [4, 5, 7, 8, 10, 13, 17, 20, 22, 25, 28, 32, 35, 38, 43, 50, 52, 53, 55, 67, 77, 80, 85, 88, 97, 98, 113, 115, 118, 127, 130, 133, 137, 140, 155, 157, 167, 175, 178, 185, 188, 193, 218, 223, 230, 232, 253, 272, 280, 283, 287, 295, 298, 302, 305, 308, 322, 325, 328, 340, 365, 368, 377, 412, 413, 428, 430, 440, 442, 472, 475, 487, 490, 497, 508, 518, 533, 545, 547, 550, 553, 560, 563, 592, 595, 610, 613, 617, 640, 643, 647, 650, 652, 662, 682, 685, 713, 715, 718, 725, 728, 742, 743, 745, 748, 773, 778, 802, 805, 808, 812, 830, 833, 848, 872, 875, 878, 890, 893, 932, 935, 937, 938, 952, 955, 988, 995, 998]

theorem K0_check : ∀ k < 1000, decide (k ∈ K0) = (pb (2*k-3) && pb (2*k+3)) := by
  decide +kernel

theorem K0_spec (k : ℕ) (hk : k < 1000) : k ∈ K0 ↔ Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) := by
  rw [← pb_iff, ← pb_iff, ← Bool.and_eq_true, ← K0_check k hk, decide_eq_true_iff]

theorem K0_nodup : K0.Nodup := by decide +kernel

/-- `K0` as a finset. -/
def K0F : Finset ℕ := ⟨(K0 : Multiset ℕ), K0_nodup⟩

theorem mem_K0F (k : ℕ) : k ∈ K0F ↔ k ∈ K0 := Multiset.mem_coe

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
    n * (n + k) - 1 < 2 * X.minFac ^ 2 ↔ chk X ((n * (n + k) - 1) / 2) P = true := by
  rw [← lt_minFac_sq_iff X _ hX (by have := B_le h2 hk; omega)]
  omega

/-- The clause of `M`, for one long form. -/
theorem condM_iff {n X : ℕ} (h2 : n ≤ 1000) (hX : 2 ≤ X) :
    Nat.sqrt (2 * n + 3) < X.minFac ↔ chk X (2 * n + 3) P = true := by
  rw [Nat.sqrt_lt', lt_minFac_sq_iff X _ hX (by omega)]

def fS (n k : ℕ) : Bool :=
  decide (1 ≤ k) && decide (k < n - 1) &&
    chk (n * (n - k) - 1) ((n * (n + k) - 1) / 2) P && chk (n * (n + k) - 1) ((n * (n + k) - 1) / 2) P

def fM (n k : ℕ) : Bool :=
  decide (1 ≤ k) && decide (k < n - 1) &&
    chk (n * (n - k) - 1) (2 * n + 3) P && chk (n * (n + k) - 1) (2 * n + 3) P

theorem S_eq (n : ℕ) (h1 : 500 < n) (h2 : n ≤ 1000) :
    ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2) = K0F.filter (fun k => fS n k = true) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico, mem_K0F, fS, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, hp1, hp2, hA, hB⟩
    exact ⟨(K0_spec k (by omega)).mpr ⟨hp1, hp2⟩,
      ⟨⟨⟨hk1, hk2⟩, (condS_iff h2 hk2 (two_le_A h1 hk2)).mp hA⟩,
        (condS_iff h2 hk2 (two_le_B h1)).mp hB⟩⟩
  · rintro ⟨hK, ⟨⟨hk1, hk2⟩, hA⟩, hB⟩
    obtain ⟨hp1, hp2⟩ := (K0_spec k (by omega)).mp hK
    exact ⟨⟨hk1, hk2⟩, hp1, hp2, (condS_iff h2 hk2 (two_le_A h1 hk2)).mpr hA,
      (condS_iff h2 hk2 (two_le_B h1)).mpr hB⟩

end A187808K

namespace A187808K

theorem M_eq (n : ℕ) (h1 : 500 < n) (h2 : n ≤ 1000) :
    ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      Nat.sqrt (2*n+3) < (n*(n-k)-1).minFac ∧ Nat.sqrt (2*n+3) < (n*(n+k)-1).minFac) =
      K0F.filter (fun k => fM n k = true) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico, mem_K0F, fM, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, hp1, hp2, hA, hB⟩
    exact ⟨(K0_spec k (by omega)).mpr ⟨hp1, hp2⟩,
      ⟨⟨⟨hk1, hk2⟩, (condM_iff h2 (two_le_A h1 hk2)).mp hA⟩,
        (condM_iff h2 (two_le_B h1)).mp hB⟩⟩
  · rintro ⟨hK, ⟨⟨hk1, hk2⟩, hA⟩, hB⟩
    obtain ⟨hp1, hp2⟩ := (K0_spec k (by omega)).mp hK
    exact ⟨⟨hk1, hk2⟩, hp1, hp2, (condM_iff h2 (two_le_A h1 hk2)).mpr hA,
      (condM_iff h2 (two_le_B h1)).mpr hB⟩

def okAt (n : ℕ) : Bool :=
  decide ((K0F.filter (fun k => fM n k = true)).card ≤
    32 * (K0F.filter (fun k => fS n k = true)).card)

def allOk (lo : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => (lo + j == 641 || lo + j == 711 || lo + j == 979 || okAt (lo + j)) && allOk lo j

theorem allOk_spec (lo : ℕ) : ∀ J, allOk lo J = true → ∀ j < J,
    lo + j ≠ 641 → lo + j ≠ 711 → lo + j ≠ 979 → okAt (lo + j) = true := by
  intro J
  induction J with
  | zero => intro _ j hj; omega
  | succ J ih =>
    intro h j hj a b c
    simp only [allOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hcur, hrest⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact ih hrest j hj a b c
    · subst hj
      rcases hcur with ((h | h) | h) | h
      · exact absurd h a
      · exact absurd h b
      · exact absurd h c
      · exact h

private def c0 : PLift (allOk 501 10 = true) := ⟨by decide +kernel⟩
private def c1 : PLift (allOk 511 10 = true) := ⟨by decide +kernel⟩
private def c2 : PLift (allOk 521 10 = true) := ⟨by decide +kernel⟩
private def c3 : PLift (allOk 531 10 = true) := ⟨by decide +kernel⟩
private def c4 : PLift (allOk 541 10 = true) := ⟨by decide +kernel⟩
private def c5 : PLift (allOk 551 10 = true) := ⟨by decide +kernel⟩
private def c6 : PLift (allOk 561 10 = true) := ⟨by decide +kernel⟩
private def c7 : PLift (allOk 571 10 = true) := ⟨by decide +kernel⟩
private def c8 : PLift (allOk 581 10 = true) := ⟨by decide +kernel⟩
private def c9 : PLift (allOk 591 10 = true) := ⟨by decide +kernel⟩
private def c10 : PLift (allOk 601 10 = true) := ⟨by decide +kernel⟩
private def c11 : PLift (allOk 611 10 = true) := ⟨by decide +kernel⟩
private def c12 : PLift (allOk 621 10 = true) := ⟨by decide +kernel⟩
private def c13 : PLift (allOk 631 10 = true) := ⟨by decide +kernel⟩
private def c14 : PLift (allOk 641 10 = true) := ⟨by decide +kernel⟩
private def c15 : PLift (allOk 651 10 = true) := ⟨by decide +kernel⟩
private def c16 : PLift (allOk 661 10 = true) := ⟨by decide +kernel⟩
private def c17 : PLift (allOk 671 10 = true) := ⟨by decide +kernel⟩
private def c18 : PLift (allOk 681 10 = true) := ⟨by decide +kernel⟩
private def c19 : PLift (allOk 691 10 = true) := ⟨by decide +kernel⟩
private def c20 : PLift (allOk 701 10 = true) := ⟨by decide +kernel⟩
private def c21 : PLift (allOk 711 10 = true) := ⟨by decide +kernel⟩
private def c22 : PLift (allOk 721 10 = true) := ⟨by decide +kernel⟩
private def c23 : PLift (allOk 731 10 = true) := ⟨by decide +kernel⟩
private def c24 : PLift (allOk 741 10 = true) := ⟨by decide +kernel⟩
private def c25 : PLift (allOk 751 10 = true) := ⟨by decide +kernel⟩
private def c26 : PLift (allOk 761 10 = true) := ⟨by decide +kernel⟩
private def c27 : PLift (allOk 771 10 = true) := ⟨by decide +kernel⟩
private def c28 : PLift (allOk 781 10 = true) := ⟨by decide +kernel⟩
private def c29 : PLift (allOk 791 10 = true) := ⟨by decide +kernel⟩
private def c30 : PLift (allOk 801 10 = true) := ⟨by decide +kernel⟩
private def c31 : PLift (allOk 811 10 = true) := ⟨by decide +kernel⟩
private def c32 : PLift (allOk 821 10 = true) := ⟨by decide +kernel⟩
private def c33 : PLift (allOk 831 10 = true) := ⟨by decide +kernel⟩
private def c34 : PLift (allOk 841 10 = true) := ⟨by decide +kernel⟩
private def c35 : PLift (allOk 851 10 = true) := ⟨by decide +kernel⟩
private def c36 : PLift (allOk 861 10 = true) := ⟨by decide +kernel⟩
private def c37 : PLift (allOk 871 10 = true) := ⟨by decide +kernel⟩
private def c38 : PLift (allOk 881 10 = true) := ⟨by decide +kernel⟩
private def c39 : PLift (allOk 891 10 = true) := ⟨by decide +kernel⟩
private def c40 : PLift (allOk 901 10 = true) := ⟨by decide +kernel⟩
private def c41 : PLift (allOk 911 10 = true) := ⟨by decide +kernel⟩
private def c42 : PLift (allOk 921 10 = true) := ⟨by decide +kernel⟩
private def c43 : PLift (allOk 931 10 = true) := ⟨by decide +kernel⟩
private def c44 : PLift (allOk 941 10 = true) := ⟨by decide +kernel⟩
private def c45 : PLift (allOk 951 10 = true) := ⟨by decide +kernel⟩
private def c46 : PLift (allOk 961 10 = true) := ⟨by decide +kernel⟩
private def c47 : PLift (allOk 971 10 = true) := ⟨by decide +kernel⟩
private def c48 : PLift (allOk 981 10 = true) := ⟨by decide +kernel⟩
private def c49 : PLift (allOk 991 10 = true) := ⟨by decide +kernel⟩

theorem okAll (n : ℕ) (h1 : 500 < n) (h2 : n ≤ 1000) (a : n ≠ 641) (b : n ≠ 711)
    (c : n ≠ 979) : okAt n = true := by
  have key : ∀ i < 50, allOk (501 + 10 * i) 10 = true := by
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
    · exact c25.down
    · exact c26.down
    · exact c27.down
    · exact c28.down
    · exact c29.down
    · exact c30.down
    · exact c31.down
    · exact c32.down
    · exact c33.down
    · exact c34.down
    · exact c35.down
    · exact c36.down
    · exact c37.down
    · exact c38.down
    · exact c39.down
    · exact c40.down
    · exact c41.down
    · exact c42.down
    · exact c43.down
    · exact c44.down
    · exact c45.down
    · exact c46.down
    · exact c47.down
    · exact c48.down
    · exact c49.down
  have h := allOk_spec (501 + 10 * ((n - 501) / 10)) 10 (key _ (by omega)) ((n - 501) % 10)
    (Nat.mod_lt _ (by norm_num))
  have e : 501 + 10 * ((n - 501) / 10) + (n - 501) % 10 = n := by omega
  rw [e] at h
  exact h a b c

end A187808K

open A187808K in
theorem OMA.solution : OMA.R_oeis_a187808_R2_H2_R2_H2_R1.H1 := by
  intro n h1 h2 h3
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
  obtain ⟨a, b, c⟩ := h3
  dsimp only
  rw [S_eq n h1 h2, M_eq n h1 h2]
  exact of_decide_eq_true (okAll n h1 h2 a b c)
