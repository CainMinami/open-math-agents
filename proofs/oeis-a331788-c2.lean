import OMAStatements.S_oeis_a331788_c2
import Mathlib

open OMA.S_oeis_a331788_c2 PowerSeries

namespace OMA_Proof_oeis_a331788_c2

private lemma digitSum_zero : digitSum 0 = 0 := by
  simp [digitSum]

private lemma digitSum_of_lt_ten {r : ℕ} (hr : r < 10) : digitSum r = r := by
  rcases r with _ | r
  · simp [digitSum]
  · rw [digitSum, Nat.digits_of_lt 10 (r + 1) (Nat.succ_ne_zero r) hr]
    simp

private lemma digitSum_mul_ten_add (q r : ℕ) (hr : r < 10) :
    digitSum (10 * q + r) = digitSum q + r := by
  by_cases hqr : q = 0 ∧ r = 0
  · simp [hqr.1, hqr.2, digitSum]
  · have hne : q ≠ 0 ∨ r ≠ 0 := not_and_or.mp hqr
    unfold digitSum
    rw [Nat.add_comm, Nat.digits_add 10 (by omega) r q hr hne.symm, List.sum_cons, add_comm]

private lemma digitSum_mul_ten_pow_add (s : ℕ) :
    ∀ q d : ℕ, d < 10 ^ s → digitSum (q * 10 ^ s + d) = digitSum q + digitSum d := by
  induction s with
  | zero =>
    intro q d hd
    have : d = 0 := by omega
    subst this
    simp [digitSum_zero]
  | succ s ih =>
    intro q d hd
    have hdiv : d / 10 < 10 ^ s := by
      rw [pow_succ] at hd
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hmod : d % 10 < 10 := Nat.mod_lt d (by omega)
    have heq : q * 10 ^ (s + 1) + d = 10 * (q * 10 ^ s + d / 10) + d % 10 := by
      have := Nat.div_add_mod d 10
      rw [pow_succ]
      linarith
    rw [heq, digitSum_mul_ten_add _ _ hmod, ih q (d / 10) hdiv]
    have hd_eq : d = 10 * (d / 10) + d % 10 := (Nat.div_add_mod d 10).symm
    conv_rhs => rw [hd_eq, digitSum_mul_ten_add _ _ hmod]
    ring

private lemma digitSum_mod_nine (k : ℕ) : digitSum k % 9 = k % 9 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 10
    · rw [digitSum_of_lt_ten hk]
    · have hlt : k / 10 < k := Nat.div_lt_self (by omega) (by omega)
      have heq : k = 10 * (k / 10) + k % 10 := (Nat.div_add_mod k 10).symm
      conv_lhs => rw [heq]
      rw [digitSum_mul_ten_add _ _ (Nat.mod_lt k (by omega))]
      have h1 := ih (k / 10) hlt
      omega

private lemma digitSum_sub_all_nines (r : ℕ) :
    ∀ c : ℕ, c < 10 ^ r → digitSum (10 ^ r - 1 - c) + digitSum c = 9 * r := by
  induction r with
  | zero =>
    intro c hc
    have : c = 0 := by omega
    subst this
    simp [digitSum_zero]
  | succ r ih =>
    intro c hc
    have hq : c / 10 < 10 ^ r := by
      rw [pow_succ] at hc
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hr : c % 10 < 10 := Nat.mod_lt c (by omega)
    have h1 : 10 ^ (r + 1) - 1 - c = 10 * (10 ^ r - 1 - c / 10) + (9 - c % 10) := by
      have hpow : 1 ≤ 10 ^ r := Nat.one_le_pow r 10 (by omega)
      have hdiv := Nat.div_add_mod c 10
      rw [pow_succ]
      omega
    have h2 : digitSum c = digitSum (c / 10) + c % 10 := by
      conv_lhs => rw [← Nat.div_add_mod c 10]
      exact digitSum_mul_ten_add _ _ hr
    rw [h1, digitSum_mul_ten_add _ _ (by omega), h2]
    have hih := ih (c / 10) hq
    omega

private lemma exists_digitSum_eq (s : ℕ) :
    ∀ y : ℕ, y ≤ 9 * s → ∃ d < 10 ^ s, digitSum d = y := by
  induction s with
  | zero =>
    intro y hy
    exact ⟨0, by simp, by simp [digitSum_zero]; omega⟩
  | succ s ih =>
    intro y hy
    let r := min y 9
    have hr : r < 10 := by omega
    have hy' : y - r ≤ 9 * s := by omega
    obtain ⟨q, hq, hqsum⟩ := ih (y - r) hy'
    refine ⟨10 * q + r, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [digitSum_mul_ten_add q r hr, hqsum]; omega

private lemma digitSum_le_of_lt (s : ℕ) :
    ∀ d : ℕ, d < 10 ^ s → digitSum d ≤ 9 * s := by
  intro d hd
  have h := digitSum_sub_all_nines s d hd
  omega

private lemma digitSum_lt_of_lt_sub_one (s : ℕ) :
    ∀ d : ℕ, d < 10 ^ s - 1 → digitSum d < 9 * s := by
  intro d hd
  have hpow : 1 ≤ 10 ^ s := Nat.one_le_pow s 10 (by omega)
  have h := digitSum_sub_all_nines s d (by omega)
  have hpos : 0 < 10 ^ s - 1 - d := by omega
  have hds : 0 < digitSum (10 ^ s - 1 - d) := by
    by_contra h0
    push Not at h0
    have hzero : digitSum (10 ^ s - 1 - d) = 0 := Nat.eq_zero_of_le_zero h0
    unfold digitSum at hzero
    have hne : Nat.digits 10 (10 ^ s - 1 - d) ≠ [] := by
      simp [Nat.digits_eq_nil_iff_eq_zero, hpos.ne']
    have hlast : (Nat.digits 10 (10 ^ s - 1 - d)).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero 10 hpos.ne'
    have hmem := List.getLast_mem hne
    have hle := List.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
    omega
  omega

private lemma digitSum_add_no_carry (v j : ℕ) (h : v % 10 + j < 10) :
    digitSum (v + j) = digitSum v + j := by
  have hv : v = 10 * (v / 10) + v % 10 := (Nat.div_add_mod v 10).symm
  have hvj : v + j = 10 * (v / 10) + (v % 10 + j) := by omega
  rw [hvj, digitSum_mul_ten_add _ _ h]
  conv_rhs => rw [hv, digitSum_mul_ten_add _ _ (Nat.mod_lt v (by omega))]
  ring

private lemma upper_bound (n : ℕ) (hn : 1 ≤ n) :
    let s := (n - 1) / 9
    let t := (n - 1) % 9 + 1
    let g := Nat.gcd t 9
    let M := 10 ^ s * (2 * t - g + 1) - 1
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ k < N + M ∧ n ∣ digitSum k := by
  intro s t g M N
  have ht1 : 1 ≤ t := by omega
  have ht9 : t ≤ 9 := by omega
  have hn_eq : n = 9 * s + t := by omega
  have hg_dvd_t : g ∣ t := Nat.gcd_dvd_left t 9
  have hg_dvd_9 : g ∣ 9 := Nat.gcd_dvd_right t 9
  have hg_dvd_n : g ∣ n := by
    rw [hn_eq]
    exact dvd_add (dvd_mul_of_dvd_left hg_dvd_9 s) hg_dvd_t
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left 9 ht1
  have hg_le_t : g ≤ t := Nat.le_of_dvd ht1 hg_dvd_t
  set B := 10 ^ s
  have hB : 1 ≤ B := Nat.one_le_pow s 10 (by omega)
  by_contra hnone
  push Not at hnone
  let v₀ := if N % B = 0 then N / B else N / B + 1
  have hblock_in : ∀ v : ℕ, v₀ ≤ v → v < v₀ + (2 * t - g) →
      ∀ d < B, N ≤ v * B + d ∧ v * B + d < N + M := by
    intro v hv1 hv2 d hd
    have hN : N = (N / B) * B + N % B := by
      rw [mul_comm]; exact (Nat.div_add_mod N B).symm
    have hM : M = (2 * t - g + 1) * B - 1 := by
      dsimp only [M, B]; ring
    by_cases hr : N % B = 0
    · have hv0 : v₀ = N / B := if_pos hr
      rw [hv0] at hv1 hv2
      have h1 : N / B * B ≤ v * B := Nat.mul_le_mul_right B hv1
      have h2 : (v + 1) * B ≤ (N / B + (2 * t - g)) * B := Nat.mul_le_mul_right B hv2
      have h3 : (N / B + (2 * t - g)) * B + B = (N / B) * B + (2 * t - g + 1) * B := by ring
      have h4 : (v + 1) * B = v * B + B := by ring
      rw [hM, hN]; omega
    · have hv0 : v₀ = N / B + 1 := if_neg hr
      rw [hv0] at hv1 hv2
      have hr1 : 1 ≤ N % B := by omega
      have hrB : N % B < B := Nat.mod_lt N (by omega)
      have h1 : (N / B + 1) * B ≤ v * B := Nat.mul_le_mul_right B hv1
      have h2 : (v + 1) * B ≤ (N / B + 1 + (2 * t - g)) * B := Nat.mul_le_mul_right B hv2
      have h3 : (N / B + 1 + (2 * t - g)) * B = (N / B) * B + (2 * t - g + 1) * B := by ring
      have h4 : (v + 1) * B = v * B + B := by ring
      have h5 : (N / B + 1) * B = (N / B) * B + B := by ring
      rw [hM, hN]; omega
  have hres : ∀ v : ℕ, v₀ ≤ v → v < v₀ + (2 * t - g) →
      1 ≤ digitSum v % n ∧ digitSum v % n < t := by
    intro v hv1 hv2
    by_contra hbad
    push Not at hbad
    have hmod_ge : digitSum v % n = 0 ∨ t ≤ digitSum v % n := by
      by_cases h0 : digitSum v % n = 0
      · exact Or.inl h0
      · exact Or.inr (hbad (by omega))
    rcases hmod_ge with h0 | hge
    · have hmem := hblock_in v hv1 hv2 0 (by omega)
      have hdiv : n ∣ digitSum (v * B + 0) := by
        rw [digitSum_mul_ten_pow_add s v 0 (by omega), digitSum_zero, add_zero]
        exact Nat.dvd_of_mod_eq_zero h0
      exact hnone (v * B + 0) hmem.1 hmem.2 hdiv
    · have hy : n - digitSum v % n ≤ 9 * s := by omega
      obtain ⟨d, hd, hds⟩ := exists_digitSum_eq s (n - digitSum v % n) hy
      have hmem := hblock_in v hv1 hv2 d hd
      have hdiv : n ∣ digitSum (v * B + d) := by
        rw [digitSum_mul_ten_pow_add s v d hd, hds]
        have hlt : digitSum v % n < n := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod (digitSum v) n
        refine ⟨digitSum v / n + 1, ?_⟩
        rw [mul_add, mul_one]
        omega
      exact hnone (v * B + d) hmem.1 hmem.2 hdiv
  have hno_run : ∀ (w L : ℕ), v₀ ≤ w → w + L ≤ v₀ + (2 * t - g) →
      w % 10 + L ≤ 10 → L ≤ t - digitSum w % n := by
    intro w L hw1 hw2 hnoc
    by_contra hgt
    push Not at hgt
    set j := t - digitSum w % n
    have hj_lt : j < L := hgt
    have hw_res := hres w hw1 (by omega)
    have hds : digitSum (w + j) = digitSum w + j :=
      digitSum_add_no_carry w j (by omega)
    have hres_j := hres (w + j) (by omega) (by omega)
    have hmod_j : digitSum (w + j) % n = t % n := by
      rw [hds]
      have h1 : (digitSum w + j) % n = (digitSum w % n + j) % n :=
        (Nat.mod_add_mod (digitSum w) n j).symm
      rw [h1, show digitSum w % n + j = t by omega]
    by_cases hs0 : s = 0
    · have htn : t = n := by omega
      rw [htn, Nat.mod_self] at hmod_j; omega
    · have htn : t < n := by omega
      rw [Nat.mod_eq_of_lt htn] at hmod_j; omega
  by_cases hmul10 : v₀ % 10 + (2 * t - g) ≤ 10
  · have hL := hno_run v₀ (2 * t - g) le_rfl le_rfl hmul10
    have h0 := hres v₀ le_rfl (by omega)
    omega
  · push Not at hmul10
    let w := v₀ + (10 - v₀ % 10)
    have hw_mod : w % 10 = 0 := by omega
    have hw_gt : v₀ < w := by omega
    have hw_lt : w < v₀ + (2 * t - g) := by omega
    have hL1_le : w - v₀ ≤ digitSum (w - 1) % n := by
      have hwm1 : (w - 1) % 10 = 9 := by omega
      have hds : digitSum (w - 1) = digitSum v₀ + (w - 1 - v₀) := by
        have := digitSum_add_no_carry v₀ (w - 1 - v₀) (by omega)
        rwa [Nat.add_sub_cancel' (by omega)] at this
      have hv0_res := hres v₀ le_rfl (by omega)
      have hwm1_res := hres (w - 1) (by omega) (by omega)
      have hrun1 := hno_run v₀ (w - v₀) le_rfl (by omega) (by omega)
      have hmod_eq : digitSum (w - 1) % n = digitSum v₀ % n + (w - 1 - v₀) := by
        rw [hds]
        have hlt : digitSum v₀ % n + (w - 1 - v₀) < n := by omega
        calc (digitSum v₀ + (w - 1 - v₀)) % n
            = (digitSum v₀ % n + (w - 1 - v₀)) % n :=
              (Nat.mod_add_mod (digitSum v₀) n (w - 1 - v₀)).symm
          _ = digitSum v₀ % n + (w - 1 - v₀) := Nat.mod_eq_of_lt hlt
      omega
    have hL2_le : v₀ + (2 * t - g) - w ≤ t - digitSum w % n := by
      by_cases h10 : v₀ + (2 * t - g) - w ≤ 10
      · exact hno_run w (v₀ + (2 * t - g) - w) (by omega) (by omega) (by omega)
      · have hrun10 := hno_run w 10 (by omega) (by omega) (by omega)
        have hw_res := hres w (by omega) (by omega)
        omega
    set a := digitSum w % n
    set b := digitSum (w - 1) % n
    have ha := hres w (by omega) (by omega)
    have hb := hres (w - 1) (by omega) (by omega)
    have hba_ge : t - g ≤ b - a := by omega
    have hba_le : b - a ≤ t - 2 := by omega
    have hmod_g : (digitSum (w - 1) + 1) % g = digitSum w % g := by
      have h1 : digitSum (w - 1) % 9 = (w - 1) % 9 := digitSum_mod_nine (w - 1)
      have h2 : digitSum w % 9 = w % 9 := digitSum_mod_nine w
      have h9 : (digitSum (w - 1) + 1) % 9 = digitSum w % 9 := by
        rw [Nat.add_mod, h1, ← Nat.add_mod, Nat.sub_add_cancel (by omega), h2]
      calc (digitSum (w - 1) + 1) % g
          = ((digitSum (w - 1) + 1) % 9) % g := (Nat.mod_mod_of_dvd _ hg_dvd_9).symm
        _ = (digitSum w % 9) % g := by rw [h9]
        _ = digitSum w % g := Nat.mod_mod_of_dvd _ hg_dvd_9
    have hb_mod : b % g = digitSum (w - 1) % g := Nat.mod_mod_of_dvd _ hg_dvd_n
    have ha_mod : a % g = digitSum w % g := Nat.mod_mod_of_dvd _ hg_dvd_n
    have hba_mod : (b + 1) % g = a % g := by
      rw [Nat.add_mod, hb_mod, ← Nat.add_mod, hmod_g, ha_mod]
    obtain ⟨q, hq⟩ := hg_dvd_t
    have hba_dvd : g ∣ b - a + 1 := by
      have h1 : (b - a + 1) % g = 0 := by
        have hba : a ≤ b := by omega
        have : b + 1 = (b - a + 1) + a := by omega
        have h2 : ((b - a + 1) + a) % g = a % g := by rw [← this, hba_mod]
        have h3 := Nat.add_mod (b - a + 1) a g
        rw [h2] at h3
        have hlt : a % g < g := Nat.mod_lt a hg_pos
        have hlt2 : (b - a + 1) % g < g := Nat.mod_lt _ hg_pos
        by_cases hsum : (b - a + 1) % g + a % g < g
        · rw [Nat.mod_eq_of_lt hsum] at h3; omega
        · have : ((b - a + 1) % g + a % g) % g = (b - a + 1) % g + a % g - g := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at h3; omega
      exact Nat.dvd_of_mod_eq_zero h1
    obtain ⟨m, hm⟩ := hba_dvd
    have hq1 : 1 ≤ q := by
      rcases q with _ | q
      · simp at hq
      · omega
    have hsub : g * (q - 1) = t - g := by
      rw [hq, Nat.mul_sub_left_distrib, mul_one]
    have h1 : g * (q - 1) < g * m := by omega
    have h2 : g * m < g * q := by omega
    have hmq1 : q - 1 < m := Nat.lt_of_mul_lt_mul_left h1
    have hmq2 : m < q := Nat.lt_of_mul_lt_mul_left h2
    omega

private lemma lower_bound (n : ℕ) (hn : 1 ≤ n) :
    let s := (n - 1) / 9
    let t := (n - 1) % 9 + 1
    let g := Nat.gcd t 9
    let M := 10 ^ s * (2 * t - g + 1) - 1
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → k < N + (M - 1) → ¬ (n ∣ digitSum k) := by
  intro s t g M
  have ht1 : 1 ≤ t := by omega
  have ht9 : t ≤ 9 := by omega
  have hn_eq : n = 9 * s + t := by omega
  have hg_dvd_t : g ∣ t := Nat.gcd_dvd_left t 9
  have hg_dvd_9 : g ∣ 9 := Nat.gcd_dvd_right t 9
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left 9 ht1
  have hg_le_t : g ≤ t := Nat.le_of_dvd ht1 hg_dvd_t
  have hg_eq : Nat.gcd n 9 = g := by
    rw [hn_eq, add_comm, Nat.gcd_add_mul_left_left]
  have hex_r : ∃ r : ℕ, s + 2 ≤ r ∧ n ∣ 9 * r + g := by
    have hbez : (g : ℤ) = (n : ℤ) * Nat.gcdA n 9 + (9 : ℤ) * Nat.gcdB n 9 := by
      rw [← hg_eq]; exact Nat.gcd_eq_gcd_ab n 9
    let K : ℤ := (s + 2 : ℤ) + |Nat.gcdB n 9| + 1
    let rZ : ℤ := K * n - Nat.gcdB n 9
    have hrZ_pos : (s + 2 : ℤ) ≤ rZ := by
      have hB : Nat.gcdB n 9 ≤ |Nat.gcdB n 9| := le_abs_self _
      have hK_pos : (0 : ℤ) ≤ K := by positivity
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
      have hKn : K ≤ K * (n : ℤ) := le_mul_of_one_le_right hK_pos hn1
      dsimp only [rZ, K] at hKn ⊢
      linarith
    refine ⟨rZ.toNat, by omega, ?_⟩
    have hr_cast : (rZ.toNat : ℤ) = rZ := Int.toNat_of_nonneg (by omega)
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [hr_cast]
    refine ⟨9 * K + Nat.gcdA n 9, ?_⟩
    dsimp only [rZ]
    linarith
  obtain ⟨r, hr_ge, hr_dvd⟩ := hex_r
  obtain ⟨q, hq⟩ := hr_dvd
  have hB : 1 ≤ 10 ^ s := Nat.one_le_pow s 10 (by omega)
  have hsmall : (t - g + 1) * 10 ^ s - 1 < 10 ^ r := by
    have h1 : t - g + 1 < 10 := by omega
    have h2 : 10 ^ (s + 1) ≤ 10 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ'] at h2
    have : (t - g + 1) * 10 ^ s ≤ 10 * 10 ^ s := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨10 ^ r - ((t - g + 1) * 10 ^ s - 1), fun k hk1 hk2 hdiv => ?_⟩
  by_cases hkr : k < 10 ^ r
  · set c := 10 ^ r - 1 - k
    have hc_lt : c < (t - g + 1) * 10 ^ s - 1 := by omega
    have hk_eq : k = 10 ^ r - 1 - c := by omega
    have hsum := digitSum_sub_all_nines r c (by omega)
    rw [← hk_eq] at hsum
    have hc_ds : digitSum c ≤ n - g - 1 := by
      set u := c / 10 ^ s
      set d := c % 10 ^ s
      have hc_eq : c = u * 10 ^ s + d := by rw [mul_comm]; exact (Nat.div_add_mod c (10 ^ s)).symm
      have hd_lt : d < 10 ^ s := Nat.mod_lt c (by omega)
      have hu_le : u ≤ t - g := by
        have : u * 10 ^ s < (t - g + 1) * 10 ^ s := by omega
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
      have hds_c : digitSum c = u + digitSum d := by
        rw [hc_eq, digitSum_mul_ten_pow_add s u d hd_lt, digitSum_of_lt_ten (by omega)]
      by_cases hu_eq : u = t - g
      · have hd_lt2 : d < 10 ^ s - 1 := by
          rw [hu_eq] at hc_eq
          have : (t - g) * 10 ^ s + 10 ^ s = (t - g + 1) * 10 ^ s := by ring
          omega
        have hdd := digitSum_lt_of_lt_sub_one s d hd_lt2
        omega
      · have hdd := digitSum_le_of_lt s d hd_lt
        omega
    obtain ⟨m, hm⟩ := hdiv
    have hq1 : 1 ≤ q := by
      rcases q with _ | q
      · simp at hq; omega
      · omega
    have hng : g + 1 ≤ n := by
      by_contra h
      have hst : s = 0 ∧ t = g := by omega
      rw [hst.1, hst.2] at hc_lt
      simp at hc_lt
    have hsub : n * (q - 1) = n * q - n := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hnq : n ≤ n * q := Nat.le_mul_of_pos_right n hq1
    have h1 : n * (q - 1) < n * m := by rw [hsub]; omega
    have h2 : n * m < n * q := by omega
    have hm1 : q - 1 < m := Nat.lt_of_mul_lt_mul_left h1
    have hm2 : m < q := Nat.lt_of_mul_lt_mul_left h2
    omega
  · push Not at hkr
    set d := k - 10 ^ r
    have hd_lt : d < t * 10 ^ s - 1 := by
      have hM : M = (2 * t - g + 1) * 10 ^ s - 1 := by dsimp only [M]; ring
      have hadd : (t - g + 1) * 10 ^ s + t * 10 ^ s = (2 * t - g + 1) * 10 ^ s := by
        rw [← Nat.add_mul]; congr 1; omega
      have h1 : 1 ≤ (t - g + 1) * 10 ^ s := Nat.mul_pos (by omega) hB
      have h2 : 1 ≤ t * 10 ^ s := Nat.mul_pos (by omega) hB
      have : ((t - g + 1) * 10 ^ s - 1) + (t * 10 ^ s - 1) = M - 1 := by
        rw [hM]; omega
      omega
    have hd_lt_r : d < 10 ^ r := by
      have h2 : 10 ^ (s + 1) ≤ 10 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ'] at h2
      have : t * 10 ^ s ≤ 10 * 10 ^ s := Nat.mul_le_mul_right _ (by omega)
      omega
    have hk_ds : digitSum k = 1 + digitSum d := by
      have hk_eq : k = 1 * 10 ^ r + d := by omega
      rw [hk_eq, digitSum_mul_ten_pow_add r 1 d hd_lt_r, digitSum_of_lt_ten (by omega)]
    have hd_ds : digitSum d ≤ n - 2 := by
      set u := d / 10 ^ s
      set rem := d % 10 ^ s
      have hd_eq : d = u * 10 ^ s + rem := by rw [mul_comm]; exact (Nat.div_add_mod d (10 ^ s)).symm
      have hrem_lt : rem < 10 ^ s := Nat.mod_lt d (by omega)
      have hu_le : u ≤ t - 1 := by
        have : u * 10 ^ s < t * 10 ^ s := by omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
      have hds_d : digitSum d = u + digitSum rem := by
        rw [hd_eq, digitSum_mul_ten_pow_add s u rem hrem_lt, digitSum_of_lt_ten (by omega)]
      by_cases hu_eq : u = t - 1
      · have hrem_lt2 : rem < 10 ^ s - 1 := by
          rw [hu_eq] at hd_eq
          have : (t - 1) * 10 ^ s + 10 ^ s = t * 10 ^ s := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (10 ^ s) ht1)]
          omega
        have hdd := digitSum_lt_of_lt_sub_one s rem hrem_lt2
        omega
      · have hdd := digitSum_le_of_lt s rem hrem_lt
        omega
    obtain ⟨m, hm⟩ := hdiv
    have hpos : 0 < digitSum k := by omega
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, mul_zero] at hm
      omega
    have hn2 : 2 ≤ n := by
      by_contra h
      have hst : s = 0 ∧ t = 1 := by omega
      rw [hst.1, hst.2] at hd_lt
      simp at hd_lt
    have : n ≤ digitSum k := by
      have hnm : n ≤ n * m := Nat.le_mul_of_pos_right n hm1
      omega
    omega

lemma a_formula (n : ℕ) (hn : 1 ≤ n) :
    a n = 10 ^ ((n - 1) / 9) *
      (2 * ((n - 1) % 9 + 1) - Nat.gcd ((n - 1) % 9 + 1) 9 + 1) - 1 := by
  unfold a
  apply IsLeast.csInf_eq
  refine ⟨upper_bound n hn, fun m hm => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := lower_bound n hn
  obtain ⟨k, hk1, hk2, hdiv⟩ := hm N
  exact hN k hk1 (by omega) hdiv

lemma a_rec (n : ℕ) (hn : 11 ≤ n) :
    (a n : ℤ) = (a (n - 1) : ℤ) + 10 * (a (n - 9) : ℤ) - 10 * (a (n - 10) : ℤ) := by
  have h1 := a_formula n (by omega)
  have h2 := a_formula (n - 1) (by omega)
  have h3 := a_formula (n - 9) (by omega)
  have h4 := a_formula (n - 10) (by omega)
  have hpos : ∀ k : ℕ, 1 ≤ k →
      1 ≤ 10 ^ ((k - 1) / 9) * (2 * ((k - 1) % 9 + 1) - Nat.gcd ((k - 1) % 9 + 1) 9 + 1) := by
    intro k _
    have h10 : 1 ≤ 10 ^ ((k - 1) / 9) := Nat.one_le_pow _ 10 (by omega)
    have hle : Nat.gcd ((k - 1) % 9 + 1) 9 ≤ (k - 1) % 9 + 1 :=
      Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    nlinarith
  have hc : ∀ k : ℕ, 1 ≤ k →
      (a k : ℤ) = (10 : ℤ) ^ ((k - 1) / 9) *
        (2 * (((k - 1) % 9 + 1 : ℕ) : ℤ) - (Nat.gcd ((k - 1) % 9 + 1) 9 : ℤ) + 1) - 1 := by
    intro k hk
    rw [a_formula k hk, Nat.cast_sub (hpos k hk), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
    have hle : Nat.gcd ((k - 1) % 9 + 1) 9 ≤ 2 * ((k - 1) % 9 + 1) := by
      have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left ((k - 1) % 9 + 1) 9)
      omega
    rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hc n (by omega), hc (n - 1) (by omega), hc (n - 9) (by omega), hc (n - 10) (by omega)]
  have hd1 : (n - 1) / 9 = (n - 9 - 1) / 9 + 1 := by omega
  have hm1 : (n - 1) % 9 = (n - 9 - 1) % 9 := by omega
  have hd2 : (n - 1 - 1) / 9 = (n - 10 - 1) / 9 + 1 := by omega
  have hm2 : (n - 1 - 1) % 9 = (n - 10 - 1) % 9 := by omega
  rw [hd1, hm1, hd2, hm2, pow_succ, pow_succ]
  ring

lemma a_gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) * (1 - 10 * X ^ 9)) =
      X * (1 + 2 * X + 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 6 + 2 * X ^ 7 - 6 * X ^ 8) := by
  ext n
  have h1 : (1 - X : ℤ⟦X⟧) * (1 - 10 * X ^ 9) =
      1 - X ^ 1 - C 10 * X ^ 9 + C 10 * X ^ 10 := by
    simp only [map_ofNat]; ring
  have h2 : (X : ℤ⟦X⟧) * (1 + 2 * X + 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 6 + 2 * X ^ 7 - 6 * X ^ 8) =
      X ^ 1 + C 2 * X ^ 2 + C 4 * X ^ 4 + C 2 * X ^ 5 + C 4 * X ^ 7 + C 2 * X ^ 8 - C 6 * X ^ 9 := by
    simp only [map_ofNat]; ring
  rw [h1, h2]
  have hmul : ∀ (f : ℤ⟦X⟧) (c : ℤ) (k : ℕ), f * (C c * X ^ k) = C c * (f * X ^ k) := by
    intro f c k; ring
  have hpow : ∀ (f : ℤ⟦X⟧) (m k : ℕ), coeff m (f * X ^ k) = if k ≤ m then coeff (m - k) f else 0 := by
    intro f m k
    by_cases hkm : k ≤ m
    · rw [if_pos hkm]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hkm
      rw [Nat.add_sub_cancel, coeff_mul_X_pow]
    · rw [if_neg hkm, coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeff_X_pow, if_neg (by omega), mul_zero]
  simp only [mul_add, mul_sub, mul_one, hmul, map_add, map_sub, coeff_C_mul, hpow, coeff_C,
    coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · simp
  · simp [a_formula 1 (by omega)]
  · simp [a_formula 1 (by omega), a_formula 2 (by omega)]
  · simp [a_formula 2 (by omega), a_formula 3 (by omega)]
  · simp [a_formula 3 (by omega), a_formula 4 (by omega)]
  · simp [a_formula 4 (by omega), a_formula 5 (by omega)]
  · simp [a_formula 5 (by omega), a_formula 6 (by omega)]
  · simp [a_formula 6 (by omega), a_formula 7 (by omega)]
  · simp [a_formula 7 (by omega), a_formula 8 (by omega)]
  · simp [a_formula 8 (by omega), a_formula 9 (by omega)]
  · simp [a_formula 1 (by omega), a_formula 9 (by omega), a_formula 10 (by omega)]
  · have hrec := a_rec (n + 11) (by omega)
    have hsub1 : n + 11 - 1 = n + 10 := by omega
    have hsub9 : n + 11 - 9 = n + 2 := by omega
    have hsub10 : n + 11 - 10 = n + 1 := by omega
    rw [hsub1, hsub9, hsub10] at hrec
    simp only [coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
      show 1 ≤ n + 11 by omega, show 2 ≤ n + 11 by omega, show 4 ≤ n + 11 by omega,
      show 5 ≤ n + 11 by omega, show 7 ≤ n + 11 by omega, show 8 ≤ n + 11 by omega,
      show 9 ≤ n + 11 by omega, show 10 ≤ n + 11 by omega,
      show ¬ n + 10 = 0 by omega, show ¬ n + 2 = 0 by omega, show ¬ n + 1 = 0 by omega,
      show ¬ n + 11 = 1 by omega, show ¬ n + 11 - 2 = 0 by omega, show ¬ n + 11 - 4 = 0 by omega,
      show ¬ n + 11 - 5 = 0 by omega, show ¬ n + 11 - 7 = 0 by omega,
      show ¬ n + 11 - 8 = 0 by omega, show ¬ n + 11 - 9 = 0 by omega,
      hsub1, hsub9, hsub10]
    linarith

end OMA_Proof_oeis_a331788_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a331788_c2.main :=
  ⟨OMA_Proof_oeis_a331788_c2.a_formula,
   OMA_Proof_oeis_a331788_c2.a_gf,
   OMA_Proof_oeis_a331788_c2.a_rec⟩
