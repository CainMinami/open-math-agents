import OMAReductions.R_oeis_a007770_R2
import Mathlib

/-!
Proof of `oeis-a007770.R2.H1`: for every `d ≥ 10` and `k` with `|2k - 57d| ≤ 28`,
`10^d ≤ 1000 * d^2 * #{n < 10^d : sumSqDigits n = k}`.

Method:
1. For `10 ≤ d ≤ 150`, we prove the exact generating-function identity
   `stepPoly^[d] 1 = ∑ k ∈ range (81 * d + 1), M d k * (2^512)^k`
   (no carry occurs since `M d k ≤ 10^d < 2^512` for `d ≤ 150`), and verify all rows by `decide +kernel`.
2. For `d > 150`, exact Fourier inversion on `[-π, π]` writes
   `M d k / 10^d = (1 / 2π) ∫_{-π}^{π} Re(psi t ^ d * exp (i (57/2 * d - k) t)) dt`.
   We establish `‖phi t‖ ≤ exp (-200 t^2)` on `[0, 0.03]` and `‖phi t‖ ≤ 0.936` on `[0.03, π]`
   using six explicit sub-intervals (four small-angle cubic sine bounds, the nine-term odd Dirichlet
   kernel on `[0.22, π - 0.22]`, and five odd pairs on `[π - 0.22, π]`). On `[-T, T]` with
   `T = 0.16 / √d`, a rectangle lower bound on `[-0.037 / √d, 0.037 / √d]` beats the cubic Taylor
   error, the mid-tail `[T, 0.03]`, and the outer tail `[0.03, π]` via elementary FTC.
-/

namespace OMA.P_oeis_a007770_R2_H1

open OMA.S_oeis_a007770 OMA.R_oeis_a007770_R2
open Finset Complex Real MeasureTheory

/-! ### Part 1: Digit recurrence and exact generating function -/

private def M (d k : ℕ) : ℕ :=
  ((Finset.range (10 ^ d)).filter (fun n => sumSqDigits n = k)).card

private lemma sumSqDigits_zero : sumSqDigits 0 = 0 := by
  simp [sumSqDigits]

private lemma sumSqDigits_ten_mul_add (q r : ℕ) (hr : r < 10) :
    sumSqDigits (10 * q + r) = r ^ 2 + sumSqDigits q := by
  rcases Nat.eq_zero_or_pos (10 * q + r) with h0 | hpos
  · have hq : q = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hq; subst hr0; simp [sumSqDigits]
  · rw [sumSqDigits, Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) hpos]
    have hmod : (10 * q + r) % 10 = r := by omega
    have hdiv : (10 * q + r) / 10 = q := by omega
    rw [hmod, hdiv]
    simp [sumSqDigits]

private lemma M_zero (k : ℕ) : M 0 k = if k = 0 then 1 else 0 := by
  unfold M
  by_cases h : k = 0
  · subst h
    simp only [pow_zero, Finset.range_one, if_true, Finset.filter_singleton, sumSqDigits_zero,
      Finset.card_singleton]
  · have h' : ¬ (0 = k) := Ne.symm h
    simp [sumSqDigits_zero, h, h']

private lemma M_le_pow (d k : ℕ) : M d k ≤ 10 ^ d := by
  unfold M
  calc ((Finset.range (10 ^ d)).filter _).card
      ≤ (Finset.range (10 ^ d)).card := Finset.card_filter_le _ _
    _ = 10 ^ d := Finset.card_range _

private lemma sumSqDigits_lt_of_lt_pow : ∀ d n : ℕ, n < 10 ^ d → sumSqDigits n ≤ 81 * d
  | 0, n, hn => by
    have h0 : n = 0 := by simpa using hn
    subst h0; simp [sumSqDigits]
  | d + 1, n, hn => by
    have hq : n / 10 < 10 ^ d := by
      have : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ]; ring
      omega
    have hr : n % 10 < 10 := Nat.mod_lt n (by decide)
    have hdecomp : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
    rw [← hdecomp, sumSqDigits_ten_mul_add _ _ hr]
    have ih := sumSqDigits_lt_of_lt_pow d (n / 10) hq
    have hr2 : (n % 10) ^ 2 ≤ 81 := by
      calc (n % 10) ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 81 := by norm_num
    omega

private lemma M_eq_zero_of_gt {d k : ℕ} (hk : 81 * d < k) : M d k = 0 := by
  unfold M
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn heq
  have hle := sumSqDigits_lt_of_lt_pow d n (Finset.mem_range.mp hn)
  omega

private lemma M_succ (d k : ℕ) :
    M (d + 1) k = ∑ r ∈ Finset.range 10, if r ^ 2 ≤ k then M d (k - r ^ 2) else 0 := by
  unfold M
  have hbij :
      ((Finset.range (10 ^ (d + 1))).filter (fun n => sumSqDigits n = k)).card =
      ((Finset.range 10 ×ˢ Finset.range (10 ^ d)).filter
        (fun p : ℕ × ℕ => p.1 ^ 2 + sumSqDigits p.2 = k)).card := by
    refine Finset.card_bij (fun n _ => (n % 10, n / 10)) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter] at hn ⊢
      have hlt : n < 10 ^ (d + 1) := Finset.mem_range.mp hn.1
      have hpow : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ]; ring
      have hr : n % 10 < 10 := Nat.mod_lt n (by decide)
      have hq : n / 10 < 10 ^ d := by omega
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr, Finset.mem_range.mpr hq⟩, ?_⟩
      have hdec : 10 * (n / 10) + n % 10 = n := Nat.div_add_mod n 10
      rw [← sumSqDigits_ten_mul_add (n / 10) (n % 10) hr, hdec, hn.2]
    · intro a _ b _ hab
      have h1 : a % 10 = b % 10 := congrArg Prod.fst hab
      have h2 : a / 10 = b / 10 := congrArg Prod.snd hab
      omega
    · intro ⟨r, q⟩ hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨10 * q + r, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        have hpow : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ]; ring
        refine ⟨by omega, ?_⟩
        rw [sumSqDigits_ten_mul_add q r hp.1.1, hp.2]
      · ext <;> simp <;> omega
  rw [hbij]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hle
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  · refine Finset.sum_eq_zero fun q _ => ?_
    dsimp only
    rw [if_neg]
    omega

private lemma sum_M_mul_pow {R : Type*} [CommSemiring R] (z : R) :
    ∀ d : ℕ, ∑ k ∈ Finset.range (81 * d + 1), (M d k : R) * z ^ k =
      (∑ r ∈ Finset.range 10, z ^ (r ^ 2)) ^ d
  | 0 => by
    simp [M_zero]
  | d + 1 => by
    rw [pow_succ, ← sum_M_mul_pow z d]
    rw [Finset.sum_mul]
    have hswap :
        ∑ k ∈ Finset.range (81 * d + 1), (M d k : R) * z ^ k *
          ∑ r ∈ Finset.range 10, z ^ (r ^ 2) =
        ∑ r ∈ Finset.range 10, ∑ k ∈ Finset.range (81 * d + 1),
          (M d k : R) * z ^ (k + r ^ 2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]; ring
    rw [hswap]
    have hstep :
        ∑ k ∈ Finset.range (81 * (d + 1) + 1), (M (d + 1) k : R) * z ^ k =
        ∑ r ∈ Finset.range 10, ∑ k ∈ Finset.range (81 * (d + 1) + 1),
          ((if r ^ 2 ≤ k then M d (k - r ^ 2) else 0 : ℕ) : R) * z ^ k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [M_succ, Nat.cast_sum, Finset.sum_mul]
    rw [hstep]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr9 : r ≤ 9 := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hr2 : r ^ 2 ≤ 81 := by
      calc r ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left hr9 2
        _ = 81 := by norm_num
    have hsub : (Finset.range (81 * d + 1)).image (· + r ^ 2) ⊆
        Finset.range (81 * (d + 1) + 1) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk ⊢; omega
    have hzero : ∀ m ∈ Finset.range (81 * (d + 1) + 1),
        m ∉ (Finset.range (81 * d + 1)).image (· + r ^ 2) →
        ((if r ^ 2 ≤ m then M d (m - r ^ 2) else 0 : ℕ) : R) * z ^ m = 0 := by
      intro m _ hnot
      split_ifs with hle
      · have hgt : 81 * d < m - r ^ 2 := by
          by_contra h
          apply hnot
          exact Finset.mem_image.mpr ⟨m - r ^ 2, Finset.mem_range.mpr (by omega), by omega⟩
        rw [M_eq_zero_of_gt hgt]; simp
      · simp
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hle : r ^ 2 ≤ k + r ^ 2 := Nat.le_add_left _ _
    simp [hle]

/-! ### Part 2: Small cases 10 ≤ d ≤ 150 via exact GMP Nat-packed generating function -/

private def stepPoly (x : Nat) : Nat :=
  x + (x <<< 512) + (x <<< 2048) + (x <<< 4608) + (x <<< 8192) +
  (x <<< 12800) + (x <<< 18432) + (x <<< 25088) + (x <<< 32768) + (x <<< 41472)

private def mask512 : Nat := (1 <<< 512) - 1

private def checkRowGo (d pow10 hi : Nat) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | k, shifted, fuel + 1 =>
    if k > hi then true
    else
      let v := shifted &&& mask512
      if pow10 ≤ 1000 * d * d * v then checkRowGo d pow10 hi (k + 1) (shifted >>> 512) fuel
      else false

private def checkRow (d pow10 poly : Nat) : Bool :=
  let lo := (57 * d - 27) / 2
  let hi := (57 * d + 28) / 2
  checkRowGo d pow10 hi lo (poly >>> (512 * lo)) 35

private def checkAll (d pow10 poly : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    let poly' := stepPoly poly
    let pow10' := 10 * pow10
    let d' := d + 1
    if d' < 10 then checkAll d' pow10' poly' fuel
    else if checkRow d' pow10' poly' then checkAll d' pow10' poly' fuel
    else false

set_option maxHeartbeats 0 in
private theorem checkAll_150 : checkAll 0 1 1 150 = true := by decide +kernel

private lemma stepPoly_eq_mul (x : ℕ) :
    stepPoly x = x * ∑ r ∈ Finset.range 10, (2 ^ 512 : ℕ) ^ (r ^ 2) := by
  unfold stepPoly
  simp only [Nat.shiftLeft_eq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  simp only [← pow_mul]
  ring

private lemma stepPoly_iter (d : ℕ) :
    stepPoly^[d] 1 = ∑ k ∈ Finset.range (81 * d + 1), M d k * (2 ^ 512) ^ k := by
  induction d with
  | zero => simp [M_zero]
  | succ d ih =>
    have h1 := sum_M_mul_pow (R := ℕ) (2 ^ 512) d
    have h2 := sum_M_mul_pow (R := ℕ) (2 ^ 512) (d + 1)
    simp only [Nat.cast_id] at h1 h2
    rw [Function.iterate_succ_apply', ih, stepPoly_eq_mul, h1, h2]
    exact (pow_succ _ d).symm

private lemma coeff_extract {N B : ℕ} (hB : 0 < B) (a : ℕ → ℕ)
    (ha : ∀ i < N, a i < B) (k : ℕ) (hk : k < N) :
    (∑ i ∈ Finset.range N, a i * B ^ i) / B ^ k % B = a k := by
  have hsplit : ∑ i ∈ Finset.range N, a i * B ^ i =
      (∑ i ∈ Finset.range k, a i * B ^ i) + a k * B ^ k +
      (∑ i ∈ Finset.Ico (k + 1) N, a i * B ^ i) := by
    have h1 : Finset.range N = Finset.range (k + 1) ∪ Finset.Ico (k + 1) N := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) N) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
    rw [h1, Finset.sum_union hd1, Finset.sum_range_succ]
  have hlo : ∑ i ∈ Finset.range k, a i * B ^ i < B ^ k := by
    clear hsplit
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : m < N := by omega
      have h1 : a m ≤ B - 1 := Nat.le_sub_one_of_lt (ha m hm)
      have h2 := ih (by omega)
      have h3 : (B - 1) * B ^ m + B ^ m = B ^ (m + 1) := by
        rw [pow_succ']
        have := Nat.sub_add_cancel hB
        calc (B - 1) * B ^ m + B ^ m = (B - 1 + 1) * B ^ m := by ring
          _ = B * B ^ m := by rw [this]
      have h4 : a m * B ^ m ≤ (B - 1) * B ^ m := Nat.mul_le_mul_right _ h1
      omega
  have hhi_dvd : B ^ (k + 1) ∣ ∑ i ∈ Finset.Ico (k + 1) N, a i * B ^ i := by
    refine Finset.dvd_sum fun i hi => ?_
    have hik : k + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    exact dvd_mul_of_dvd_right (pow_dvd_pow B hik) (a i)
  obtain ⟨Q, hQ⟩ := hhi_dvd
  rw [hsplit, hQ, pow_succ]
  have hBk : 0 < B ^ k := pow_pos hB k
  have hrew : (∑ i ∈ Finset.range k, a i * B ^ i) + a k * B ^ k + B ^ k * B * Q =
      (∑ i ∈ Finset.range k, a i * B ^ i) + (a k + B * Q) * B ^ k := by ring
  rw [hrew, Nat.add_mul_div_right _ _ hBk, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha k hk)]

private lemma checkRowGo_sound {d pow10 hi : ℕ} :
    ∀ fuel k shifted, checkRowGo d pow10 hi k shifted fuel = true →
      ∀ j, k ≤ j → j ≤ hi → j - k < fuel →
        pow10 ≤ 1000 * d * d * ((shifted >>> (512 * (j - k))) &&& mask512)
  | 0, _, _, _, _, _, _, hlt => by omega
  | fuel + 1, k, shifted, hchk, j, hkj, hjhi, hlt => by
    unfold checkRowGo at hchk
    have hkhi : ¬ (k > hi) := by omega
    rw [if_neg hkhi] at hchk
    dsimp only at hchk
    split_ifs at hchk with hok
    by_cases hjk : j = k
    · subst hjk
      simpa using hok
    · have hih := checkRowGo_sound fuel (k + 1) (shifted >>> 512) hchk j (by omega) hjhi (by omega)
      have hsh : (shifted >>> 512) >>> (512 * (j - (k + 1))) = shifted >>> (512 * (j - k)) := by
        rw [← Nat.shiftRight_add]
        congr 1; omega
      rwa [hsh] at hih

private lemma checkAll_sound :
    ∀ fuel d, checkAll d (10 ^ d) (stepPoly^[d] 1) fuel = true →
      ∀ d', d < d' → d' ≤ d + fuel → 10 ≤ d' →
        checkRow d' (10 ^ d') (stepPoly^[d'] 1) = true
  | 0, _, _, _, h1, h2, _ => by omega
  | fuel + 1, d, hchk, d', h1, h2, h10 => by
    unfold checkAll at hchk
    dsimp only at hchk
    have hp10 : 10 * 10 ^ d = 10 ^ (d + 1) := by rw [pow_succ']
    have hsp : stepPoly (stepPoly^[d] 1) = stepPoly^[d + 1] 1 :=
      (Function.iterate_succ_apply' _ _ _).symm
    rw [hp10, hsp] at hchk
    split_ifs at hchk with hlt hrow
    · exact checkAll_sound fuel (d + 1) hchk d' (by omega) (by omega) h10
    · by_cases heq : d' = d + 1
      · subst heq; exact hrow
      · exact checkAll_sound fuel (d + 1) hchk d' (by omega) (by omega) h10

private lemma ten_pow_150_lt_two_pow_512 : (10 : ℕ) ^ 150 < 2 ^ 512 := by
  calc (10 : ℕ) ^ 150 = (10 ^ 3) ^ 50 := by rw [← pow_mul]
    _ < (2 ^ 10) ^ 50 := Nat.pow_lt_pow_left (by decide) (by decide)
    _ = 2 ^ 500 := by rw [← pow_mul]
    _ < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)

private lemma small_cases (d k : ℕ) (hd10 : 10 ≤ d) (hd150 : d ≤ 150)
    (hl : 57 * d ≤ 2 * k + 28) (hr : 2 * k ≤ 57 * d + 28) :
    10 ^ d ≤ 1000 * d ^ 2 * M d k := by
  have hrow : checkRow d (10 ^ d) (stepPoly^[d] 1) = true :=
    checkAll_sound 150 0 checkAll_150 d (by omega) (by omega) hd10
  unfold checkRow at hrow
  dsimp only at hrow
  set lo := (57 * d - 27) / 2
  set hi := (57 * d + 28) / 2
  have hlo : lo ≤ k := by omega
  have hhi : k ≤ hi := by omega
  have hdiff : k - lo < 35 := by omega
  have hok := checkRowGo_sound 35 lo (stepPoly^[d] 1 >>> (512 * lo)) hrow k hlo hhi hdiff
  have hsh : ((stepPoly^[d] 1) >>> (512 * lo)) >>> (512 * (k - lo)) =
      (stepPoly^[d] 1) >>> (512 * k) := by
    rw [← Nat.shiftRight_add]
    congr 1; omega
  rw [hsh] at hok
  have hand : ((stepPoly^[d] 1) >>> (512 * k)) &&& mask512 =
      (stepPoly^[d] 1) / (2 ^ 512) ^ k % 2 ^ 512 := by
    rw [mask512, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, ← pow_mul]
  rw [hand, stepPoly_iter] at hok
  have hlt512 : ∀ i < 81 * d + 1, M d i < 2 ^ 512 := fun i _ =>
    lt_of_le_of_lt (le_trans (M_le_pow d i) (Nat.pow_le_pow_right (by decide) hd150))
      ten_pow_150_lt_two_pow_512
  have hk_lt : k < 81 * d + 1 := by omega
  rw [coeff_extract (by positivity : 0 < 2 ^ 512) (M d) hlt512 k hk_lt] at hok
  have : 1000 * d * d = 1000 * d ^ 2 := by ring
  rwa [this] at hok

/-! ### Part 3: Characteristic function and exact Fourier inversion -/

private noncomputable def phi (t : ℝ) : ℂ :=
  (1 / 10 : ℂ) * ∑ r ∈ Finset.range 10, Complex.exp (Complex.I * ((r ^ 2 : ℕ) : ℂ) * (t : ℂ))

private noncomputable def psi (t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((57 / 2 : ℝ) : ℂ) * (t : ℂ))) * phi t

private lemma continuous_phi : Continuous phi := by
  unfold phi; fun_prop

private lemma continuous_psi : Continuous psi := by
  unfold psi
  exact (Continuous.cexp (by fun_prop)).mul continuous_phi

private lemma norm_psi (t : ℝ) : ‖psi t‖ = ‖phi t‖ := by
  unfold psi
  rw [norm_mul]
  have h1 : -(Complex.I * ((57 / 2 : ℝ) : ℂ) * (t : ℂ)) = ((-(57 / 2 * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma phi_neg (t : ℝ) : phi (-t) = starRingEnd ℂ (phi t) := by
  unfold phi
  simp only [map_mul, map_div₀, map_one, map_ofNat, map_sum, ← Complex.exp_conj]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private lemma norm_phi_neg (t : ℝ) : ‖phi (-t)‖ = ‖phi t‖ := by
  rw [phi_neg, Complex.norm_conj]

private lemma integral_exp_int (m : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, if_true,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · rw [if_neg hm]
    set c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun t => Complex.exp (c * (t : ℂ)) / c
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (c * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using h1.const_mul c
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h2.cexp
      have h4 := h3.div_const c
      simpa [F, mul_div_cancel_right₀ _ hc] using h4
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume (-Real.pi) Real.pi :=
      (Continuous.cexp (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have heq : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : c * (Real.pi : ℂ) = c * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c, Complex.ofReal_neg]; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, heq]

private lemma fourier_inversion (d k : ℕ) (hk : k ≤ 81 * d) :
    ((M d k : ℝ) / (10 : ℝ) ^ d) * (2 * Real.pi) =
      ∫ t in (-Real.pi)..Real.pi,
        (psi t ^ d * Complex.exp (Complex.I * (((57 / 2 : ℝ) * (d : ℝ) - (k : ℝ) : ℝ) : ℂ) * (t : ℂ))).re := by
  have hgen : ∀ t : ℝ,
      ∑ j ∈ Finset.range (81 * d + 1),
        (M d j : ℂ) * Complex.exp (Complex.I * ((j : ℤ) - (k : ℤ) : ℂ) * (t : ℂ)) =
      ((10 : ℂ) ^ d) * (psi t ^ d *
        Complex.exp (Complex.I * (((57 / 2 : ℝ) * (d : ℝ) - (k : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
    intro t
    have hz := sum_M_mul_pow (Complex.exp (Complex.I * (t : ℂ))) d
    have hmul := congrArg (· * Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ)))) hz
    rw [Finset.sum_mul] at hmul
    have hlhs :
        ∑ j ∈ Finset.range (81 * d + 1),
          (M d j : ℂ) * Complex.exp (Complex.I * ((j : ℤ) - (k : ℤ) : ℂ) * (t : ℂ)) =
        ∑ j ∈ Finset.range (81 * d + 1),
          (M d j : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ^ j *
            Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.exp_nat_mul, mul_assoc (M d j : ℂ), ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hlhs, hmul]
    have hphi10 : ∑ r ∈ Finset.range 10, Complex.exp (Complex.I * (t : ℂ)) ^ (r ^ 2) =
        (10 : ℂ) * phi t := by
      unfold phi
      rw [← mul_assoc, mul_one_div_cancel (by norm_num : (10 : ℂ) ≠ 0), one_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hphi10, mul_pow]
    have hpsi_eq : phi t = Complex.exp (Complex.I * ((57 / 2 : ℝ) : ℂ) * (t : ℂ)) * psi t := by
      unfold psi
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [hpsi_eq, mul_pow, ← Complex.exp_nat_mul]
    have hexp_comb :
        Complex.exp ((d : ℂ) * (Complex.I * ((57 / 2 : ℝ) : ℂ) * (t : ℂ))) *
          Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (((57 / 2 : ℝ) * (d : ℝ) - (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (10 : ℂ) ^ d * (Complex.exp ((d : ℂ) * (Complex.I * ((57 / 2 : ℝ) : ℂ) * (t : ℂ))) * psi t ^ d) *
          Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ)))
        = (10 : ℂ) ^ d * (psi t ^ d *
            (Complex.exp ((d : ℂ) * (Complex.I * ((57 / 2 : ℝ) : ℂ) * (t : ℂ))) *
              Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))))) := by ring
      _ = (10 : ℂ) ^ d * (psi t ^ d *
            Complex.exp (Complex.I * (((57 / 2 : ℝ) * (d : ℝ) - (k : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
          rw [hexp_comb]
  have hint_c :
      ∫ t in (-Real.pi)..Real.pi,
        ∑ j ∈ Finset.range (81 * d + 1),
          (M d j : ℂ) * Complex.exp (Complex.I * ((j : ℤ) - (k : ℤ) : ℂ) * (t : ℂ)) =
      (M d k : ℂ) * (2 * Real.pi : ℂ) := by
    rw [intervalIntegral.integral_finset_sum]
    · have hterm : ∀ j ∈ Finset.range (81 * d + 1),
          ∫ t in (-Real.pi)..Real.pi,
            (M d j : ℂ) * Complex.exp (Complex.I * ((j : ℤ) - (k : ℤ) : ℂ) * (t : ℂ)) =
          if j = k then (M d k : ℂ) * (2 * Real.pi : ℂ) else 0 := by
        intro j _
        rw [intervalIntegral.integral_const_mul]
        have heq : (fun t : ℝ => Complex.exp (Complex.I * ((j : ℤ) - (k : ℤ) : ℂ) * (t : ℂ))) =
            (fun t : ℝ => Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
          funext t; push_cast; rfl
        rw [heq, integral_exp_int ((j : ℤ) - (k : ℤ))]
        split_ifs with h1 h2 h2
        · subst h2; rfl
        · omega
        · omega
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr (by omega))]
    · intro j _
      exact (continuous_const.mul (Continuous.cexp (by fun_prop))).intervalIntegrable _ _
  have hgen_int :
      (M d k : ℂ) * (2 * Real.pi : ℂ) =
      (10 : ℂ) ^ d * ∫ t in (-Real.pi)..Real.pi,
        psi t ^ d * Complex.exp (Complex.I * (((57 / 2 : ℝ) * (d : ℝ) - (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← hint_c]
    have hcongr : (fun t : ℝ => ∑ j ∈ Finset.range (81 * d + 1),
        (M d j : ℂ) * Complex.exp (Complex.I * ((j : ℤ) - (k : ℤ) : ℂ) * (t : ℂ))) =
        (fun t : ℝ => (10 : ℂ) ^ d * (psi t ^ d *
          Complex.exp (Complex.I * (((57 / 2 : ℝ) * (d : ℝ) - (k : ℝ) : ℝ) : ℂ) * (t : ℂ)))) :=
      funext hgen
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hdiv :
      (((M d k : ℝ) / (10 : ℝ) ^ d * (2 * Real.pi) : ℝ) : ℂ) =
      ∫ t in (-Real.pi)..Real.pi,
        psi t ^ d * Complex.exp (Complex.I * (((57 / 2 : ℝ) * (d : ℝ) - (k : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
    have h10 : ((10 : ℂ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
    apply mul_left_cancel₀ h10
    rw [← hgen_int]
    push_cast
    field_simp
  have hre := congrArg Complex.re hdiv
  rw [Complex.ofReal_re] at hre
  rw [hre]
  have hint_g : IntervalIntegrable
      (fun t : ℝ => psi t ^ d *
        Complex.exp (Complex.I * (((57 / 2 : ℝ) * (d : ℝ) - (k : ℝ) : ℝ) : ℂ) * (t : ℂ)))
      volume (-Real.pi) Real.pi :=
    ((continuous_psi.pow d).mul (Continuous.cexp (by fun_prop))).intervalIntegrable _ _
  exact (Complex.reCLM.intervalIntegral_comp_comm hint_g).symm

/-! ### Part 4: Elementary calculus inequalities -/

private lemma hasDerivAt_eq {f : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (heq : f' = g') : HasDerivAt f g' x :=
  heq ▸ h

private lemma cos_ge_quad {u : ℝ} (hu : 0 ≤ u) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  let g : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_cos.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_cos.sub (by fun_prop)).differentiableOn
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd : HasDerivAt g (x - Real.sin x) x := by
        have h1 : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
        have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) (-x) x :=
          hasDerivAt_eq ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))
            (by norm_num)
        exact hasDerivAt_eq (h1.sub h2) (by ring)
      rw [hd.deriv]
      linarith [Real.sin_le hx0]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, hg0] at hle
  linarith

private lemma sin_ge_cubic {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (by fun_prop)).continuousOn
    · exact (Real.differentiable_sin.sub (by fun_prop)).differentiableOn
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd : HasDerivAt g (Real.cos x - (1 - x ^ 2 / 2)) x := by
        have h1 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
        have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6) (1 - x ^ 2 / 2) x :=
          hasDerivAt_eq ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
            (by norm_num; ring)
        exact h1.sub h2
      rw [hd.deriv]
      linarith [cos_ge_quad hx0]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, hg0] at hle
  linarith

private lemma cos_le_quartic {u : ℝ} (hu : 0 ≤ u) : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  let g : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((by fun_prop : Continuous fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24).sub
        Real.continuous_cos).continuousOn
    · exact ((by fun_prop : Differentiable ℝ fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24).sub
        Real.differentiable_cos).differentiableOn
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd : HasDerivAt g (Real.sin x - (x - x ^ 3 / 6)) x := by
        have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24) (-x + x ^ 3 / 6) x :=
          hasDerivAt_eq
            (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
              ((hasDerivAt_pow 4 x).div_const 24))
            (by norm_num; ring)
        have h2 : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
        exact hasDerivAt_eq (h1.sub h2) (by ring)
      rw [hd.deriv]
      linarith [sin_ge_cubic hx0]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, hg0] at hle
  linarith

private lemma exp_I_taylor {u : ℝ} (hu : |u| ≤ 2) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) - ((u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      |u| ^ 3 / 4 := by
  have hre : (Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) - ((u ^ 2 / 2 : ℝ) : ℂ))).re =
      Real.cos u - (1 - u ^ 2 / 2) := by
    rw [show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring]
    rw [Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.exp_ofReal_mul_I_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]
    ring
  have him : (Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) - ((u ^ 2 / 2 : ℝ) : ℂ))).im =
      Real.sin u - u := by
    rw [show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring]
    rw [Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.exp_ofReal_mul_I_im,
      Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  have h1 : |Real.cos u - (1 - u ^ 2 / 2)| ≤ |u| ^ 4 / 24 := by
    have ha0 : 0 ≤ |u| := abs_nonneg u
    have hcos : Real.cos u = Real.cos |u| := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    rw [hcos, hsq, abs_le]
    constructor
    · linarith [cos_ge_quad ha0, pow_nonneg ha0 4]
    · linarith [cos_le_quartic ha0]
  have h2 : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h, abs_le]
      constructor
      · linarith [sin_ge_cubic h]
      · linarith [Real.sin_le h, pow_nonneg h 3]
    · have hneg : 0 ≤ -u := by linarith
      rw [abs_of_neg h, abs_le]
      have hs1 := sin_ge_cubic hneg
      have hs2 := Real.sin_le hneg
      rw [Real.sin_neg] at hs1 hs2
      constructor
      · linarith [pow_nonneg hneg 3]
      · linarith
  have h4 : |u| ^ 4 / 24 ≤ |u| ^ 3 / 12 := by
    have h0 : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
    have : |u| ^ 4 = |u| ^ 3 * |u| := by ring
    rw [this]; nlinarith
  calc ‖Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) - ((u ^ 2 / 2 : ℝ) : ℂ))‖
      ≤ |(Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) - ((u ^ 2 / 2 : ℝ) : ℂ))).re| +
        |(Complex.exp (Complex.I * (u : ℂ)) - (1 + Complex.I * (u : ℂ) - ((u ^ 2 / 2 : ℝ) : ℂ))).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.cos u - (1 - u ^ 2 / 2)| + |Real.sin u - u| := by rw [hre, him]
    _ ≤ |u| ^ 4 / 24 + |u| ^ 3 / 6 := add_le_add h1 h2
    _ ≤ |u| ^ 3 / 4 := by linarith

private lemma exp_neg_sub_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · let g : ℝ → ℝ := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((by fun_prop : Continuous fun t : ℝ => 1 - t + t ^ 2 / 2).sub
          (Real.continuous_exp.comp continuous_neg)).continuousOn
      · exact ((by fun_prop : Differentiable ℝ fun t : ℝ => 1 - t + t ^ 2 / 2).sub
          (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
      · intro t ht
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hd : HasDerivAt g (Real.exp (-t) - (1 - t)) t := by
          have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t :=
            hasDerivAt_eq
              (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
                ((hasDerivAt_pow 2 t).div_const 2))
              (by norm_num)
          have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
            simpa using (hasDerivAt_neg t).exp
          exact hasDerivAt_eq (h1.sub h2) (by ring)
        rw [hd.deriv]
        linarith [Real.add_one_le_exp (-t)]
    have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [g, hg0] at hle
    linarith

private lemma pow_sub_pow_norm_le {a b : ℂ} {M : ℝ} (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ∀ d : ℕ, ‖a ^ d - b ^ d‖ ≤ (d : ℝ) * ‖a - b‖ * M ^ (d - 1)
  | 0 => by simp
  | 1 => by simp
  | d + 2 => by
    have hrew : a ^ (d + 2) - b ^ (d + 2) = (a - b) * a ^ (d + 1) + b * (a ^ (d + 1) - b ^ (d + 1)) := by ring
    rw [hrew]
    have ih := pow_sub_pow_norm_le hM ha hb (d + 1)
    have h1 : ‖(a - b) * a ^ (d + 1)‖ ≤ ‖a - b‖ * M ^ (d + 1) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha (d + 1)) (norm_nonneg _)
    have h2 : ‖b * (a ^ (d + 1) - b ^ (d + 1))‖ ≤ M * (((d + 1 : ℕ) : ℝ) * ‖a - b‖ * M ^ d) := by
      rw [norm_mul]
      exact mul_le_mul hb ih (norm_nonneg _) hM
    calc ‖(a - b) * a ^ (d + 1) + b * (a ^ (d + 1) - b ^ (d + 1))‖
        ≤ ‖(a - b) * a ^ (d + 1)‖ + ‖b * (a ^ (d + 1) - b ^ (d + 1))‖ := norm_add_le _ _
      _ ≤ ‖a - b‖ * M ^ (d + 1) + M * (((d + 1 : ℕ) : ℝ) * ‖a - b‖ * M ^ d) := add_le_add h1 h2
      _ = ((d + 2 : ℕ) : ℝ) * ‖a - b‖ * M ^ (d + 1) := by
          rw [show M ^ (d + 1) = M * M ^ d by rw [pow_succ']]
          push_cast; ring

/-! ### Part 5: Exact norm-square identity and decay bounds on phi -/

private lemma sum_sq_expand (f : ℕ → ℝ) :
    ∀ n : ℕ, (∑ r ∈ Finset.range n, f r) ^ 2 =
      ∑ r ∈ Finset.range n, f r ^ 2 +
      2 * ∑ r ∈ Finset.range n, ∑ s ∈ Finset.Ico (r + 1) n, f r * f s
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, add_sq, sum_sq_expand f n, Finset.sum_range_succ]
    have hico : ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.Ico (r + 1) (n + 1), f r * f s =
        (∑ r ∈ Finset.range n, ∑ s ∈ Finset.Ico (r + 1) n, f r * f s) +
        (∑ r ∈ Finset.range n, f r) * f n := by
      rw [Finset.sum_range_succ, Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      have hterm : ∀ r ∈ Finset.range n,
          ∑ s ∈ Finset.Ico (r + 1) (n + 1), f r * f s =
          (∑ s ∈ Finset.Ico (r + 1) n, f r * f s) + f r * f n := fun r hr => by
        have hle : r + 1 ≤ n := by have := Finset.mem_range.mp hr; omega
        rw [Finset.sum_Ico_succ_top hle]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hico]; ring

private lemma cos_eq_one_sub_two_sin_sq (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  linarith [Real.cos_two_mul' x, Real.cos_sq_add_sin_sq x]

private lemma norm_sq_phi (t : ℝ) :
    ‖phi t‖ ^ 2 = 1 - (1 / 25 : ℝ) *
      ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
        Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
  have h100 : 100 * ‖phi t‖ ^ 2 =
      ‖∑ r ∈ Finset.range 10, Complex.exp (Complex.I * ((r ^ 2 : ℕ) : ℂ) * (t : ℂ))‖ ^ 2 := by
    unfold phi
    rw [norm_mul, mul_pow]
    have : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
    rw [this]; ring
  have hns :
      ‖∑ r ∈ Finset.range 10, Complex.exp (Complex.I * ((r ^ 2 : ℕ) : ℂ) * (t : ℂ))‖ ^ 2 =
      (∑ r ∈ Finset.range 10, Real.cos ((r ^ 2 : ℕ) * t)) ^ 2 +
      (∑ r ∈ Finset.range 10, Real.sin ((r ^ 2 : ℕ) * t)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum]
    have harg : ∀ r : ℕ, Complex.I * ((r ^ 2 : ℕ) : ℂ) * (t : ℂ) =
        ((((r ^ 2 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I := fun r => by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    have hre : ∀ r : ℕ, (Complex.exp (Complex.I * ((r ^ 2 : ℕ) : ℂ) * (t : ℂ))).re =
        Real.cos ((r ^ 2 : ℕ) * t) := fun r => by
      rw [harg r]; exact Complex.exp_ofReal_mul_I_re _
    have him : ∀ r : ℕ, (Complex.exp (Complex.I * ((r ^ 2 : ℕ) : ℂ) * (t : ℂ))).im =
        Real.sin ((r ^ 2 : ℕ) * t) := fun r => by
      rw [harg r]; exact Complex.exp_ofReal_mul_I_im _
    simp only [hre, him]
    simp only [sq]
  have htrig :
      (∑ r ∈ Finset.range 10, Real.cos ((r ^ 2 : ℕ) * t)) ^ 2 +
      (∑ r ∈ Finset.range 10, Real.sin ((r ^ 2 : ℕ) * t)) ^ 2 =
      100 - 4 * ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
        Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
    have hcos_pair : ∀ r s : ℕ, r < s →
        Real.cos ((r ^ 2 : ℕ) * t) * Real.cos ((s ^ 2 : ℕ) * t) +
        Real.sin ((r ^ 2 : ℕ) * t) * Real.sin ((s ^ 2 : ℕ) * t) =
        1 - 2 * Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
      intro r s hrs
      have hsub : ((s ^ 2 : ℕ) : ℝ) * t - ((r ^ 2 : ℕ) : ℝ) * t =
          ((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t := by
        have hle : r ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (le_of_lt hrs) 2
        rw [Nat.cast_sub hle]; ring
      rw [mul_comm (Real.cos _) (Real.cos _), mul_comm (Real.sin _) (Real.sin _),
        ← Real.cos_sub, hsub]
      have h2 : ((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t = 2 * (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) := by ring
      conv_lhs => rw [h2]
      rw [cos_eq_one_sub_two_sin_sq]
    rw [sum_sq_expand _ 10, sum_sq_expand _ 10]
    have hdiag : ∑ r ∈ Finset.range 10, Real.cos ((r ^ 2 : ℕ) * t) ^ 2 +
        ∑ r ∈ Finset.range 10, Real.sin ((r ^ 2 : ℕ) * t) ^ 2 = 10 := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r : ℕ, Real.cos ((r ^ 2 : ℕ) * t) ^ 2 + Real.sin ((r ^ 2 : ℕ) * t) ^ 2 = 1 :=
        fun r => Real.cos_sq_add_sin_sq _
      simp [this]
    have hoff :
        ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
          Real.cos ((r ^ 2 : ℕ) * t) * Real.cos ((s ^ 2 : ℕ) * t) +
        ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
          Real.sin ((r ^ 2 : ℕ) * t) * Real.sin ((s ^ 2 : ℕ) * t) =
        45 - 2 * ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
          Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ r ∈ Finset.range 10,
          ∑ s ∈ Finset.Ico (r + 1) 10, Real.cos ((r ^ 2 : ℕ) * t) * Real.cos ((s ^ 2 : ℕ) * t) +
          ∑ s ∈ Finset.Ico (r + 1) 10, Real.sin ((r ^ 2 : ℕ) * t) * Real.sin ((s ^ 2 : ℕ) * t) =
          ∑ s ∈ Finset.Ico (r + 1) 10, (1 - 2 * Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2) := by
        intro r _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => hcos_pair r s (by have := (Finset.mem_Ico.mp hs).1; omega)
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum]
      have h45 : (∑ r ∈ Finset.range 10, ((Finset.Ico (r + 1) 10).card : ℝ)) = 45 := by
        have hq : (∑ r ∈ Finset.range 10, (Finset.Ico (r + 1) 10).card) = 45 := by decide
        exact_mod_cast hq
      rw [h45]
    linarith
  linarith

private lemma norm_phi_near_zero {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 0.03) :
    ‖phi t‖ ≤ Real.exp (-200 * t ^ 2) := by
  have hsin_pair : ∀ r ∈ Finset.range 10, ∀ s ∈ Finset.Ico (r + 1) 10,
      ((0.75 : ℝ) * (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2)) ^ 2 ≤
      Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
    intro r _ s hs
    have hs10 : s ≤ 9 := by have := (Finset.mem_Ico.mp hs).2; omega
    have hdiff_nat : s ^ 2 - r ^ 2 ≤ 81 := by
      have : s ^ 2 ≤ 81 := by
        calc s ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left hs10 2
          _ = 81 := by norm_num
      omega
    have hdiff : ((s ^ 2 - r ^ 2 : ℕ) : ℝ) ≤ 81 := by exact_mod_cast hdiff_nat
    set u : ℝ := ((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1.22 := by
      have hdiff0 : 0 ≤ ((s ^ 2 - r ^ 2 : ℕ) : ℝ) := by positivity
      dsimp only [u]; nlinarith
    have hcub := sin_ge_cubic hu0
    have hu2 : u ^ 2 ≤ 1.22 ^ 2 := by nlinarith
    have hge : 0.75 * u ≤ u - u ^ 3 / 6 := by
      have h3 : u ^ 3 = u * u ^ 2 := by ring
      rw [h3]; nlinarith
    have hge' : 0.75 * u ≤ Real.sin u := le_trans hge hcub
    have h0 : 0 ≤ 0.75 * u := by positivity
    nlinarith
  have hsum :
      ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
        ((0.75 : ℝ) * (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2)) ^ 2 ≤
      ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
        Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 :=
    Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => hsin_pair r hr s hs
  have hval :
      ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
        ((0.75 : ℝ) * (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2)) ^ 2 =
      (0.75 ^ 2 / 4 * 72105 : ℝ) * t ^ 2 := by
    have hfac : ∀ r s : ℕ,
        ((0.75 : ℝ) * (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2)) ^ 2 =
        (((s ^ 2 - r ^ 2 : ℕ) : ℝ) ^ 2) * (0.75 ^ 2 / 4 * t ^ 2) := fun r s => by ring
    simp_rw [hfac, ← Finset.sum_mul]
    have h72105_nat : ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
        (s ^ 2 - r ^ 2) ^ 2 = 72105 := by decide
    have h72105 : ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
        ((s ^ 2 - r ^ 2 : ℕ) : ℝ) ^ 2 = 72105 := by exact_mod_cast h72105_nat
    rw [h72105]; ring
  rw [hval] at hsum
  have hsq : ‖phi t‖ ^ 2 ≤ Real.exp (-400 * t ^ 2) := by
    rw [norm_sq_phi]
    have h1 : 1 - (1 / 25 : ℝ) * ((0.75 ^ 2 / 4 * 72105 : ℝ) * t ^ 2) ≤ 1 - 400 * t ^ 2 := by
      have : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    have h2 : 1 - 400 * t ^ 2 ≤ Real.exp (-400 * t ^ 2) := by
      linarith [Real.add_one_le_exp (-400 * t ^ 2)]
    linarith
  have hsq2 : ‖phi t‖ ^ 2 ≤ (Real.exp (-200 * t ^ 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hmul : ((2 : ℕ) : ℝ) * (-200 * t ^ 2) = -400 * t ^ 2 := by push_cast; ring
    rw [hmul]
    exact hsq
  nlinarith [norm_nonneg (phi t), Real.exp_pos (-200 * t ^ 2)]

private lemma cubic_mono_on {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1.4) :
    u - u ^ 3 / 6 ≤ v - v ^ 3 / 6 := by
  have hdiff : (v - v ^ 3 / 6) - (u - u ^ 3 / 6) = (v - u) * (1 - (v ^ 2 + v * u + u ^ 2) / 6) := by ring
  have h1 : 0 ≤ v - u := by linarith
  have h2 : v ^ 2 + v * u + u ^ 2 ≤ 3 * 1.4 ^ 2 := by nlinarith
  have h3 : 0 ≤ 1 - (v ^ 2 + v * u + u ^ 2) / 6 := by linarith
  have := mul_nonneg h1 h3
  linarith

private lemma pair_sum_ge_of_small {lo hi : ℝ} {dmax : ℕ} (hlo : 0 ≤ lo)
    {t : ℝ} (ht1 : lo ≤ t) (ht2 : t ≤ hi) (hcap : (dmax : ℝ) * hi / 2 ≤ 1.4) :
    ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
      (if s ^ 2 - r ^ 2 ≤ dmax then
        ((((s ^ 2 - r ^ 2 : ℕ) : ℝ) * lo / 2) - (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * lo / 2) ^ 3 / 6) ^ 2
      else 0) ≤
    ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
      Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
  split_ifs with hd
  · set d : ℝ := ((s ^ 2 - r ^ 2 : ℕ) : ℝ)
    have hd0 : 0 ≤ d := by positivity
    have hdle : d ≤ (dmax : ℝ) := by dsimp only [d]; exact_mod_cast hd
    set u0 : ℝ := d * lo / 2
    have hu0 : 0 ≤ u0 := by positivity
    have huv : u0 ≤ d * t / 2 := by dsimp only [u0]; nlinarith
    have hv : d * t / 2 ≤ 1.4 := by nlinarith
    have h1 := cubic_mono_on hu0 huv hv
    have h2 := sin_ge_cubic (le_trans hu0 huv)
    have hu0_le : u0 ≤ 1.4 := le_trans huv hv
    have hu0_sq : u0 ^ 2 ≤ 1.4 ^ 2 := by nlinarith
    have h3 : 0 ≤ u0 - u0 ^ 3 / 6 := by
      have : u0 ^ 3 = u0 * u0 ^ 2 := by ring
      rw [this]; nlinarith
    have h4 : u0 - u0 ^ 3 / 6 ≤ Real.sin (d * t / 2) := le_trans h1 h2
    nlinarith
  · exact sq_nonneg _

private lemma odd_dirichlet_sum (t : ℝ) :
    4 * Real.sin t * ∑ j ∈ Finset.range 9, Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 =
      18 * Real.sin t - Real.sin (18 * t) := by
  have hterm : ∀ j : ℕ,
      4 * Real.sin t * Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 =
      2 * Real.sin t - (Real.sin (((2 * (j + 1) : ℕ) : ℝ) * t) - Real.sin (((2 * j : ℕ) : ℝ) * t)) := by
    intro j
    have hsq : 2 * Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 =
        1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * t) := by
      have h2 := cos_eq_one_sub_two_sin_sq (((2 * j + 1 : ℕ) : ℝ) * t / 2)
      rw [show 2 * (((2 * j + 1 : ℕ) : ℝ) * t / 2) = ((2 * j + 1 : ℕ) : ℝ) * t by ring] at h2
      linarith
    have hprod : 2 * Real.sin t * Real.cos (((2 * j + 1 : ℕ) : ℝ) * t) =
        Real.sin (((2 * (j + 1) : ℕ) : ℝ) * t) - Real.sin (((2 * j : ℕ) : ℝ) * t) := by
      have h1 := Real.sin_add (((2 * j + 1 : ℕ) : ℝ) * t) t
      have h2 := Real.sin_sub (((2 * j + 1 : ℕ) : ℝ) * t) t
      have ha : ((2 * j + 1 : ℕ) : ℝ) * t + t = ((2 * (j + 1) : ℕ) : ℝ) * t := by push_cast; ring
      have hb : ((2 * j + 1 : ℕ) : ℝ) * t - t = ((2 * j : ℕ) : ℝ) * t := by push_cast; ring
      rw [ha] at h1
      rw [hb] at h2
      linarith
    calc 4 * Real.sin t * Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2
        = 2 * Real.sin t * (2 * Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2) := by ring
      _ = 2 * Real.sin t * (1 - Real.cos (((2 * j + 1 : ℕ) : ℝ) * t)) := by rw [hsq]
      _ = 2 * Real.sin t - 2 * Real.sin t * Real.cos (((2 * j + 1 : ℕ) : ℝ) * t) := by ring
      _ = 2 * Real.sin t - (Real.sin (((2 * (j + 1) : ℕ) : ℝ) * t) - Real.sin (((2 * j : ℕ) : ℝ) * t)) := by
          rw [hprod]
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun j => Real.sin (((2 * j : ℕ) : ℝ) * t)) 9]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero]
  ring_nf

private lemma adj_sum_le_pair_sum (t : ℝ) :
    ∑ j ∈ Finset.range 9, Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 ≤
    ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
      Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
  have h1 : ∑ j ∈ Finset.range 9, Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 ≤
      ∑ r ∈ Finset.range 9, ∑ s ∈ Finset.Ico (r + 1) 10,
        Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr9 : r < 9 := Finset.mem_range.mp hr
    have hmem : r + 1 ∈ Finset.Ico (r + 1) 10 := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hdiff : (r + 1) ^ 2 - r ^ 2 = 2 * r + 1 := by
      have : (r + 1) ^ 2 = r ^ 2 + (2 * r + 1) := by ring
      omega
    calc Real.sin (((2 * r + 1 : ℕ) : ℝ) * t / 2) ^ 2
        = Real.sin ((((r + 1) ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by rw [hdiff]
      _ ≤ ∑ s ∈ Finset.Ico (r + 1) 10, Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 :=
        Finset.single_le_sum (f := fun s => Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2)
          (fun _ _ => sq_nonneg _) hmem
  have h2 : ∑ r ∈ Finset.range 9, ∑ s ∈ Finset.Ico (r + 1) 10,
        Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 =
      ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
        Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
    symm
    rw [Finset.sum_range_succ, Finset.Ico_eq_empty (by decide : ¬ (9 + 1 < 10)),
      Finset.sum_empty, add_zero]
  linarith

private lemma sum_range_eq_list_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, sum_range_eq_list_sum f n]

-- Fast pure-integer certificates for the four small-angle interval sums (instant via `decide` on ℤ!)
private def pairTermZ (dmax : ℕ) (num den : ℤ) (r s : ℕ) : ℤ :=
  if s ^ 2 - r ^ 2 ≤ dmax then
    let d : ℤ := ((s ^ 2 - r ^ 2 : ℕ) : ℤ)
    (24 * den ^ 2 * d * num - (d * num) ^ 3) ^ 2
  else 0

private def pairSumZ (dmax : ℕ) (num den : ℤ) : ℤ :=
  ((List.range 10).map fun r =>
    ((List.range (10 - (r + 1))).map fun k => pairTermZ dmax num den r (r + 1 + k)).sum).sum

private lemma pairSumZ_ge (dmax : ℕ) (num den : ℤ) (hden : (0 : ℝ) < (den : ℝ))
    (hcert : 31 * (48 * den ^ 3) ^ 2 ≤ 10 * pairSumZ dmax num den) :
    (3.1 : ℝ) ≤ ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
      if s ^ 2 - r ^ 2 ≤ dmax then
        ((((s ^ 2 - r ^ 2 : ℕ) : ℝ) * ((num : ℝ) / (den : ℝ)) / 2) -
          (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * ((num : ℝ) / (den : ℝ)) / 2) ^ 3 / 6) ^ 2
      else 0 := by
  have hden_ne : (den : ℝ) ≠ 0 := ne_of_gt hden
  have hterm : ∀ r s : ℕ,
      (if s ^ 2 - r ^ 2 ≤ dmax then
        ((((s ^ 2 - r ^ 2 : ℕ) : ℝ) * ((num : ℝ) / (den : ℝ)) / 2) -
          (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * ((num : ℝ) / (den : ℝ)) / 2) ^ 3 / 6) ^ 2
      else 0) =
      ((pairTermZ dmax num den r s : ℤ) : ℝ) / (48 * (den : ℝ) ^ 3) ^ 2 := by
    intro r s
    unfold pairTermZ
    split_ifs
    · push_cast; field_simp; ring
    · simp
  have hsum : ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
      ((pairTermZ dmax num den r s : ℤ) : ℝ) / (48 * (den : ℝ) ^ 3) ^ 2 =
      ((pairSumZ dmax num den : ℤ) : ℝ) / (48 * (den : ℝ) ^ 3) ^ 2 := by
    have h1 : ∀ r : ℕ, ∑ s ∈ Finset.Ico (r + 1) 10,
        ((pairTermZ dmax num den r s : ℤ) : ℝ) / (48 * (den : ℝ) ^ 3) ^ 2 =
        ((((List.range (10 - (r + 1))).map fun k => pairTermZ dmax num den r (r + 1 + k)).sum : ℤ) : ℝ) /
          (48 * (den : ℝ) ^ 3) ^ 2 := by
      intro r
      rw [← Finset.sum_div, Finset.sum_Ico_eq_sum_range, sum_range_eq_list_sum]
      congr 1
      rw [Int.cast_list_sum, List.map_map]
      rfl
    simp_rw [h1]
    rw [← Finset.sum_div, sum_range_eq_list_sum]
    congr 1
    unfold pairSumZ
    rw [Int.cast_list_sum, List.map_map]
    rfl
  simp_rw [hterm]
  rw [hsum]
  have hreal : (31 : ℝ) * (48 * (den : ℝ) ^ 3) ^ 2 ≤ 10 * ((pairSumZ dmax num den : ℤ) : ℝ) := by
    exact_mod_cast hcert
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma pairSumZ_1 : 31 * (48 * (100 : ℤ) ^ 3) ^ 2 ≤ 10 * pairSumZ 49 3 100 := by decide
private lemma pairSumZ_2 : 31 * (48 * (200 : ℤ) ^ 3) ^ 2 ≤ 10 * pairSumZ 27 11 200 := by decide
private lemma pairSumZ_3 : 31 * (48 * (10 : ℤ) ^ 3) ^ 2 ≤ 10 * pairSumZ 16 1 10 := by decide
private lemma pairSumZ_4 : 31 * (48 * (100 : ℤ) ^ 3) ^ 2 ≤ 10 * pairSumZ 12 17 100 := by decide

private lemma pi_end_sumZ :
    31 * (20000 : ℤ) ^ 2 ≤
      10 * ((List.range 5).map fun (j : ℕ) => (20000 - ((2 * (j : ℤ) + 1) * 11) ^ 2) ^ 2).sum := by
  decide

private lemma norm_phi_outer {t : ℝ} (ht1 : 0.03 ≤ t) (ht2 : t ≤ Real.pi) :
    ‖phi t‖ ≤ 0.936 := by
  have hsum_ge : 3.1 ≤ ∑ r ∈ Finset.range 10, ∑ s ∈ Finset.Ico (r + 1) 10,
      Real.sin (((s ^ 2 - r ^ 2 : ℕ) : ℝ) * t / 2) ^ 2 := by
    by_cases h1 : t ≤ 0.055
    · have h := pair_sum_ge_of_small (lo := ((3 : ℤ) : ℝ) / ((100 : ℤ) : ℝ)) (hi := 0.055) (dmax := 49)
        (by norm_num) (by norm_num; linarith) h1 (by norm_num)
      exact le_trans (pairSumZ_ge 49 3 100 (by norm_num) pairSumZ_1) h
    · push_neg at h1
      by_cases h2 : t ≤ 0.10
      · have h := pair_sum_ge_of_small (lo := ((11 : ℤ) : ℝ) / ((200 : ℤ) : ℝ)) (hi := 0.10) (dmax := 27)
          (by norm_num) (by norm_num; linarith) h2 (by norm_num)
        exact le_trans (pairSumZ_ge 27 11 200 (by norm_num) pairSumZ_2) h
      · push_neg at h2
        by_cases h3 : t ≤ 0.17
        · have h := pair_sum_ge_of_small (lo := ((1 : ℤ) : ℝ) / ((10 : ℤ) : ℝ)) (hi := 0.17) (dmax := 16)
            (by norm_num) (by norm_num; linarith) h3 (by norm_num)
          exact le_trans (pairSumZ_ge 16 1 10 (by norm_num) pairSumZ_3) h
        · push_neg at h3
          by_cases h4 : t ≤ 0.22
          · have h := pair_sum_ge_of_small (lo := ((17 : ℤ) : ℝ) / ((100 : ℤ) : ℝ)) (hi := 0.22) (dmax := 12)
              (by norm_num) (by norm_num; linarith) h4 (by norm_num)
            exact le_trans (pairSumZ_ge 12 17 100 (by norm_num) pairSumZ_4) h
          · push_neg at h4
            by_cases h5 : t ≤ Real.pi - 0.22
            · have hsin_ge : 0.218 ≤ Real.sin t := by
                by_cases hhalf : t ≤ Real.pi / 2
                · have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
                    (by linarith [Real.pi_gt_three] : -(Real.pi / 2) ≤ 0.22) hhalf (le_of_lt h4)
                  have hcub := sin_ge_cubic (by norm_num : (0 : ℝ) ≤ 0.22)
                  linarith
                · push_neg at hhalf
                  have hsym : Real.sin t = Real.sin (Real.pi - t) := (Real.sin_pi_sub t).symm
                  rw [hsym]
                  have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
                    (x := 0.22) (y := Real.pi - t)
                    (by linarith [Real.pi_gt_three])
                    (by linarith) (by linarith)
                  have hcub := sin_ge_cubic (by norm_num : (0 : ℝ) ≤ 0.22)
                  linarith
              have hdir := odd_dirichlet_sum t
              have hsin18 : Real.sin (18 * t) ≤ 1 := Real.sin_le_one _
              have hadj : 3.1 ≤ ∑ j ∈ Finset.range 9, Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 := by
                nlinarith
              exact le_trans hadj (adj_sum_le_pair_sum t)
            · push_neg at h5
              set w : ℝ := Real.pi - t
              have hw0 : 0 ≤ w := by linarith
              have hw1 : w ≤ 0.22 := by linarith
              have hodd : ∀ j : ℕ, Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 =
                  Real.cos (((2 * j + 1 : ℕ) : ℝ) * w / 2) ^ 2 := by
                intro j
                have ha : ((2 * j + 1 : ℕ) : ℝ) * t / 2 =
                    (j : ℝ) * Real.pi + (Real.pi / 2 - ((2 * j + 1 : ℕ) : ℝ) * w / 2) := by
                  simp only [w]; push_cast; ring
                rw [ha]
                have hshift : Real.sin ((j : ℝ) * Real.pi + (Real.pi / 2 - ((2 * j + 1 : ℕ) : ℝ) * w / 2)) =
                    (-1 : ℝ) ^ j * Real.sin (Real.pi / 2 - ((2 * j + 1 : ℕ) : ℝ) * w / 2) := by
                  rw [add_comm]
                  exact Real.sin_add_nat_mul_pi _ j
                rw [hshift, mul_pow, ← pow_mul, mul_comm j 2, pow_mul,
                  show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, Real.sin_pi_div_two_sub]
              have hcos_lb : ∀ j : ℕ, j < 5 →
                  (1 - (((2 * j + 1 : ℕ) : ℝ) * 0.11) ^ 2 / 2) ^ 2 ≤
                  Real.cos (((2 * j + 1 : ℕ) : ℝ) * w / 2) ^ 2 := by
                intro j hj
                set u : ℝ := ((2 * j + 1 : ℕ) : ℝ) * w / 2
                have hu0 : 0 ≤ u := by positivity
                have hu1 : u ≤ ((2 * j + 1 : ℕ) : ℝ) * 0.11 := by
                  dsimp only [u]; nlinarith
                have hge1 := cos_ge_quad hu0
                have hge2 : 1 - (((2 * j + 1 : ℕ) : ℝ) * 0.11) ^ 2 / 2 ≤ 1 - u ^ 2 / 2 := by nlinarith
                have hge3 : 0 ≤ 1 - (((2 * j + 1 : ℕ) : ℝ) * 0.11) ^ 2 / 2 := by
                  have : ((2 * j + 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show 2 * j + 1 ≤ 9 by omega)
                  nlinarith
                have hge4 : 1 - (((2 * j + 1 : ℕ) : ℝ) * 0.11) ^ 2 / 2 ≤ Real.cos u :=
                  le_trans hge2 hge1
                nlinarith
              have h5sum :
                  ∑ j ∈ Finset.range 5, (1 - (((2 * j + 1 : ℕ) : ℝ) * 0.11) ^ 2 / 2) ^ 2 ≤
                  ∑ j ∈ Finset.range 9, Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 := by
                have hsub : Finset.range 5 ⊆ Finset.range 9 := Finset.range_mono (by decide)
                calc ∑ j ∈ Finset.range 5, (1 - (((2 * j + 1 : ℕ) : ℝ) * 0.11) ^ 2 / 2) ^ 2
                    ≤ ∑ j ∈ Finset.range 5, Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 := by
                      refine Finset.sum_le_sum fun j hj => ?_
                      rw [hodd j]
                      exact hcos_lb j (Finset.mem_range.mp hj)
                  _ ≤ ∑ j ∈ Finset.range 9, Real.sin (((2 * j + 1 : ℕ) : ℝ) * t / 2) ^ 2 :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
              have hnum : (3.1 : ℝ) ≤
                  ∑ j ∈ Finset.range 5, (1 - (((2 * j + 1 : ℕ) : ℝ) * 0.11) ^ 2 / 2) ^ 2 := by
                have hterm : ∀ j : ℕ, (1 - (((2 * j + 1 : ℕ) : ℝ) * 0.11) ^ 2 / 2) ^ 2 =
                    (((20000 - ((2 * (j : ℤ) + 1) * 11) ^ 2) ^ 2 : ℤ) : ℝ) / (20000 : ℝ) ^ 2 := by
                  intro j; push_cast; ring
                simp_rw [hterm]
                rw [← Finset.sum_div, sum_range_eq_list_sum]
                have hcast : (((List.range 5).map fun (j : ℕ) =>
                    (((20000 - ((2 * (j : ℤ) + 1) * 11) ^ 2) ^ 2 : ℤ) : ℝ)).sum) =
                    ((((List.range 5).map fun (j : ℕ) =>
                      (20000 - ((2 * (j : ℤ) + 1) * 11) ^ 2) ^ 2).sum : ℤ) : ℝ) := by
                  rw [Int.cast_list_sum, List.map_map]; rfl
                rw [hcast]
                have hreal : (31 : ℝ) * (20000 : ℝ) ^ 2 ≤
                    10 * ((((List.range 5).map fun (j : ℕ) =>
                      (20000 - ((2 * (j : ℤ) + 1) * 11) ^ 2) ^ 2).sum : ℤ) : ℝ) := by
                  exact_mod_cast pi_end_sumZ
                rw [le_div_iff₀ (by positivity)]
                linarith
              exact le_trans (le_trans hnum h5sum) (adj_sum_le_pair_sum t)
  have hsq : ‖phi t‖ ^ 2 ≤ 0.936 ^ 2 := by
    rw [norm_sq_phi]
    linarith
  nlinarith [norm_nonneg (phi t)]

/-! ### Part 6: Local cubic approximation and FTC integral bounds for d > 150 -/

private lemma psi_approx {t : ℝ} (ht : |t| ≤ 0.03) :
    ‖psi t - ((Real.exp (-(360.525 : ℝ) * t ^ 2) : ℝ) : ℂ)‖ ≤ 9000 * |t| ^ 3 := by
  have hpsi_sum : psi t =
      (1 / 10 : ℂ) * ∑ r ∈ Finset.range 10,
        Complex.exp (Complex.I * (((r ^ 2 : ℕ) - (57 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
    unfold psi phi
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hpoly_sum :
      ((1 - (360.525 : ℝ) * t ^ 2 : ℝ) : ℂ) =
      (1 / 10 : ℂ) * ∑ r ∈ Finset.range 10,
        (1 + Complex.I * ((((r ^ 2 : ℕ) - (57 / 2 : ℝ)) * t : ℝ) : ℂ) -
          ((((((r ^ 2 : ℕ) - (57 / 2 : ℝ)) * t) ^ 2 / 2 : ℝ)) : ℂ)) := by
    have h1z : ((List.range 10).map fun (r : ℕ) => (2 * (r : ℤ) ^ 2 - 57 : ℤ)).sum = 0 := by decide
    have h1 : (∑ r ∈ Finset.range 10, (((r ^ 2 : ℕ) : ℝ) - 57 / 2)) = 0 := by
      have ht : ∀ r : ℕ, (((r ^ 2 : ℕ) : ℝ) - 57 / 2) = (((2 * (r : ℤ) ^ 2 - 57 : ℤ) : ℝ) / 2) :=
        fun r => by push_cast; ring
      simp_rw [ht]
      rw [← Finset.sum_div, sum_range_eq_list_sum]
      have hc : (((List.range 10).map fun (r : ℕ) => ((2 * (r : ℤ) ^ 2 - 57 : ℤ) : ℝ)).sum) =
          ((((List.range 10).map fun (r : ℕ) => (2 * (r : ℤ) ^ 2 - 57 : ℤ)).sum : ℤ) : ℝ) := by
        rw [Int.cast_list_sum, List.map_map]; rfl
      rw [hc, h1z]; simp
    have h2z : ((List.range 10).map fun (r : ℕ) => ((2 * (r : ℤ) ^ 2 - 57) ^ 2 : ℤ)).sum = 28842 := by
      decide
    have h2 : (∑ r ∈ Finset.range 10, (((r ^ 2 : ℕ) : ℝ) - 57 / 2) ^ 2) = 7210.5 := by
      have ht : ∀ r : ℕ, (((r ^ 2 : ℕ) : ℝ) - 57 / 2) ^ 2 =
          ((((2 * (r : ℤ) ^ 2 - 57) ^ 2 : ℤ) : ℝ) / 4) := fun r => by push_cast; ring
      simp_rw [ht]
      rw [← Finset.sum_div, sum_range_eq_list_sum]
      have hc : (((List.range 10).map fun (r : ℕ) => (((2 * (r : ℤ) ^ 2 - 57) ^ 2 : ℤ) : ℝ)).sum) =
          ((((List.range 10).map fun (r : ℕ) => ((2 * (r : ℤ) ^ 2 - 57) ^ 2 : ℤ)).sum : ℤ) : ℝ) := by
        rw [Int.cast_list_sum, List.map_map]; rfl
      rw [hc, h2z]; norm_num
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hs1 : (∑ r ∈ Finset.range 10, Complex.I * ((((r ^ 2 : ℕ) - (57 / 2 : ℝ)) * t : ℝ) : ℂ)) = 0 := by
      have : ∀ r : ℕ, Complex.I * ((((r ^ 2 : ℕ) - (57 / 2 : ℝ)) * t : ℝ) : ℂ) =
          (Complex.I * (t : ℂ)) * ((((r ^ 2 : ℕ) - (57 / 2 : ℝ) : ℝ) : ℂ)) := fun r => by push_cast; ring
      simp_rw [this, ← Finset.mul_sum, ← Complex.ofReal_sum, h1]
      simp
    have hs2 : (∑ r ∈ Finset.range 10, ((((((r ^ 2 : ℕ) - (57 / 2 : ℝ)) * t) ^ 2 / 2 : ℝ)) : ℂ)) =
        ((3605.25 * t ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      have : ∀ r : ℕ, ((((r ^ 2 : ℕ) : ℝ) - 57 / 2) * t) ^ 2 / 2 =
          ((((r ^ 2 : ℕ) : ℝ) - 57 / 2) ^ 2) * (t ^ 2 / 2) := fun r => by ring
      simp_rw [this, ← Finset.sum_mul, h2]
      ring
    rw [hs1, hs2]
    push_cast; ring
  have h1 : ‖psi t - ((1 - (360.525 : ℝ) * t ^ 2 : ℝ) : ℂ)‖ ≤ 7000 * |t| ^ 3 := by
    rw [hpsi_sum, hpoly_sum, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
    have h10 : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
    rw [h10]
    have hterm : ∀ r ∈ Finset.range 10,
        ‖Complex.exp (Complex.I * (((r ^ 2 : ℕ) - (57 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) -
          (1 + Complex.I * ((((r ^ 2 : ℕ) - (57 / 2 : ℝ)) * t : ℝ) : ℂ) -
            ((((((r ^ 2 : ℕ) - (57 / 2 : ℝ)) * t) ^ 2 / 2 : ℝ)) : ℂ))‖ ≤
        |(((r ^ 2 : ℕ) : ℝ) - 57 / 2) * t| ^ 3 / 4 := by
      intro r hr
      set u : ℝ := (((r ^ 2 : ℕ) : ℝ) - 57 / 2) * t
      have hr9 : r ≤ 9 := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hv : |((r ^ 2 : ℕ) : ℝ) - 57 / 2| ≤ 52.5 := by
        have h0 : (0 : ℝ) ≤ (r ^ 2 : ℕ) := by positivity
        have h81_nat : r ^ 2 ≤ 81 := by
          calc r ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left hr9 2
            _ = 81 := by norm_num
        have h81 : ((r ^ 2 : ℕ) : ℝ) ≤ 81 := by exact_mod_cast h81_nat
        rw [abs_le]; constructor <;> linarith
      have hu2 : |u| ≤ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg t]
      have heq : Complex.I * (((r ^ 2 : ℕ) - (57 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ) = Complex.I * (u : ℂ) := by
        dsimp only [u]; push_cast; ring
      rw [heq]
      exact exp_I_taylor hu2
    have hsum_le :
        ‖∑ r ∈ Finset.range 10,
          (Complex.exp (Complex.I * (((r ^ 2 : ℕ) - (57 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ)) -
            (1 + Complex.I * ((((r ^ 2 : ℕ) - (57 / 2 : ℝ)) * t : ℝ) : ℂ) -
              ((((((r ^ 2 : ℕ) - (57 / 2 : ℝ)) * t) ^ 2 / 2 : ℝ)) : ℂ)))‖ ≤
        ∑ r ∈ Finset.range 10, |(((r ^ 2 : ℕ) : ℝ) - 57 / 2) * t| ^ 3 / 4 :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
    have hsum_val :
        ∑ r ∈ Finset.range 10, |(((r ^ 2 : ℕ) : ℝ) - 57 / 2) * t| ^ 3 / 4 =
        (266542 / 4 : ℝ) * |t| ^ 3 := by
      have : ∀ r : ℕ, |(((r ^ 2 : ℕ) : ℝ) - 57 / 2) * t| ^ 3 / 4 =
          (|((r ^ 2 : ℕ) : ℝ) - 57 / 2| ^ 3) * (|t| ^ 3 / 4) := fun r => by
        rw [abs_mul, mul_pow]; ring
      simp_rw [this, ← Finset.sum_mul]
      have hnumz : ((List.range 10).map fun (r : ℕ) => (|2 * (r : ℤ) ^ 2 - 57| ^ 3 : ℤ)).sum = 2132336 := by
        decide
      have hnum : ∑ r ∈ Finset.range 10, |((r ^ 2 : ℕ) : ℝ) - 57 / 2| ^ 3 = 266542 := by
        have ht : ∀ r : ℕ, |((r ^ 2 : ℕ) : ℝ) - 57 / 2| ^ 3 =
            (((|2 * (r : ℤ) ^ 2 - 57| ^ 3 : ℤ) : ℝ) / 8) := fun r => by
          have ha : |((r ^ 2 : ℕ) : ℝ) - 57 / 2| = |2 * ((r ^ 2 : ℕ) : ℝ) - 57| / 2 := by
            rw [show ((r ^ 2 : ℕ) : ℝ) - 57 / 2 = (2 * ((r ^ 2 : ℕ) : ℝ) - 57) / 2 by ring,
              abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [ha, div_pow]
          have hcast : ((|2 * (r : ℤ) ^ 2 - 57| : ℤ) : ℝ) = |2 * ((r ^ 2 : ℕ) : ℝ) - 57| := by
            rw [Int.cast_abs]; push_cast; rfl
          rw [Int.cast_pow, hcast]; norm_num
        simp_rw [ht]
        rw [← Finset.sum_div, sum_range_eq_list_sum]
        have hc : (((List.range 10).map fun (r : ℕ) => ((|2 * (r : ℤ) ^ 2 - 57| ^ 3 : ℤ) : ℝ)).sum) =
            ((((List.range 10).map fun (r : ℕ) => (|2 * (r : ℤ) ^ 2 - 57| ^ 3 : ℤ)).sum : ℤ) : ℝ) := by
          rw [Int.cast_list_sum, List.map_map]; rfl
        rw [hc, hnumz]; norm_num
      rw [hnum]; ring
    rw [hsum_val] at hsum_le
    nlinarith [pow_nonneg (abs_nonneg t) 3]
  have h2 : ‖((Real.exp (-(360.525 : ℝ) * t ^ 2) : ℝ) : ℂ) -
      ((1 - (360.525 : ℝ) * t ^ 2 : ℝ) : ℂ)‖ ≤ 2000 * |t| ^ 3 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hx0 : 0 ≤ (360.525 : ℝ) * t ^ 2 := by positivity
    have hb := exp_neg_sub_bounds hx0
    rw [show -(360.525 : ℝ) * t ^ 2 = -((360.525 : ℝ) * t ^ 2) by ring]
    rw [abs_of_nonneg hb.1]
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have h4 : |t| ^ 4 ≤ 0.03 * |t| ^ 3 := by
      have : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
      calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
        _ ≤ |t| ^ 3 * 0.03 := mul_le_mul_of_nonneg_left ht this
        _ = 0.03 * |t| ^ 3 := by ring
    calc Real.exp (-((360.525 : ℝ) * t ^ 2)) - (1 - (360.525 : ℝ) * t ^ 2)
        ≤ ((360.525 : ℝ) * t ^ 2) ^ 2 / 2 := hb.2
      _ = (360.525 ^ 2 / 2 : ℝ) * |t| ^ 4 := by rw [hsq]; ring
      _ ≤ (360.525 ^ 2 / 2 : ℝ) * (0.03 * |t| ^ 3) := by nlinarith
      _ ≤ 2000 * |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3]
  calc ‖psi t - ((Real.exp (-(360.525 : ℝ) * t ^ 2) : ℝ) : ℂ)‖
      = ‖(psi t - ((1 - (360.525 : ℝ) * t ^ 2 : ℝ) : ℂ)) -
          (((Real.exp (-(360.525 : ℝ) * t ^ 2) : ℝ) : ℂ) -
            ((1 - (360.525 : ℝ) * t ^ 2 : ℝ) : ℂ))‖ := by ring_nf
    _ ≤ ‖psi t - ((1 - (360.525 : ℝ) * t ^ 2 : ℝ) : ℂ)‖ +
        ‖((Real.exp (-(360.525 : ℝ) * t ^ 2) : ℝ) : ℂ) -
          ((1 - (360.525 : ℝ) * t ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ 7000 * |t| ^ 3 + 2000 * |t| ^ 3 := add_le_add h1 h2
    _ = 9000 * |t| ^ 3 := by ring

private lemma int_t_mul_exp_le {a T b : ℝ} (ha : 0 < a) :
    ∫ t in T..b, t * Real.exp (-a * t ^ 2) ≤ Real.exp (-a * T ^ 2) / (2 * a) := by
  let F : ℝ → ℝ := fun t => -Real.exp (-a * t ^ 2) / (2 * a)
  have hd : ∀ t ∈ Set.uIcc T b, HasDerivAt F (t * Real.exp (-a * t ^ 2)) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-2 * a * t) t :=
      hasDerivAt_eq ((hasDerivAt_pow 2 t).const_mul (-a)) (by norm_num; ring)
    have h2 : HasDerivAt (fun x : ℝ => -Real.exp (-a * x ^ 2)) (2 * a * t * Real.exp (-a * t ^ 2)) t :=
      hasDerivAt_eq h1.exp.neg (by ring)
    have hne : a ≠ 0 := ne_of_gt ha
    exact hasDerivAt_eq (h2.div_const (2 * a)) (by field_simp)
  have hint : IntervalIntegrable (fun t : ℝ => t * Real.exp (-a * t ^ 2)) volume T b :=
    (by fun_prop : Continuous fun t : ℝ => t * Real.exp (-a * t ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [F, neg_div]
  have hpos : 0 ≤ Real.exp (-a * b ^ 2) / (2 * a) := div_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  linarith

private lemma int_t3_mul_exp_le {a T : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..T, t ^ 3 * Real.exp (-a * t ^ 2) ≤ 1 / (2 * a ^ 2) := by
  let F : ℝ → ℝ := fun t => -(a * t ^ 2 + 1) / (2 * a ^ 2) * Real.exp (-a * t ^ 2)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (t ^ 3 * Real.exp (-a * t ^ 2)) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => -(a * x ^ 2 + 1) / (2 * a ^ 2)) (-(2 * a * t) / (2 * a ^ 2)) t :=
      hasDerivAt_eq
        ((((hasDerivAt_pow 2 t).const_mul a).add_const (1 : ℝ)).neg.div_const (2 * a ^ 2))
        (by norm_num; ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x ^ 2)) (Real.exp (-a * t ^ 2) * (-2 * a * t)) t :=
      hasDerivAt_eq ((hasDerivAt_pow 2 t).const_mul (-a)).exp (by norm_num; ring)
    have hne : a ≠ 0 := ne_of_gt ha
    exact hasDerivAt_eq (h1.mul h2) (by field_simp; ring)
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 3 * Real.exp (-a * t ^ 2)) volume 0 T :=
    (by fun_prop : Continuous fun t : ℝ => t ^ 3 * Real.exp (-a * t ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hF0 : F 0 = -(1 / (2 * a ^ 2)) := by
    simp [F]; ring
  have hFT : F T ≤ 0 := by
    simp only [F]
    have h1 : 0 ≤ (a * T ^ 2 + 1) / (2 * a ^ 2) * Real.exp (-a * T ^ 2) :=
      mul_nonneg (div_nonneg (by nlinarith [sq_nonneg T]) (by positivity)) (le_of_lt (Real.exp_pos _))
    have h2 : -(a * T ^ 2 + 1) / (2 * a ^ 2) * Real.exp (-a * T ^ 2) =
        -((a * T ^ 2 + 1) / (2 * a ^ 2) * Real.exp (-a * T ^ 2)) := by ring
    linarith
  linarith

private lemma final_ratio_bound (d s : ℝ) (hd : 150 < d) (hs : 0 < s) (hsq : s * s = d) :
    (1 : ℝ) / (1000 * d ^ 2) * (2 * Real.pi) ≤ 0.012 / s := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hs]
  have hle : s ≤ d := by nlinarith
  have hpi2 : 2 * Real.pi * s ≤ 6.3 * d := by nlinarith
  nlinarith

private lemma sqrt_step_0936 (x : ℝ) (hx : 150 ≤ x) :
    0.936 * Real.sqrt (x + 1) ≤ Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 0 ≤ x + 1 := by linarith
  have hsq : (0.936 * Real.sqrt (x + 1)) ^ 2 ≤ (Real.sqrt x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hx1, Real.sq_sqrt hx0]
    nlinarith
  nlinarith [Real.sqrt_nonneg (x + 1), Real.sqrt_nonneg x]

private lemma pow_0936_mul_sqrt_le : ∀ d : ℕ, 150 ≤ d →
    (0.936 : ℝ) ^ d * Real.sqrt (d : ℝ) ≤ (0.936 : ℝ) ^ 150 * Real.sqrt 150 := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = 150 + m := ⟨d - 150, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (0.936 : ℝ) ^ (150 + (m + 1)) * Real.sqrt ((150 + (m + 1) : ℕ) : ℝ) ≤
        (0.936 : ℝ) ^ (150 + m) * Real.sqrt ((150 + m : ℕ) : ℝ) := by
      rw [show 150 + (m + 1) = (150 + m) + 1 by omega, pow_succ]
      have hpos : 0 ≤ (0.936 : ℝ) ^ (150 + m) := by positivity
      have hx : (150 : ℝ) ≤ ((150 + m : ℕ) : ℝ) := by
        exact_mod_cast (show 150 ≤ 150 + m by omega)
      have hx1 : (((150 + m + 1 : ℕ) : ℝ)) = ((150 + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hx1]
      have hsq := sqrt_step_0936 ((150 + m : ℕ) : ℝ) hx
      calc (0.936 : ℝ) ^ (150 + m) * 0.936 * Real.sqrt (((150 + m : ℕ) : ℝ) + 1)
          = (0.936 : ℝ) ^ (150 + m) * (0.936 * Real.sqrt (((150 + m : ℕ) : ℝ) + 1)) := by ring
        _ ≤ (0.936 : ℝ) ^ (150 + m) * Real.sqrt ((150 + m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hpos
    exact le_trans hstep (ih (by omega))

private lemma pow_0936_150_le : (0.936 : ℝ) ^ 150 ≤ 0.000064 := by
  have h1 : (0.936 : ℝ) ^ 5 ≤ 0.72 := by norm_num
  have h2 : (0.72 : ℝ) ^ 5 ≤ 0.2 := by norm_num
  have h3 : (0.2 : ℝ) ^ 6 = 0.000064 := by norm_num
  have h25 : (0.936 : ℝ) ^ 25 ≤ 0.2 := by
    calc (0.936 : ℝ) ^ 25 = ((0.936 : ℝ) ^ 5) ^ 5 := by ring
      _ ≤ (0.72 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      _ ≤ 0.2 := h2
  calc (0.936 : ℝ) ^ 150 = ((0.936 : ℝ) ^ 25) ^ 6 := by ring
    _ ≤ (0.2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) h25 6
    _ = 0.000064 := h3

private lemma mid_alg (d s : ℝ) (hs : 0 < s) (hsq : s ^ 2 = d) :
    s / 0.16 * (0.01 / (2 * (200 * d))) = (0.01 / (0.16 * 400)) / s := by
  rw [← hsq]
  have hsne : s ≠ 0 := ne_of_gt hs
  field_simp
  ring

private lemma err_alg (d s : ℝ) (hd : 0 < d) (hs : 12 < s) (hsq : s * s = d) :
    0.24 / d ≤ 0.02 / s := by
  have hspos : 0 < s := by linarith
  rw [div_le_div_iff₀ hd hspos, ← hsq]
  nlinarith

private lemma exp_neg_512_le : Real.exp (-5.12) ≤ 0.01 := by
  have h1 : (100 : ℝ) ≤ Real.exp 5.12 := by
    have hb := Real.add_one_le_exp (5.12 / 32 : ℝ)
    have hpow := pow_le_pow_left₀ (by norm_num) hb 32
    rw [← Real.exp_nat_mul] at hpow
    have hmul : ((32 : ℕ) : ℝ) * (5.12 / 32 : ℝ) = 5.12 := by norm_num
    rw [hmul] at hpow
    have h3 : (100 : ℝ) ≤ (5.12 / 32 + 1 : ℝ) ^ 32 := by
      have h4 : (1.81 : ℝ) ≤ (5.12 / 32 + 1 : ℝ) ^ 4 := by norm_num
      have h8 : (100 : ℝ) ≤ (1.81 : ℝ) ^ 8 := by norm_num
      calc (100 : ℝ) ≤ (1.81 : ℝ) ^ 8 := h8
        _ ≤ ((5.12 / 32 + 1 : ℝ) ^ 4) ^ 8 := pow_le_pow_left₀ (by norm_num) h4 8
        _ = (5.12 / 32 + 1 : ℝ) ^ 32 := by ring
    exact le_trans h3 hpow
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma exp_neg_half_ge : (0.58 : ℝ) ≤ Real.exp (-0.5) := by
  have hb := Real.add_one_le_exp (-0.125 : ℝ)
  have hpow := pow_le_pow_left₀ (by norm_num) hb 4
  rw [← Real.exp_nat_mul] at hpow
  have hmul : ((4 : ℕ) : ℝ) * (-0.125 : ℝ) = -0.5 := by norm_num
  rw [hmul] at hpow
  have hnum : (0.58 : ℝ) ≤ (-0.125 + 1 : ℝ) ^ 4 := by norm_num
  exact le_trans hnum hpow

private lemma large_cases (d k : ℕ) (hd : 150 < d)
    (hl : 57 * d ≤ 2 * k + 28) (hr : 2 * k ≤ 57 * d + 28) :
    10 ^ d ≤ 1000 * d ^ 2 * M d k := by
  have hd150 : 150 ≤ d := le_of_lt hd
  have hd_real : (150 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrt_gt : (12 : ℝ) < Real.sqrt (d : ℝ) := by
    have : (12 : ℝ) ^ 2 < (d : ℝ) := by linarith
    calc (12 : ℝ) = Real.sqrt (12 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (d : ℝ) := Real.sqrt_lt_sqrt (by norm_num) this
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := by linarith
  have hk_le : k ≤ 81 * d := by omega
  set Δ : ℝ := (57 / 2 : ℝ) * (d : ℝ) - (k : ℝ)
  have hΔ : |Δ| ≤ 14 := by
    have h1 : (57 : ℝ) * (d : ℝ) ≤ 2 * (k : ℝ) + 28 := by exact_mod_cast hl
    have h2 : 2 * (k : ℝ) ≤ 57 * (d : ℝ) + 28 := by exact_mod_cast hr
    rw [abs_le]; dsimp only [Δ]; constructor <;> linarith
  let f : ℝ → ℝ := fun t => (psi t ^ d * Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp ((continuous_psi.pow d).mul (Continuous.cexp (by fun_prop)))
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b => hf_cont.intervalIntegrable a b
  have hf_abs : ∀ t : ℝ, |f t| ≤ ‖phi t‖ ^ d := fun t => by
    calc |f t| ≤ ‖psi t ^ d * Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖psi t‖ ^ d * ‖Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))‖ := by
          rw [norm_mul, norm_pow]
      _ = ‖phi t‖ ^ d := by
          rw [norm_psi, show Complex.I * (Δ : ℂ) * (t : ℂ) = ((Δ * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  set T : ℝ := 0.16 / Real.sqrt (d : ℝ)
  set B : ℝ := 0.037 / Real.sqrt (d : ℝ)
  have hB_pos : 0 < B := by positivity
  have hB_lt_T : B < T := by
    dsimp only [B, T]
    exact div_lt_div_of_pos_right (by norm_num) hsqrt_pos
  have hT_le : T ≤ 0.03 := by
    dsimp only [T]
    rw [div_le_iff₀ hsqrt_pos]; linarith
  have h03_le_pi : (0.03 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  -- Split ∫_{-π}^{π} f into 5 intervals
  have hsplit : ∫ t in (-Real.pi)..Real.pi, f t =
      (∫ t in (-Real.pi)..(-0.03 : ℝ), f t) +
      (∫ t in (-0.03 : ℝ)..(-T), f t) +
      (∫ t in (-T)..T, f t) +
      (∫ t in T..(0.03 : ℝ), f t) +
      (∫ t in (0.03 : ℝ)..Real.pi, f t) := by
    have s1 := (intervalIntegral.integral_add_adjacent_intervals (hf_int (-Real.pi) (-0.03))
      (hf_int (-0.03) (-T))).symm
    have s2 := (intervalIntegral.integral_add_adjacent_intervals (hf_int (-Real.pi) (-T))
      (hf_int (-T) T)).symm
    have s3 := (intervalIntegral.integral_add_adjacent_intervals (hf_int (-Real.pi) T)
      (hf_int T 0.03)).symm
    have s4 := (intervalIntegral.integral_add_adjacent_intervals (hf_int (-Real.pi) 0.03)
      (hf_int 0.03 Real.pi)).symm
    linarith
  -- 1. Outer tails
  have h_outer_pos : |∫ t in (0.03 : ℝ)..Real.pi, f t| ≤ Real.pi * (0.936 : ℝ) ^ d := by
    have hb : ∀ t ∈ Set.Icc (0.03 : ℝ) Real.pi, ‖f t‖ ≤ (0.936 : ℝ) ^ d := fun t ht => by
      rw [Real.norm_eq_abs]
      exact le_trans (hf_abs t) (pow_le_pow_left₀ (norm_nonneg _) (norm_phi_outer ht.1 ht.2) d)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0.03 : ℝ)) (b := Real.pi)
      (C := (0.936 : ℝ) ^ d) (fun t ht => hb t (by
        rw [Set.uIoc_of_le h03_le_pi] at ht; exact ⟨le_of_lt ht.1, ht.2⟩))
    rw [Real.norm_eq_abs] at h1
    have hlen : |Real.pi - 0.03| ≤ Real.pi := by rw [abs_of_nonneg (by linarith)]; linarith
    calc |∫ t in (0.03 : ℝ)..Real.pi, f t|
        ≤ (0.936 : ℝ) ^ d * |Real.pi - 0.03| := h1
      _ ≤ (0.936 : ℝ) ^ d * Real.pi := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = Real.pi * (0.936 : ℝ) ^ d := mul_comm _ _
  have h_outer_neg : |∫ t in (-Real.pi)..(-0.03 : ℝ), f t| ≤ Real.pi * (0.936 : ℝ) ^ d := by
    have hb : ∀ t ∈ Set.Icc (-Real.pi) (-0.03 : ℝ), ‖f t‖ ≤ (0.936 : ℝ) ^ d := fun t ht => by
      rw [Real.norm_eq_abs]
      have h1 := norm_phi_outer (t := -t) (by linarith [ht.2]) (by linarith [ht.1])
      rw [norm_phi_neg] at h1
      exact le_trans (hf_abs t) (pow_le_pow_left₀ (norm_nonneg _) h1 d)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := (-0.03 : ℝ))
      (C := (0.936 : ℝ) ^ d) (fun t ht => hb t (by
        rw [Set.uIoc_of_le (by linarith : -Real.pi ≤ (-0.03 : ℝ))] at ht
        exact ⟨le_of_lt ht.1, ht.2⟩))
    rw [Real.norm_eq_abs] at h1
    have hlen : |(-0.03 : ℝ) - (-Real.pi)| ≤ Real.pi := by rw [abs_of_nonneg (by linarith)]; linarith
    calc |∫ t in (-Real.pi)..(-0.03 : ℝ), f t|
        ≤ (0.936 : ℝ) ^ d * |(-0.03 : ℝ) - (-Real.pi)| := h1
      _ ≤ (0.936 : ℝ) ^ d * Real.pi := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = Real.pi * (0.936 : ℝ) ^ d := mul_comm _ _
  -- 2. Mid tails
  have h_mid_exp_ub : ∫ t in T..(0.03 : ℝ), Real.exp (-200 * (d : ℝ) * t ^ 2) ≤
      0.0002 / Real.sqrt (d : ℝ) := by
    have hle2 : ∫ t in T..(0.03 : ℝ), Real.exp (-200 * (d : ℝ) * t ^ 2) ≤
        (1 / T) * ∫ t in T..(0.03 : ℝ), t * Real.exp (-(200 * (d : ℝ)) * t ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT_le
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-200 * (d : ℝ) * t ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => (1 / T) * (t * Real.exp (-(200 * (d : ℝ)) * t ^ 2))).intervalIntegrable _ _)
        fun t ht => ?_
      have hTpos : 0 < T := by positivity
      have hratio : 1 ≤ (1 / T) * t := by rw [one_div_mul_eq_div, one_le_div hTpos]; exact ht.1
      have hexp : 0 ≤ Real.exp (-200 * (d : ℝ) * t ^ 2) := le_of_lt (Real.exp_pos _)
      have heq : -(200 * (d : ℝ)) * t ^ 2 = -200 * (d : ℝ) * t ^ 2 := by ring
      rw [heq]
      calc Real.exp (-200 * (d : ℝ) * t ^ 2) = 1 * Real.exp (-200 * (d : ℝ) * t ^ 2) := (one_mul _).symm
        _ ≤ ((1 / T) * t) * Real.exp (-200 * (d : ℝ) * t ^ 2) := mul_le_mul_of_nonneg_right hratio hexp
        _ = (1 / T) * (t * Real.exp (-200 * (d : ℝ) * t ^ 2)) := by ring
    have hle3 := int_t_mul_exp_le (a := 200 * (d : ℝ)) (T := T) (b := 0.03) (by positivity)
    have hTsq : -(200 * (d : ℝ)) * T ^ 2 = -5.12 := by
      dsimp only [T]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp; norm_num
    have hTpos : 0 ≤ 1 / T := by positivity
    have hd_eq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
      (Real.mul_self_sqrt (by positivity)).symm
    calc ∫ t in T..(0.03 : ℝ), Real.exp (-200 * (d : ℝ) * t ^ 2)
        ≤ (1 / T) * (Real.exp (-(200 * (d : ℝ)) * T ^ 2) / (2 * (200 * (d : ℝ)))) :=
          le_trans hle2 (mul_le_mul_of_nonneg_left hle3 hTpos)
      _ ≤ 0.0002 / Real.sqrt (d : ℝ) := by
          rw [hTsq]; dsimp only [T]; rw [one_div_div]
          have h1 : Real.sqrt (d : ℝ) / 0.16 * (Real.exp (-5.12) / (2 * (200 * (d : ℝ)))) ≤
              Real.sqrt (d : ℝ) / 0.16 * (0.01 / (2 * (200 * (d : ℝ)))) := by
            gcongr; exact exp_neg_512_le
          have h2 : Real.sqrt (d : ℝ) / 0.16 * (0.01 / (2 * (200 * (d : ℝ)))) =
              (0.01 / (0.16 * 400)) / Real.sqrt (d : ℝ) :=
            mid_alg (d : ℝ) (Real.sqrt (d : ℝ)) hsqrt_pos (Real.sq_sqrt (by positivity))
          have h3 : (0.01 / (0.16 * 400)) / Real.sqrt (d : ℝ) ≤ 0.0002 / Real.sqrt (d : ℝ) := by
            gcongr; norm_num
          exact le_trans (le_trans h1 (le_of_eq h2)) h3
  have h_mid_pos : |∫ t in T..(0.03 : ℝ), f t| ≤ 0.0002 / Real.sqrt (d : ℝ) := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f)
      (a := T) (b := 0.03) hT_le
    rw [Real.norm_eq_abs] at hnorm
    have hle1 : |∫ t in T..(0.03 : ℝ), f t| ≤ ∫ t in T..(0.03 : ℝ), Real.exp (-200 * (d : ℝ) * t ^ 2) := by
      refine le_trans hnorm (intervalIntegral.integral_mono_on hT_le
        (hf_cont.norm.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-200 * (d : ℝ) * t ^ 2)).intervalIntegrable _ _)
        fun t ht => ?_)
      rw [Real.norm_eq_abs]
      have hphi := norm_phi_near_zero (le_trans (by positivity : 0 ≤ T) ht.1) ht.2
      calc |f t| ≤ ‖phi t‖ ^ d := hf_abs t
        _ ≤ (Real.exp (-200 * t ^ 2)) ^ d := pow_le_pow_left₀ (norm_nonneg _) hphi d
        _ = Real.exp (-200 * (d : ℝ) * t ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact le_trans hle1 h_mid_exp_ub
  have h_mid_neg : |∫ t in (-0.03 : ℝ)..(-T), f t| ≤ 0.0002 / Real.sqrt (d : ℝ) := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f)
      (a := -0.03) (b := -T) (by linarith)
    rw [Real.norm_eq_abs] at hnorm
    have hle1 : |∫ t in (-0.03 : ℝ)..(-T), f t| ≤
        ∫ t in (-0.03 : ℝ)..(-T), Real.exp (-200 * (d : ℝ) * t ^ 2) := by
      refine le_trans hnorm (intervalIntegral.integral_mono_on (by linarith)
        (hf_cont.norm.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-200 * (d : ℝ) * t ^ 2)).intervalIntegrable _ _)
        fun t ht => ?_)
      rw [Real.norm_eq_abs]
      have hphi := norm_phi_near_zero (t := -t) (by linarith [ht.2, hB_pos, hB_lt_T]) (by linarith [ht.1])
      rw [norm_phi_neg] at hphi
      calc |f t| ≤ ‖phi t‖ ^ d := hf_abs t
        _ ≤ (Real.exp (-200 * (-t) ^ 2)) ^ d := pow_le_pow_left₀ (norm_nonneg _) hphi d
        _ = Real.exp (-200 * (d : ℝ) * t ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hsym : ∫ t in (-0.03 : ℝ)..(-T), Real.exp (-200 * (d : ℝ) * t ^ 2) =
        ∫ t in T..(0.03 : ℝ), Real.exp (-200 * (d : ℝ) * t ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (a := T) (b := (0.03 : ℝ))
        (f := fun t : ℝ => Real.exp (-200 * (d : ℝ) * t ^ 2))
      simpa using h.symm
    rw [hsym] at hle1
    exact le_trans hle1 h_mid_exp_ub
  -- 3. Central interval [-T, T]
  let main_fn : ℝ → ℝ := fun t => Real.exp (-360.525 * (d : ℝ) * t ^ 2) * Real.cos (Δ * t)
  let err_fn : ℝ → ℝ := fun t =>
    9000 * (d : ℝ) * |t| ^ 3 * Real.exp (-(200 * ((d - 1 : ℕ) : ℝ)) * t ^ 2)
  have hf_ge_central : ∀ t ∈ Set.Icc (-T) T, main_fn t - err_fn t ≤ f t := by
    intro t ht
    have habs : |t| ≤ 0.03 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hT_le]
    have hphi_b : ‖psi t‖ ≤ Real.exp (-200 * t ^ 2) := by
      rw [norm_psi]
      rcases le_or_gt 0 t with ht0 | ht0
      · exact norm_phi_near_zero ht0 (by linarith [ht.2, hT_le])
      · rw [← norm_phi_neg]
        have := norm_phi_near_zero (t := -t) (by linarith) (by linarith [ht.1, hT_le])
        simpa using this
    have hexp_b : ‖((Real.exp (-(360.525 : ℝ) * t ^ 2) : ℝ) : ℂ)‖ ≤ Real.exp (-200 * t ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    have htel := pow_sub_pow_norm_le (le_of_lt (Real.exp_pos _)) hphi_b hexp_b d
    have happrox := psi_approx habs
    have hexp_pow : (((Real.exp (-(360.525 : ℝ) * t ^ 2) : ℝ) : ℂ)) ^ d =
        ((Real.exp (-360.525 * (d : ℝ) * t ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have hM_pow : (Real.exp (-200 * t ^ 2)) ^ (d - 1) =
        Real.exp (-(200 * ((d - 1 : ℕ) : ℝ)) * t ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hdiff : |f t - main_fn t| ≤ err_fn t := by
      have hre_main : (((Real.exp (-360.525 * (d : ℝ) * t ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))).re = main_fn t := by
        rw [show Complex.I * (Δ : ℂ) * (t : ℂ) = ((Δ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
        simp [main_fn]
      have hsub_re : f t - main_fn t =
          ((psi t ^ d - ((Real.exp (-360.525 * (d : ℝ) * t ^ 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))).re := by
        simp only [f, ← hre_main, ← Complex.sub_re, ← sub_mul]
      rw [hsub_re]
      calc |((psi t ^ d - ((Real.exp (-360.525 * (d : ℝ) * t ^ 2) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))).re|
          ≤ ‖(psi t ^ d - ((Real.exp (-360.525 * (d : ℝ) * t ^ 2) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))‖ := Complex.abs_re_le_norm _
        _ = ‖psi t ^ d - (((Real.exp (-(360.525 : ℝ) * t ^ 2) : ℝ) : ℂ)) ^ d‖ := by
            rw [norm_mul, hexp_pow,
              show Complex.I * (Δ : ℂ) * (t : ℂ) = ((Δ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ (d : ℝ) * ‖psi t - ((Real.exp (-(360.525 : ℝ) * t ^ 2) : ℝ) : ℂ)‖ *
              (Real.exp (-200 * t ^ 2)) ^ (d - 1) := htel
        _ ≤ (d : ℝ) * (9000 * |t| ^ 3) * (Real.exp (-200 * t ^ 2)) ^ (d - 1) := by gcongr
        _ = err_fn t := by rw [hM_pow]; dsimp only [err_fn]; ring
    linarith [(abs_le.mp hdiff).1]
  have hmain_cont : Continuous main_fn := by unfold main_fn; fun_prop
  have herr_cont : Continuous err_fn := by unfold err_fn; fun_prop
  have h_central_split :
      (∫ t in (-T)..T, main_fn t) - (∫ t in (-T)..T, err_fn t) ≤ ∫ t in (-T)..T, f t := by
    rw [← intervalIntegral.integral_sub (hmain_cont.intervalIntegrable _ _) (herr_cont.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by linarith [hB_pos, hB_lt_T])
      ((hmain_cont.sub herr_cont).intervalIntegrable _ _) (hf_int (-T) T) hf_ge_central
  -- Lower bound ∫_{-T}^{T} main_fn ≥ 0.038 / √d using rectangle [-B, B]
  have hmain_nonneg : ∀ t ∈ Set.Icc (-T) T, 0 ≤ main_fn t := by
    intro t ht
    have hΔt : |Δ * t| ≤ 0.25 := by
      rw [abs_mul]
      have ht_abs : |t| ≤ T := abs_le.mpr ht
      have hT_num : T ≤ 0.16 / 12 := by
        dsimp only [T]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hsqrt_gt)
      have hmul := mul_le_mul hΔ (le_trans ht_abs hT_num) (abs_nonneg t) (by norm_num)
      linarith
    have hcos : 0 ≤ Real.cos (Δ * t) := by
      have h := cos_ge_quad (abs_nonneg (Δ * t))
      have hsq : |Δ * t| ^ 2 ≤ 0.25 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hΔt 2
      have hcos_eq : Real.cos (Δ * t) = Real.cos |Δ * t| := by
        rcases le_or_gt 0 (Δ * t) with h1 | h1
        · rw [abs_of_nonneg h1]
        · rw [abs_of_neg h1, Real.cos_neg]
      rw [hcos_eq]; linarith
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) hcos
  have h_main_lb : 0.038 / Real.sqrt (d : ℝ) ≤ ∫ t in (-T)..T, main_fn t := by
    have hsplitM : ∫ t in (-T)..T, main_fn t =
        (∫ t in (-T)..(-B), main_fn t) + (∫ t in (-B)..B, main_fn t) + (∫ t in B..T, main_fn t) := by
      have s1 := (intervalIntegral.integral_add_adjacent_intervals
        (hmain_cont.intervalIntegrable (μ := volume) (-T) (-B))
        (hmain_cont.intervalIntegrable (μ := volume) (-B) B)).symm
      have s2 := (intervalIntegral.integral_add_adjacent_intervals
        (hmain_cont.intervalIntegrable (μ := volume) (-T) B)
        (hmain_cont.intervalIntegrable (μ := volume) B T)).symm
      linarith
    have hL : 0 ≤ ∫ t in (-T)..(-B), main_fn t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t ht => hmain_nonneg t ⟨ht.1, by linarith [ht.2, hB_pos, hB_lt_T]⟩)
    have hR : 0 ≤ ∫ t in B..T, main_fn t :=
      intervalIntegral.integral_nonneg (le_of_lt hB_lt_T) (fun t ht => hmain_nonneg t ⟨by linarith [ht.1, hB_pos, hB_lt_T], ht.2⟩)
    have hB_lb : ∀ t ∈ Set.Icc (-B) B, (0.52 : ℝ) ≤ main_fn t := by
      intro t ht
      have ht_abs : |t| ≤ B := abs_le.mpr ht
      have htsq : t ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      have hexp_ge : (0.58 : ℝ) ≤ Real.exp (-360.525 * (d : ℝ) * t ^ 2) := by
        have hBsq : (d : ℝ) * B ^ 2 = 0.037 ^ 2 := by
          dsimp only [B]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
        have hdt : (d : ℝ) * t ^ 2 ≤ 0.037 ^ 2 := by
          rw [← hBsq]; exact mul_le_mul_of_nonneg_left htsq (by positivity)
        have harg : -0.5 ≤ -360.525 * (d : ℝ) * t ^ 2 := by
          have : -360.525 * (d : ℝ) * t ^ 2 = -360.525 * ((d : ℝ) * t ^ 2) := by ring
          rw [this]; linarith
        exact le_trans exp_neg_half_ge (Real.exp_le_exp.mpr harg)
      have hcos_ge : (0.9 : ℝ) ≤ Real.cos (Δ * t) := by
        have hB_num : B ≤ 0.037 / 12 := by
          dsimp only [B]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hsqrt_gt)
        have hΔt : |Δ * t| ≤ 0.1 := by
          rw [abs_mul]
          have hmul := mul_le_mul hΔ (le_trans ht_abs hB_num) (abs_nonneg t) (by norm_num)
          linarith
        have h := cos_ge_quad (abs_nonneg (Δ * t))
        have hsq : |Δ * t| ^ 2 ≤ 0.1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hΔt 2
        have hcos_eq : Real.cos (Δ * t) = Real.cos |Δ * t| := by
          rcases le_or_gt 0 (Δ * t) with h1 | h1
          · rw [abs_of_nonneg h1]
          · rw [abs_of_neg h1, Real.cos_neg]
        rw [hcos_eq]; linarith
      have hprod := mul_le_mul hexp_ge hcos_ge (by norm_num : (0 : ℝ) ≤ 0.9) (by positivity)
      dsimp only [main_fn]
      linarith
    have hrect : 2 * B * 0.52 ≤ ∫ t in (-B)..B, main_fn t := by
      have h1 := intervalIntegral.integral_mono_on (by linarith : -B ≤ B)
        (continuous_const.intervalIntegrable (μ := volume) (-B) B)
        (hmain_cont.intervalIntegrable (μ := volume) (-B) B) hB_lb
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hrect_val : 0.038 / Real.sqrt (d : ℝ) ≤ 2 * B * 0.52 := by
      dsimp only [B]
      have : 2 * (0.037 / Real.sqrt (d : ℝ)) * 0.52 = 0.03848 / Real.sqrt (d : ℝ) := by ring
      rw [this]; gcongr; norm_num
    linarith
  -- Upper bound ∫_{-T}^{T} err_fn ≤ 0.02 / √d
  have h_err_ub : ∫ t in (-T)..T, err_fn t ≤ 0.02 / Real.sqrt (d : ℝ) := by
    have hsym : ∫ t in (-T)..T, err_fn t = 2 * ∫ t in (0 : ℝ)..T, err_fn t := by
      have hs := (intervalIntegral.integral_add_adjacent_intervals
        (herr_cont.intervalIntegrable (μ := volume) (-T) 0)
        (herr_cont.intervalIntegrable (μ := volume) 0 T)).symm
      have hneg : ∫ t in (-T)..(0 : ℝ), err_fn t = ∫ t in (0 : ℝ)..T, err_fn t := by
        have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T) (f := err_fn)
        have heven : ∀ t : ℝ, err_fn (-t) = err_fn t := fun t => by simp [err_fn]
        simp_rw [heven] at h
        simpa using h.symm
      linarith
    rw [hsym]
    have hpos_int : ∫ t in (0 : ℝ)..T, err_fn t =
        9000 * (d : ℝ) * ∫ t in (0 : ℝ)..T,
          t ^ 3 * Real.exp (-(200 * ((d - 1 : ℕ) : ℝ)) * t ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ T)] at ht
      simp only [err_fn, abs_of_nonneg ht.1]; ring
    rw [hpos_int]
    have hdm1_pos : (0 : ℝ) < 200 * ((d - 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 1 by omega)
      linarith
    have hftc := int_t3_mul_exp_le (T := T) hdm1_pos
    have hdm1 : (149 / 150 : ℝ) * (d : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
      linarith
    have hbound : 2 * (9000 * (d : ℝ) * (1 / (2 * (200 * ((d - 1 : ℕ) : ℝ)) ^ 2))) ≤
        0.02 / Real.sqrt (d : ℝ) := by
      have hsq : (200 * ((149 / 150 : ℝ) * (d : ℝ))) ^ 2 ≤ (200 * ((d - 1 : ℕ) : ℝ)) ^ 2 := by gcongr
      have h1 : 2 * (9000 * (d : ℝ) * (1 / (2 * (200 * ((d - 1 : ℕ) : ℝ)) ^ 2))) ≤
          2 * (9000 * (d : ℝ) * (1 / (2 * (200 * ((149 / 150 : ℝ) * (d : ℝ))) ^ 2))) := by gcongr
      have h2 : 2 * (9000 * (d : ℝ) * (1 / (2 * (200 * ((149 / 150 : ℝ) * (d : ℝ))) ^ 2))) =
          (9000 / (200 * (149 / 150 : ℝ)) ^ 2) / (d : ℝ) := by field_simp
      have h3 : (9000 / (200 * (149 / 150 : ℝ)) ^ 2) / (d : ℝ) ≤ 0.24 / (d : ℝ) := by
        gcongr; norm_num
      have h4 : 0.24 / (d : ℝ) ≤ 0.02 / Real.sqrt (d : ℝ) :=
        err_alg (d : ℝ) (Real.sqrt (d : ℝ)) (by positivity) hsqrt_gt
          (Real.mul_self_sqrt (by positivity))
      exact le_trans (le_trans (le_trans h1 (le_of_eq h2)) h3) h4
    have hmul := mul_le_mul_of_nonneg_left hftc (by positivity : 0 ≤ 2 * (9000 * (d : ℝ)))
    linarith
  -- 4. Outer tail numerical bound
  have h_outer_num : 2 * Real.pi * (0.936 : ℝ) ^ d ≤ 0.005 / Real.sqrt (d : ℝ) := by
    have hdec := pow_0936_mul_sqrt_le d hd150
    have h150 : (0.936 : ℝ) ^ 150 * Real.sqrt 150 ≤ 0.00079 := by
      have hpow : (0.936 : ℝ) ^ 150 ≤ 0.000064 := pow_0936_150_le
      have hsq : Real.sqrt 150 ≤ 12.3 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact le_trans (mul_le_mul hpow hsq (Real.sqrt_nonneg 150) (by norm_num)) (by norm_num)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    rw [le_div_iff₀ hsqrt_pos]
    calc 2 * Real.pi * (0.936 : ℝ) ^ d * Real.sqrt (d : ℝ)
        = 2 * Real.pi * ((0.936 : ℝ) ^ d * Real.sqrt (d : ℝ)) := by ring
      _ ≤ 2 * Real.pi * ((0.936 : ℝ) ^ 150 * Real.sqrt 150) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ ≤ 2 * 3.15 * 0.00079 := by
          have : 0 ≤ (0.936 : ℝ) ^ 150 * Real.sqrt 150 := by positivity
          nlinarith
      _ ≤ 0.005 := by norm_num
  -- 5. Combine all 5 pieces
  have hint_lb : 0.012 / Real.sqrt (d : ℝ) ≤ ∫ t in (-Real.pi)..Real.pi, f t := by
    have ho1 := (abs_le.mp h_outer_neg).1
    have ho2 := (abs_le.mp h_outer_pos).1
    have hm1 := (abs_le.mp h_mid_neg).1
    have hm2 := (abs_le.mp h_mid_pos).1
    have h_out : -(0.005 / Real.sqrt (d : ℝ)) ≤
        (∫ t in (-Real.pi)..(-0.03 : ℝ), f t) + (∫ t in (0.03 : ℝ)..Real.pi, f t) := by
      have h2pi : 2 * Real.pi * (0.936 : ℝ) ^ d =
          Real.pi * (0.936 : ℝ) ^ d + Real.pi * (0.936 : ℝ) ^ d := by ring
      linarith
    have h_num : (0.012 : ℝ) / Real.sqrt (d : ℝ) ≤
        0.038 / Real.sqrt (d : ℝ) - 0.02 / Real.sqrt (d : ℝ) -
        0.005 / Real.sqrt (d : ℝ) - 0.0002 / Real.sqrt (d : ℝ) - 0.0002 / Real.sqrt (d : ℝ) := by
      rw [← sub_div, ← sub_div, ← sub_div, ← sub_div]
      gcongr; norm_num
    linarith
  have hinv := fourier_inversion d k hk_le
  have hratio : (1 : ℝ) / (1000 * (d : ℝ) ^ 2) ≤ (M d k : ℝ) / (10 : ℝ) ^ d := by
    have h1 : 0.012 / Real.sqrt (d : ℝ) ≤ ((M d k : ℝ) / (10 : ℝ) ^ d) * (2 * Real.pi) := by
      have hf_eq : (∫ t in (-Real.pi)..Real.pi, f t) =
          ((M d k : ℝ) / (10 : ℝ) ^ d) * (2 * Real.pi) := hinv.symm
      rw [← hf_eq]
      exact hint_lb
    have h2 : (1 : ℝ) / (1000 * (d : ℝ) ^ 2) * (2 * Real.pi) ≤ 0.012 / Real.sqrt (d : ℝ) :=
      final_ratio_bound (d : ℝ) (Real.sqrt (d : ℝ)) hd_real hsqrt_pos
        (Real.mul_self_sqrt (by positivity))
    exact le_of_mul_le_mul_right (le_trans h2 h1) (by positivity)
  have hreal : ((10 : ℝ) ^ d) ≤ (1000 * (d : ℝ) ^ 2) * (M d k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hratio
    linarith
  have hcast : ((10 ^ d : ℕ) : ℝ) ≤ ((1000 * d ^ 2 * M d k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    exact hreal
  exact_mod_cast hcast

theorem result : OMA.R_oeis_a007770_R2.H1 := by
  intro d k hd hl hr
  change 10 ^ d ≤ 1000 * d ^ 2 * M d k
  by_cases h150 : d ≤ 150
  · exact small_cases d k hd h150 hl hr
  · exact large_cases d k (by omega) hl hr

end OMA.P_oeis_a007770_R2_H1

theorem OMA.solution : OMA.R_oeis_a007770_R2.H1 :=
  OMA.P_oeis_a007770_R2_H1.result
