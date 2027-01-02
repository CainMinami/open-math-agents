import OMAStatements.S_oeis_a082090_c2
import Mathlib

/-!
Proof of oeis-a082090-c2.

Part TW (second conjunct, last appearance at 2^^(k-2)) is the merged proof of @TheWaler for the
earlier edition (pull request 32548 of lefttosolve2/open-math-agents, merged 2026-11-28), copied
with credit; only its last lemma was renamed (lastPos).

Part Ish (used for the first conjunct): pi(p m) >= pi(p) + pi(m) for a prime p and m >= p, the
inequality of H. Ishikawa (1934). The proof here: Bertrand for p = 2 (Mathlib), Chebyshev bounds
on theta (Mathlib Chebyshev.theta_ge and theta_le_log4_mul_x) for p m >= 20000, and a chain of
70 primes checked in the kernel for p m < 20000. From it, A056239(n) <= pi(n) for all n.

Part Cnt (third conjunct): the n >= 1 with A056239(n) = m, for m <= 16, as explicit sorted lists;
the kernel checks that the lists are exactly the products of the j-th prime with the entries of
the list for m - j, and smallest prime factors give the converse. The counts are list lengths.
-/

namespace TW

lemma nth_prime_bound (i : ℕ) : Nat.nth Nat.Prime i ≤ 2 ^ (i + 1) := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    let p := Nat.nth Nat.Prime i
    have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    obtain ⟨r, hr, hpr, hrbound⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
    have hnext : Nat.nth Nat.Prime (i+1) ≤ r := by
      by_contra hh
      have := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (k := i) (a := r) (by omega) hr
      omega
    rw [pow_succ]
    calc
      Nat.nth Nat.Prime (i+1) ≤ r := hnext
      _ ≤ 2*p := hrbound
      _ ≤ 2*2^(i+1) := Nat.mul_le_mul_left _ ih
      _ = 2^(i+1)*2 := by omega

lemma prime_le_two_pow_count {p : ℕ} (hp : p.Prime) : p ≤ 2 ^ Nat.primeCounting p := by
  have h := nth_prime_bound (Nat.count Nat.Prime p)
  rw [Nat.nth_count hp] at h
  simpa [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp] using h

lemma list_prod_bound (L : List ℕ) (h : ∀ p ∈ L, p.Prime) :
    L.prod ≤ 2 ^ (L.map Nat.primeCounting).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a.Prime := h a (by simp)
    have ht : ∀ p ∈ L, p.Prime := fun p hp => h p (by simp [hp])
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (prime_le_two_pow_count ha) (ih ht)

lemma pseudo_log_bound (n : ℕ) : n ≤ 2 ^ (n.primeFactorsList.map Nat.primeCounting).sum := by
  by_cases h : n = 0
  · simp [h]
  · have hh := list_prod_bound n.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
    simpa only [Nat.prod_primeFactorsList h] using hh

lemma prime_count_lt {p : ℕ} (hp : p.Prime) : Nat.primeCounting p < p := by
  have h := Nat.add_two_le_nth_prime (Nat.count Nat.Prime p)
  rw [Nat.nth_count hp] at h
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]
  omega

lemma list_sum_lt_prod (L : List ℕ) (h : ∀ p ∈ L, p.Prime) :
    (L.map Nat.primeCounting).sum < L.prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp : p.Prime := h p (by simp)
    have hL : ∀ q ∈ L, q.Prime := fun q hq => h q (by simp [hq])
    have hprev := ih hL
    have hcount := prime_count_lt hp
    have hp2 := hp.two_le
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    by_cases hprod : L.prod = 1
    · have hz : (L.map Nat.primeCounting).sum = 0 := by omega
      simpa [hprod, hz] using hcount
    · have htwo : 2 ≤ L.prod := by omega
      have h1 := Nat.mul_le_mul_left p htwo
      have h2 := Nat.mul_le_mul_right L.prod hp2
      nlinarith

lemma pseudo_log_lt {n : ℕ} (hn : n ≠ 0) : (n.primeFactorsList.map Nat.primeCounting).sum < n := by
  have h := list_sum_lt_prod n.primeFactorsList (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  simpa only [Nat.prod_primeFactorsList hn] using h

lemma pseudo_log_pow_two (n : ℕ) :
    (((2 : ℕ) ^ n).primeFactorsList.map Nat.primeCounting).sum = n := by
  have hp : Nat.primeCounting 2 = 1 := by decide
  rw [Nat.prime_two.primeFactorsList_pow]
  simp [hp]

def f (n : ℕ) : ℕ := (n.primeFactorsList.map Nat.primeCounting).sum

def lenFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m = 0 then 1 else 1 + lenFuel fuel (f m)

def depth (n : ℕ) : ℕ := lenFuel (n+1) n

def tower : ℕ → ℕ
  | 0 => 1
  | j+1 => 2^tower j

lemma f_lt {n : ℕ} (h : n ≠ 0) : f n < n := pseudo_log_lt h
lemma f_pow (n : ℕ) : f (2^n) = n := pseudo_log_pow_two n
lemma f_lower {n : ℕ} (hn : 1 < n) : 0 < f n := by
  by_contra h
  have hz : f n = 0 := by omega
  have hb := pseudo_log_bound n
  change n ≤ 2 ^ f n at hb
  rw [hz] at hb
  simp at hb
  omega

lemma fuel_eq (n fuel : ℕ) (h : n < fuel) : lenFuel fuel n = depth n := by
  induction n using Nat.strong_induction_on generalizing fuel with
  | h n ih =>
    rcases fuel with _ | fuel
    · omega
    by_cases hn : n = 0
    · subst n; simp [depth, lenFuel]
    · have hl := f_lt hn
      have h1 := ih (f n) hl fuel (by omega)
      have h2 := ih (f n) hl n (by omega)
      simp only [depth, lenFuel, if_neg hn] at h1 h2 ⊢
      rw [h1, h2]

lemma depth_zero : depth 0 = 1 := by simp [depth, lenFuel]
lemma depth_step {n : ℕ} (hn : n ≠ 0) : depth n = 1 + depth (f n) := by
  change lenFuel (n + 1) n = 1 + depth (f n)
  simp only [lenFuel, if_neg hn]
  rw [fuel_eq (f n) n (f_lt hn)]

lemma depth_one : depth 1 = 2 := by
  have hf : f 1 = 0 := by simp [f]
  rw [depth_step (by decide), hf, depth_zero]

lemma tower_pos (k : ℕ) : 0 < tower k := by
  cases k with
  | zero => simp [tower]
  | succ k => simp [tower]

lemma tower_depth (k : ℕ) : depth (tower k) = k + 2 := by
  induction k with
  | zero => simp [tower, depth_one]
  | succ k ih =>
    rw [tower, depth_step (by simp), f_pow, ih]
    omega

lemma depth_pos (n : ℕ) : 0 < depth n := by
  cases n with
  | zero => simp [depth_zero]
  | succ n => simp [depth, lenFuel]

lemma depth_ge_two {n : ℕ} (hn : 0 < n) : 2 ≤ depth n := by
  rw [depth_step (by omega)]
  have := depth_pos (f n)
  omega

lemma depth_bound {n : ℕ} (hn : 0 < n) : n ≤ tower (depth n - 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1, depth_one, tower]
    · have hgt : 1 < n := by omega
      have hflt := f_lt (by omega : n ≠ 0)
      have hfpos := f_lower hgt
      have hrec := ih (f n) hflt hfpos
      have hdepth := depth_step (by omega : n ≠ 0)
      have hfdepth := depth_ge_two hfpos
      have heq : depth n - 2 = (depth (f n) - 2) + 1 := by omega
      have hn_bound := pseudo_log_bound n
      change n ≤ 2 ^ f n at hn_bound
      calc
        n ≤ 2 ^ f n := hn_bound
        _ ≤ 2 ^ tower (depth (f n) - 2) := Nat.pow_le_pow_right (by decide) hrec
        _ = tower (depth n - 2) := by rw [heq, tower]

lemma lastPos : ∀ k : ℕ, 2 ≤ k →
    depth (tower (k - 2)) = k ∧ ∀ n : ℕ, 1 ≤ n → depth n = k → n ≤ tower (k - 2) := by
  intro k hk
  constructor
  · rw [tower_depth]; omega
  · intro n hn heq
    simpa [heq] using depth_bound hn

end TW

namespace Ish

open Real Chebyshev TW

lemma pi_lt_of_prime {m r : ℕ} (hr : r.Prime) (h : m < r) :
    Nat.primeCounting m + 1 ≤ Nat.primeCounting r := by
  have h1 : Nat.primeCounting r = Nat.count Nat.Prime r + 1 := by
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hr]
  have h2 : Nat.primeCounting m ≤ Nat.count Nat.Prime r := by
    simp only [Nat.primeCounting, Nat.primeCounting']
    exact Nat.count_monotone _ (by omega)
  omega

lemma pi_two_mul {m : ℕ} (hm : 1 ≤ m) : Nat.primeCounting m + 1 ≤ Nat.primeCounting (2 * m) := by
  obtain ⟨r, hr, hmr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  exact (pi_lt_of_prime hr hmr).trans (Nat.monotone_primeCounting hr2)

lemma theta_le_add {a b : ℕ} (hab : a ≤ b) :
    θ (b : ℝ) ≤ θ (a : ℝ) + ((Nat.primeCounting b : ℝ) - Nat.primeCounting a) * Real.log b := by
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log]
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
  rw [← Finset.sum_sdiff hsub]
  have hcard : ((Nat.primesLE b \ Nat.primesLE a).card : ℝ) =
      (Nat.primeCounting b : ℝ) - Nat.primeCounting a := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    simp
  have hle : ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, Real.log p ≤
      (Nat.primesLE b \ Nat.primesLE a).card • Real.log b := by
    apply Finset.sum_le_card_nsmul
    intro p hp
    have h1 := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    have h2 := Nat.two_le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast h1)
  rw [nsmul_eq_mul, hcard] at hle
  linarith

lemma real_ineq (x : ℝ) (hx : 20000 ≤ x) :
    Real.log (x + 1) + 3 * Real.sqrt x * Real.log x < x * Real.log 2 / 3 := by
  have ht0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have htt : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have ht141 : 141 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← htt]
    rw [Real.log_mul (by positivity) (by positivity)]; ring
  have hlog1 : Real.log (x + 1) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hL2a := Real.log_two_gt_d9
  have hL2b := Real.log_two_lt_d9
  have hlogt : Real.log (Real.sqrt x) ≤ 8 * Real.log 2 + Real.sqrt x / 256 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 256 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256:ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [hlogx] at hlog1 ⊢
  set t := Real.sqrt x
  set L := Real.log t
  have key : (2 + 6 * t) * L ≤ (2 + 6 * t) * (8 * Real.log 2 + t / 256 - 1) :=
    mul_le_mul_of_nonneg_left hlogt (by positivity)
  have e1 : Real.log 2 * (17 + 48 * t) ≤ 0.6931471808 * (17 + 48 * t) :=
    mul_le_mul_of_nonneg_right hL2b.le (by positivity)
  have e2 : 0.6931471803 * (t * t) ≤ Real.log 2 * (t * t) :=
    mul_le_mul_of_nonneg_right hL2a.le (by positivity)
  have e3 : 0 ≤ (t - 141) * t := mul_nonneg (by linarith) ht0
  have hx' : x * Real.log 2 / 3 = Real.log 2 * (t * t) / 3 := by rw [← htt]; ring
  rw [hx']
  nlinarith

lemma ish_large {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpm : p ≤ m) (hX : 20000 ≤ p * m) :
    Nat.primeCounting p + Nat.primeCounting m ≤ Nat.primeCounting (p * m) := by
  by_contra hcon
  push Not at hcon
  have hpi := prime_count_lt hp
  have hmono : Nat.primeCounting m ≤ Nat.primeCounting (p * m) :=
    Nat.monotone_primeCounting (Nat.le_mul_of_pos_left m (by omega))
  have hdN : Nat.primeCounting (p * m) - Nat.primeCounting m ≤ p := by omega
  have hd : ((Nat.primeCounting (p * m) : ℝ) - Nat.primeCounting m) ≤ (p : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hdN
    rw [Nat.cast_sub hmono] at this
    exact this
  set x : ℝ := ((p * m : ℕ) : ℝ) with hxdef
  have hx : (20000 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hX
  have hsq : (p : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : p * p ≤ p * m := Nat.mul_le_mul_left p hpm
    rw [hxdef]; exact_mod_cast (by nlinarith : p ^ 2 ≤ p * m)
  have h1 := theta_le_add (show m ≤ p * m from Nat.le_mul_of_pos_left m (by omega))
  have h2 := theta_le_log4_mul_x (show (0 : ℝ) ≤ m by positivity)
  have h3 := theta_ge (p * m)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h4 : ((Nat.primeCounting (p * m) : ℝ) - Nat.primeCounting m) * Real.log x ≤
      Real.sqrt x * Real.log x :=
    mul_le_mul_of_nonneg_right (hd.trans hsq) hlogx
  have h3m : (3 : ℝ) * m ≤ x := by
    rw [hxdef]; exact_mod_cast (Nat.mul_le_mul_right m hp3)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : (3 : ℝ) * m * Real.log 2 ≤ x * Real.log 2 := mul_le_mul_of_nonneg_right h3m hL2.le
  have hreal := real_ineq x hx
  rw [← hxdef] at h1 h3
  rw [hlog4] at h2
  nlinarith


def CL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 157, 181, 199, 229, 263, 293, 337, 389, 449,
  509, 587, 677, 773, 887, 1021, 1181, 1367, 1583, 1831, 2113, 2447, 2837, 3271, 3793, 4397, 5099, 5903,
  6841, 7933, 9199, 10667, 12373, 14347, 16633, 19289, 22369]

def cc (i : ℕ) : ℕ := CL.getD i 0

def okP (p : ℕ) : Prop := ∀ i < 70, p * cc i < 20000 →
    i + Nat.primeCounting p < 70 ∧ cc (i + Nat.primeCounting p) ≤ p * cc i

instance (p : ℕ) : Decidable (okP p) := by unfold okP; infer_instance

def goodP (p : ℕ) : Prop := p.Prime → 3 ≤ p → okP p

instance (p : ℕ) : Decidable (goodP p) := by unfold goodP; infer_instance

lemma cc_mono : ∀ i < 69, cc i < cc (i + 1) := by decide +kernel

lemma cc_check : ∀ p < 142, goodP p := by decide +kernel

lemma cc_prime_small : ∀ i < 34, (cc i).Prime := by decide +kernel

lemma cc_prime : ∀ i < 70, (cc i).Prime := by
  intro i hi
  by_cases h34 : i < 34
  · exact cc_prime_small i h34
  · interval_cases i <;> norm_num [cc, CL]

lemma cc_zero : cc 0 = 2 := rfl

lemma cc_last : cc 69 = 22369 := rfl

lemma exists_idx (m : ℕ) (h0 : 2 ≤ m) (h1 : m < cc 69) :
    ∃ i, i + 1 < 70 ∧ cc i ≤ m ∧ m < cc (i + 1) := by
  have hex : ∃ j, m < cc j := ⟨69, h1⟩
  classical
  let j := Nat.find hex
  have hj : m < cc j := Nat.find_spec hex
  have hj69 : j ≤ 69 := Nat.find_min' hex h1
  have hj0 : j ≠ 0 := by
    intro h
    rw [h, cc_zero] at hj
    omega
  refine ⟨j - 1, by omega, ?_, ?_⟩
  · have := Nat.find_min hex (show j - 1 < j by omega)
    omega
  · rw [show j - 1 + 1 = j by omega]; exact hj

lemma chain_pi (m i : ℕ) (hi1 : m < cc (i + 1)) :
    ∀ k, i + (k + 1) < 70 → Nat.primeCounting m + (k + 1) ≤ Nat.primeCounting (cc (i + (k + 1))) := by
  intro k
  induction k with
  | zero =>
    intro h
    exact pi_lt_of_prime (cc_prime _ h) hi1
  | succ k ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := pi_lt_of_prime (cc_prime _ h) (cc_mono (i + (k + 1)) (by omega))
    omega

lemma ish_small {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpm : p ≤ m) (hX : p * m < 20000) :
    Nat.primeCounting p + Nat.primeCounting m ≤ Nat.primeCounting (p * m) := by
  have hp142 : p < 142 := by nlinarith
  have hm : m < cc 69 := by rw [cc_last]; nlinarith
  obtain ⟨i, hi, hci, hmi⟩ := exists_idx m (by omega) hm
  have hchk := cc_check p hp142 hp hp3 i (by omega) (by nlinarith)
  have hk : 1 ≤ Nat.primeCounting p := by
    have := pi_lt_of_prime (m := 0) hp (by omega)
    simpa using this
  obtain ⟨hlen, hle⟩ := hchk
  have h := chain_pi m i hmi (Nat.primeCounting p - 1) (by omega)
  rw [show Nat.primeCounting p - 1 + 1 = Nat.primeCounting p by omega] at h
  have h2 : Nat.primeCounting (cc (i + Nat.primeCounting p)) ≤ Nat.primeCounting (p * m) :=
    Nat.monotone_primeCounting (hle.trans (Nat.mul_le_mul_left p hci))
  omega

lemma ish {p m : ℕ} (hp : p.Prime) (hpm : p ≤ m) :
    Nat.primeCounting p + Nat.primeCounting m ≤ Nat.primeCounting (p * m) := by
  by_cases h2 : p = 2
  · subst h2
    have h := pi_two_mul (m := m) (by omega)
    have : Nat.primeCounting 2 = 1 := by decide
    omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hX : 20000 ≤ p * m
    · exact ish_large hp hp3 hpm hX
    · exact ish_small hp hp3 hpm (by omega)

lemma f_le_pi : ∀ n, f n ≤ Nat.primeCounting n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · simp [f]
    · simp [f]
    · have hfn : f (k + 2) = Nat.primeCounting (Nat.minFac (k + 2)) + f ((k + 2) / Nat.minFac (k + 2)) := by
        simp [f, Nat.primeFactorsList_add_two]
      set p := Nat.minFac (k + 2) with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ k + 2 := Nat.minFac_dvd (k + 2)
      set m := (k + 2) / p with hmdef
      have hnm : k + 2 = p * m := (Nat.mul_div_cancel' hdvd).symm
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h] at hnm; omega
        · exact h
      have hmlt : m < k + 2 := by
        rw [hnm]; have := hp.two_le; nlinarith
      rcases Nat.lt_or_ge m 2 with hm1 | hm2
      · have hm1' : m = 1 := by omega
        have hf1 : f m = 0 := by rw [hm1']; simp [f]
        rw [hfn, hf1, hnm, hm1', mul_one]; omega
      · have hpm : p ≤ m := by
          have h1 : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
          have h2 : Nat.minFac m ∣ k + 2 := (Nat.minFac_dvd m).trans (by rw [hnm]; exact Dvd.intro_left p rfl)
          have h3 : p ≤ Nat.minFac m := Nat.minFac_le_of_dvd h1.two_le h2
          have h4 : Nat.minFac m ≤ m := Nat.minFac_le (by omega)
          omega
        have h1 := ih m hmlt
        have h2 := ish hp hpm
        rw [hfn, show k + 1 + 1 = p * m by omega]
        omega

end Ish

namespace Cnt

open TW

/-- The n with A056239(n) = m, for m up to 16 (sorted; lists computed outside Lean and checked
below in both directions). -/
def L : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | 2 => [3, 4]
  | 3 => [5, 6, 8]
  | 4 => [7, 9, 10, 12, 16]
  | 5 => [11, 14, 15, 18, 20, 24, 32]
  | 6 => [13, 21, 22, 25, 27, 28, 30, 36, 40, 48, 64]
  | 7 => [17, 26, 33, 35, 42, 44, 45, 50, 54, 56, 60, 72, 80, 96, 128]
  | 8 => [19, 34, 39, 49, 52, 55, 63, 66, 70, 75, 81, 84, 88, 90, 100, 108, 112, 120, 144, 160,
    192, 256]
  | 9 => [23, 38, 51, 65, 68, 77, 78, 98, 99, 104, 105, 110, 125, 126, 132, 135, 140, 150, 162,
    168, 176, 180, 200, 216, 224, 240, 288, 320, 384, 512]
  | 10 => [29, 46, 57, 76, 85, 91, 102, 117, 121, 130, 136, 147, 154, 156, 165, 175, 189, 196, 198,
    208, 210, 220, 225, 243, 250, 252, 264, 270, 280, 300, 324, 336, 352, 360, 400, 432, 448, 480,
    576, 640, 768, 1024]
  | 11 => [31, 58, 69, 92, 95, 114, 119, 143, 152, 153, 170, 182, 195, 204, 231, 234, 242, 245,
    260, 272, 275, 294, 297, 308, 312, 315, 330, 350, 375, 378, 392, 396, 405, 416, 420, 440, 450,
    486, 500, 504, 528, 540, 560, 600, 648, 672, 704, 720, 800, 864, 896, 960, 1152, 1280, 1536,
    2048]
  | 12 => [37, 62, 87, 115, 116, 133, 138, 169, 171, 184, 187, 190, 228, 238, 255, 273, 286, 304,
    306, 325, 340, 343, 351, 363, 364, 385, 390, 408, 441, 462, 468, 484, 490, 495, 520, 525, 544,
    550, 567, 588, 594, 616, 624, 625, 630, 660, 675, 700, 729, 750, 756, 784, 792, 810, 832, 840,
    880, 900, 972, 1000, 1008, 1056, 1080, 1120, 1200, 1296, 1344, 1408, 1440, 1600, 1728, 1792,
    1920, 2304, 2560, 3072, 4096]
  | 13 => [41, 74, 93, 124, 145, 161, 174, 207, 209, 221, 230, 232, 266, 276, 285, 338, 342, 357,
    368, 374, 380, 425, 429, 455, 456, 459, 476, 510, 539, 546, 572, 585, 605, 608, 612, 650, 680,
    686, 693, 702, 726, 728, 735, 770, 780, 816, 825, 875, 882, 891, 924, 936, 945, 968, 980, 990,
    1040, 1050, 1088, 1100, 1125, 1134, 1176, 1188, 1215, 1232, 1248, 1250, 1260, 1320, 1350, 1400,
    1458, 1500, 1512, 1568, 1584, 1620, 1664, 1680, 1760, 1800, 1944, 2000, 2016, 2112, 2160, 2240,
    2400, 2592, 2688, 2816, 2880, 3200, 3456, 3584, 3840, 4608, 5120, 6144, 8192]
  | 14 => [43, 82, 111, 148, 155, 186, 203, 247, 248, 253, 261, 289, 290, 322, 345, 348, 399, 414,
    418, 442, 460, 464, 475, 507, 513, 532, 552, 561, 570, 595, 637, 676, 684, 714, 715, 736, 748,
    760, 765, 819, 847, 850, 858, 910, 912, 918, 952, 975, 1020, 1029, 1053, 1078, 1089, 1092,
    1144, 1155, 1170, 1210, 1216, 1224, 1225, 1300, 1323, 1360, 1372, 1375, 1386, 1404, 1452, 1456,
    1470, 1485, 1540, 1560, 1575, 1632, 1650, 1701, 1750, 1764, 1782, 1848, 1872, 1875, 1890, 1936,
    1960, 1980, 2025, 2080, 2100, 2176, 2187, 2200, 2250, 2268, 2352, 2376, 2430, 2464, 2496, 2500,
    2520, 2640, 2700, 2800, 2916, 3000, 3024, 3136, 3168, 3240, 3328, 3360, 3520, 3600, 3888, 4000,
    4032, 4224, 4320, 4480, 4800, 5184, 5376, 5632, 5760, 6400, 6912, 7168, 7680, 9216, 10240,
    12288, 16384]
  | 15 => [47, 86, 123, 164, 185, 217, 222, 279, 296, 299, 310, 319, 323, 372, 406, 435, 483, 494,
    496, 506, 522, 575, 578, 580, 621, 627, 644, 663, 665, 690, 696, 798, 828, 833, 836, 845, 855,
    884, 920, 928, 935, 950, 1001, 1014, 1026, 1064, 1071, 1104, 1122, 1140, 1190, 1274, 1275,
    1287, 1331, 1352, 1365, 1368, 1377, 1428, 1430, 1472, 1496, 1520, 1530, 1617, 1625, 1638, 1694,
    1700, 1715, 1716, 1755, 1815, 1820, 1824, 1836, 1904, 1925, 1950, 2040, 2058, 2079, 2106, 2156,
    2178, 2184, 2205, 2288, 2310, 2340, 2420, 2432, 2448, 2450, 2475, 2600, 2625, 2646, 2673, 2720,
    2744, 2750, 2772, 2808, 2835, 2904, 2912, 2940, 2970, 3080, 3120, 3125, 3150, 3264, 3300, 3375,
    3402, 3500, 3528, 3564, 3645, 3696, 3744, 3750, 3780, 3872, 3920, 3960, 4050, 4160, 4200, 4352,
    4374, 4400, 4500, 4536, 4704, 4752, 4860, 4928, 4992, 5000, 5040, 5280, 5400, 5600, 5832, 6000,
    6048, 6272, 6336, 6480, 6656, 6720, 7040, 7200, 7776, 8000, 8064, 8448, 8640, 8960, 9600,
    10368, 10752, 11264, 11520, 12800, 13824, 14336, 15360, 18432, 20480, 24576, 32768]
  | 16 => [53, 94, 129, 172, 205, 246, 259, 328, 333, 341, 361, 370, 377, 391, 434, 444, 465, 558,
    592, 598, 609, 620, 638, 646, 725, 741, 744, 759, 783, 805, 812, 867, 870, 931, 966, 988, 992,
    1012, 1035, 1044, 1045, 1105, 1150, 1156, 1160, 1183, 1197, 1242, 1254, 1288, 1309, 1326, 1330,
    1380, 1392, 1425, 1521, 1539, 1573, 1596, 1656, 1666, 1672, 1683, 1690, 1710, 1768, 1785, 1840,
    1856, 1870, 1900, 1911, 2002, 2028, 2052, 2125, 2128, 2142, 2145, 2208, 2244, 2275, 2280, 2295,
    2380, 2401, 2457, 2541, 2548, 2550, 2574, 2662, 2695, 2704, 2730, 2736, 2754, 2856, 2860, 2925,
    2944, 2992, 3025, 3040, 3060, 3087, 3159, 3234, 3250, 3267, 3276, 3388, 3400, 3430, 3432, 3465,
    3510, 3630, 3640, 3648, 3672, 3675, 3808, 3850, 3900, 3969, 4080, 4116, 4125, 4158, 4212, 4312,
    4356, 4368, 4375, 4410, 4455, 4576, 4620, 4680, 4725, 4840, 4864, 4896, 4900, 4950, 5103, 5200,
    5250, 5292, 5346, 5440, 5488, 5500, 5544, 5616, 5625, 5670, 5808, 5824, 5880, 5940, 6075, 6160,
    6240, 6250, 6300, 6528, 6561, 6600, 6750, 6804, 7000, 7056, 7128, 7290, 7392, 7488, 7500, 7560,
    7744, 7840, 7920, 8100, 8320, 8400, 8704, 8748, 8800, 9000, 9072, 9408, 9504, 9720, 9856, 9984,
    10000, 10080, 10560, 10800, 11200, 11664, 12000, 12096, 12544, 12672, 12960, 13312, 13440,
    14080, 14400, 15552, 16000, 16128, 16896, 17280, 17920, 19200, 20736, 21504, 22528, 23040,
    25600, 27648, 28672, 30720, 36864, 40960, 49152, 65536]
  | _ => []

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

lemma PL_spec : ∀ i < 16, (PL.getD i 0).Prime ∧ Nat.count Nat.Prime (PL.getD i 0) = i := by
  decide +kernel

lemma nth_PL {i : ℕ} (hi : i < 16) : Nat.nth Nat.Prime i = PL.getD i 0 := by
  obtain ⟨hp, hc⟩ := PL_spec i hi
  conv_lhs => rw [← hc]
  exact Nat.nth_count hp

def closA (m : ℕ) : Prop := ∀ j < m, ∀ n ∈ L j, PL.getD (m - 1 - j) 0 * n ∈ L m

instance (m : ℕ) : Decidable (closA m) := by unfold closA; infer_instance

def closB (m : ℕ) : Prop :=
  1 ≤ m → ∀ n ∈ L m, ∃ j < m, ∃ n' ∈ L j, n = PL.getD (m - 1 - j) 0 * n'

instance (m : ℕ) : Decidable (closB m) := by unfold closB; infer_instance

def chainL (m : ℕ) : Prop := List.IsChain (· < ·) (L m)

instance (m : ℕ) : Decidable (chainL m) := by unfold chainL; infer_instance

lemma hA : ∀ m < 17, closA m := by decide +kernel

lemma hB : ∀ m < 17, closB m := by decide +kernel

lemma hC : ∀ m < 17, chainL m := by decide +kernel

lemma L_zero : L 0 = [1] := rfl

lemma f_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : f (a * b) = f a + f b := by
  unfold f
  rw [((Nat.perm_primeFactorsList_mul ha hb).map _).sum_eq, List.map_append, List.sum_append]

lemma f_prime {p : ℕ} (hp : p.Prime) : f p = Nat.primeCounting p := by
  simp [f, Nat.primeFactorsList_prime hp]

lemma pi_nth (i : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime i) = i + 1 := by
  have h := Nat.primeCounting'_nth_eq i
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.prime_nth_prime,
    if_true] at h ⊢
  omega

lemma count_eq {p : ℕ} (hp : p.Prime) : Nat.primeCounting p - 1 = Nat.count Nat.Prime p := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]

lemma L_char : ∀ m ≤ 16, ∀ n, n ∈ L m ↔ 1 ≤ n ∧ f n = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm n
    rcases m with _ | m
    · rw [L_zero, List.mem_singleton]
      constructor
      · rintro rfl; simp [f]
      · rintro ⟨h1, h2⟩
        by_contra hne
        have := f_lower (by omega : 1 < n)
        omega
    · constructor
      · intro hn
        obtain ⟨j, hj, n', hn', rfl⟩ := hB (m + 1) (by omega) (by omega) n hn
        obtain ⟨h1, h2⟩ := (ih j hj (by omega) n').mp hn'
        have hq := nth_PL (show m + 1 - 1 - j < 16 by omega)
        have hqp : (PL.getD (m + 1 - 1 - j) 0).Prime := by
          rw [← hq]; exact Nat.prime_nth_prime _
        refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hqp.ne_zero (by omega)), ?_⟩
        rw [f_mul hqp.ne_zero (by omega), f_prime hqp, ← hq, pi_nth, h2]
        omega
      · rintro ⟨h1, h2⟩
        have hn2 : 2 ≤ n := by
          by_contra h
          have h1' : n = 1 := by omega
          subst h1'
          simp [f] at h2
        have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
        have hnm : n = Nat.minFac n * (n / Nat.minFac n) :=
          (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
        have hn'0 : n / Nat.minFac n ≠ 0 := by
          intro h
          rw [h] at hnm
          omega
        have hf := f_mul hp.ne_zero hn'0
        rw [← hnm, f_prime hp] at hf
        have hpi1 : 1 ≤ Nat.primeCounting (Nat.minFac n) := by
          have := Ish.pi_lt_of_prime (m := 0) hp hp.pos
          simpa using this
        have hmem := hA (m + 1) (by omega) (f (n / Nat.minFac n)) (by omega) (n / Nat.minFac n)
          ((ih _ (by omega) (by omega) _).mpr ⟨Nat.one_le_iff_ne_zero.mpr hn'0, rfl⟩)
        have hidx : m + 1 - 1 - f (n / Nat.minFac n) = Nat.primeCounting (Nat.minFac n) - 1 := by
          omega
        rw [hidx, ← nth_PL (by omega), count_eq hp, Nat.nth_count hp, ← hnm] at hmem
        exact hmem

lemma D2 : {n : ℕ | 1 ≤ n ∧ depth n = 2} = {n : ℕ | n ∈ [1]} := by
  ext n
  simp only [Set.mem_ofPred_eq, List.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have hf := f_lower (by omega : 1 < n)
    have h3 := depth_step (by omega : n ≠ 0)
    have h4 := depth_ge_two hf
    omega
  · rintro rfl
    exact ⟨le_refl 1, depth_one⟩

lemma D_succ (k : ℕ) (hk : 2 ≤ k) (T : List ℕ) (hT : {n : ℕ | 1 ≤ n ∧ depth n = k} = {n | n ∈ T})
    (h16 : ∀ m ∈ T, m ≤ 16) : {n : ℕ | 1 ≤ n ∧ depth n = k + 1} = {n | n ∈ T.flatMap L} := by
  have hTm : ∀ m, m ∈ T ↔ 1 ≤ m ∧ depth m = k := by
    intro m
    have := congrArg (fun U : Set ℕ => m ∈ U) hT
    simpa using this.symm
  ext n
  simp only [Set.mem_ofPred_eq, List.mem_flatMap]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := depth_step (by omega : n ≠ 0)
    have hfn : 1 ≤ f n := by
      by_contra h0
      have h0' : f n = 0 := by omega
      rw [h0', depth_zero] at h3
      omega
    have hmem : f n ∈ T := (hTm (f n)).mpr ⟨hfn, by omega⟩
    exact ⟨f n, hmem, (L_char (f n) (h16 _ hmem) n).mpr ⟨h1, rfl⟩⟩
  · rintro ⟨m, hm, hn⟩
    obtain ⟨h1, h2⟩ := (L_char m (h16 m hm) n).mp hn
    obtain ⟨_, h4⟩ := (hTm m).mp hm
    refine ⟨h1, ?_⟩
    rw [depth_step (by omega : n ≠ 0), h2, h4]
    omega

lemma nodup_succ (T : List ℕ) (hT : T.Nodup) (h16 : ∀ m ∈ T, m ≤ 16) : (T.flatMap L).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun m hm => ?_, ?_⟩
  · exact (hC m (by have := h16 m hm; omega)).pairwise.nodup
  · refine List.Pairwise.imp_of_mem ?_ hT
    intro a b ha hb hab x hxa hxb
    have e1 := ((L_char a (h16 a ha) x).mp hxa).2
    have e2 := ((L_char b (h16 b hb) x).mp hxb).2
    exact hab (e1.symm.trans e2)

lemma ncard_list (T : List ℕ) (hT : T.Nodup) : Set.ncard {n : ℕ | n ∈ T} = T.length := by
  have : {n : ℕ | n ∈ T} = ↑T.toFinset := by
    ext n
    simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hT]

def T2 : List ℕ := [1]
def T3 : List ℕ := T2.flatMap L
def T4 : List ℕ := T3.flatMap L
def T5 : List ℕ := T4.flatMap L
def T6 : List ℕ := T5.flatMap L

lemma T_small : (∀ m ∈ T2, m ≤ 16) ∧ (∀ m ∈ T3, m ≤ 16) ∧ (∀ m ∈ T4, m ≤ 16) ∧
    (∀ m ∈ T5, m ≤ 16) := by decide +kernel

lemma T_len : T2.length = 1 ∧ T3.length = 1 ∧ T4.length = 2 ∧ T5.length = 8 ∧
    T6.length = 435 := by decide +kernel

lemma counts : Set.ncard {n : ℕ | 1 ≤ n ∧ depth n = 2} = 1 ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ depth n = 3} = 1 ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ depth n = 4} = 2 ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ depth n = 5} = 8 ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ depth n = 6} = 435 := by
  obtain ⟨c2, c3, c4, c5, c6⟩ := T_len
  obtain ⟨s2, s3, s4, s5⟩ := T_small
  have n2 : T2.Nodup := List.nodup_singleton 1
  have n3 : T3.Nodup := nodup_succ T2 n2 s2
  have n4 : T4.Nodup := nodup_succ T3 n3 s3
  have n5 : T5.Nodup := nodup_succ T4 n4 s4
  have n6 : T6.Nodup := nodup_succ T5 n5 s5
  have e2 : {n : ℕ | 1 ≤ n ∧ depth n = 2} = {n | n ∈ T2} := D2
  have e3 : {n : ℕ | 1 ≤ n ∧ depth n = 3} = {n | n ∈ T3} := D_succ 2 (le_refl 2) T2 e2 s2
  have e4 : {n : ℕ | 1 ≤ n ∧ depth n = 4} = {n | n ∈ T4} := D_succ 3 (by norm_num) T3 e3 s3
  have e5 : {n : ℕ | 1 ≤ n ∧ depth n = 5} = {n | n ∈ T5} := D_succ 4 (by norm_num) T4 e4 s4
  have e6 : {n : ℕ | 1 ≤ n ∧ depth n = 6} = {n | n ∈ T6} := D_succ 5 (by norm_num) T5 e5 s5
  rw [e2, e3, e4, e5, e6, ncard_list T2 n2, ncard_list T3 n3, ncard_list T4 n4, ncard_list T5 n5,
    ncard_list T6 n6]
  exact ⟨c2, c3, c4, c5, c6⟩

end Cnt

namespace First

open TW

lemma x_succ (j : ℕ) : OMA.S_oeis_a082090_c2.A007097 (j + 1) =
    Nat.nth Nat.Prime (OMA.S_oeis_a082090_c2.A007097 j - 1) := rfl

lemma x_pos (j : ℕ) : 1 ≤ OMA.S_oeis_a082090_c2.A007097 j := by
  cases j with
  | zero => exact le_refl 1
  | succ j =>
    rw [x_succ]
    exact (Nat.prime_nth_prime _).one_lt.le

lemma depth_x (j : ℕ) : depth (OMA.S_oeis_a082090_c2.A007097 j) = j + 2 := by
  induction j with
  | zero => exact depth_one
  | succ j ih =>
    rw [x_succ, depth_step (Nat.prime_nth_prime _).ne_zero, Cnt.f_prime (Nat.prime_nth_prime _),
      Cnt.pi_nth, Nat.sub_add_cancel (x_pos j), ih]
    omega

lemma x_le (k : ℕ) : ∀ n, 1 ≤ n → depth n = k + 2 → OMA.S_oeis_a082090_c2.A007097 k ≤ n := by
  induction k with
  | zero => intro n hn _; exact hn
  | succ k ih =>
    intro n hn hd
    have hn2 : 2 ≤ n := by
      by_contra h
      have h1 : n = 1 := by omega
      rw [h1, depth_one] at hd
      omega
    have hfpos := f_lower (by omega : 1 < n)
    have hstep := depth_step (by omega : n ≠ 0)
    have h1 := ih (f n) hfpos (by omega)
    have h2 : Nat.nth Nat.Prime (OMA.S_oeis_a082090_c2.A007097 k - 1) ≤
        Nat.nth Nat.Prime (f n - 1) :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    have h3 : Nat.nth Nat.Prime (f n - 1) < n + 1 := by
      apply Nat.nth_lt_of_lt_count
      have := Ish.f_le_pi n
      change f n - 1 < Nat.primeCounting n
      omega
    rw [x_succ]
    omega

end First

theorem OMA.solution : type_of% @OMA.S_oeis_a082090_c2.main := by
  have hfuel : ∀ i n, OMA.S_oeis_a082090_c2.lenFuel i n = TW.lenFuel i n := by
    intro i
    induction i with
    | zero => intro n; rfl
    | succ i ih =>
      intro n
      simp only [OMA.S_oeis_a082090_c2.lenFuel, TW.lenFuel, OMA.S_oeis_a082090_c2.A056239, TW.f, ih]
  have htower : ∀ i, OMA.S_oeis_a082090_c2.tower i = TW.tower i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp [OMA.S_oeis_a082090_c2.tower, TW.tower, ih]
  have hA : ∀ n, OMA.S_oeis_a082090_c2.A082090 n = TW.depth n := by
    intro n
    simp only [OMA.S_oeis_a082090_c2.A082090, hfuel, TW.depth]
  simp only [hA, htower]
  refine ⟨?_, TW.lastPos, Cnt.counts⟩
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact ⟨First.depth_x j, First.x_le j⟩
