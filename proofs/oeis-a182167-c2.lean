import OMAStatements.S_oeis_a182167_c2

/-!
对每个固定的 R，所有充分长的前缀中都有至少 R+1 个不同的值比 0 更常见。
取 d = 12 · 2^i，则 d 整除 F_d。沿素数倍数 d·p 得到 F_d 的计数下界。
另一方面，若 n 整除 F_n，且素数 p > 5 整除 n，则 p 与其首次出现指标 r 互素，
且 p·r 整除 n。由此估计所有零值的计数，再在同一前缀上作比较。

Zero eventually falls below every fixed number of leading ranks.
For each positive d dividing F_d, the value F_d occurs at d*p for every
sufficiently large prime p. The count of zeros is o(N / log N).
The upper bound below uses the divisor sum for log n and a convergent
series over the least indices of apparition of primes.
-/

open Finset Filter Real
open ArithmeticFunction hiding log
open OMA.S_oeis_a182167_c2

namespace A182167
noncomputable section

private lemma binet {K : Type} [Field K] (x y : K)
    (hx : x ^ 2 = 1 + x) (hy : y ^ 2 = 1 + y) (n : ℕ) :
    (Nat.fib n : K) * (x - y) = x ^ n - y ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    rw [Nat.fib_add_two, Nat.cast_add, add_mul, ih, ih', pow_add x n 2, pow_add y n 2, hx, hy,
      pow_succ, pow_succ]
    ring

/-- Frobenius gives F_(dp) = ±F_d modulo p, without choosing a sign. -/
private lemma fib_prime {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (d : ℕ) :
    p ∣ Nat.fib (d*p) - Nat.fib d ∨ p ∣ Nat.fib (d*p) + Nat.fib d := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have hchar : CharP K p := inferInstance
  have h₂ : (2 : K) ≠ 0 := by
    have : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (CharP.cast_eq_zero_iff K p 2).mp this
  have h₅ : (5 : K) ≠ 0 := by
    have : ¬p ∣ 5 := Nat.not_dvd_of_pos_of_lt (by decide) h5
    simpa using mt (CharP.cast_eq_zero_iff K p 5).mp this
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < 2)
  let x := (1 + s) / 2
  let y := (1 - s) / 2
  have hxx : 2 * x = 1 + s := mul_div_cancel₀ _ h₂
  have hyy : 2 * y = 1 - s := mul_div_cancel₀ _ h₂
  have hx : x ^ 2 = 1 + x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
    linear_combination (2*x - 1 + s) * hxx + hs
  have hy : y ^ 2 = 1 + y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
    linear_combination (2*y - 1 - s) * hyy + hs
  have hd : (x - y) ^ 2 = 5 := by
    have hxy : x - y = s := by
      apply mul_left_cancel₀ h₂
      linear_combination hxx - hyy
    rw [hxy, hs]
  have hpow (n : ℕ) : (n : K) ^ p = n := map_natCast (frobenius K p) n
  have he : (Nat.fib (d*p) : K) * (x - y) =
      (Nat.fib d : K) * (x - y) ^ p := by
    rw [binet x y hx hy, pow_mul, pow_mul, ← sub_pow_char, ← binet x y hx hy,
      mul_pow, hpow]
  have he2 : (Nat.fib (d*p) : K) ^ 2 = (Nat.fib d : K) ^ 2 := by
    have h := congrArg (fun z : K => z ^ 2) he
    rw [mul_pow, mul_pow, hd, ← pow_mul, mul_comm p 2, pow_mul, hd,
      show (5 : K) ^ p = 5 by simpa using hpow 5] at h
    exact mul_right_cancel₀ h₅ h
  have hle : Nat.fib d ≤ Nat.fib (d*p) := Nat.fib_mono (Nat.le_mul_of_pos_right d hp.pos)
  apply hp.dvd_mul.mp
  rw [← CharP.cast_eq_zero_iff K p, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add]
  linear_combination he2

/-- For a self-divisor d, the congruence lifts from p to dp. -/
private lemma at_multiple {d p : ℕ} (hd : 0 < d) (hs : d ∣ Nat.fib d)
    (hp : p.Prime) (hb : 2 * Nat.fib d + d + 5 < p) :
    a (d*p) = Nat.fib d := by
  have hc := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hd (by omega : d < p))).symm
  have hdv := hs.trans (Nat.fib_dvd d (d*p) (dvd_mul_right _ _))
  have hbig := Nat.le_mul_of_pos_left p hd
  have hlt : Nat.fib d < d*p := by omega
  unfold a
  rcases fib_prime hp (by omega) d with h | h
  · have hm : Nat.fib d ≡ Nat.fib (d*p) [MOD d*p] :=
      (Nat.modEq_iff_dvd' (Nat.fib_mono (Nat.le_mul_of_pos_right _ hp.pos))).mpr
        (hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hdv hs) h)
    rw [show Nat.fib (d*p) % (d*p) = Nat.fib d from
      Eq.trans hm.symm (Nat.mod_eq_of_lt hlt)]
    omega
  · have hm := hc.mul_dvd_of_dvd_of_dvd (dvd_add hdv hs) h
    have ha : Nat.fib (d*p) + Nat.fib d ≡ (d*p - Nat.fib d) + Nat.fib d [MOD d*p] := by
      rw [Nat.sub_add_cancel hlt.le]
      exact hm.modEq_zero_nat.trans (dvd_refl (d*p)).zero_modEq_nat
    have hb' := Nat.fib_pos.mpr hd
    have hrem : Nat.fib (d*p) % (d*p) = d*p - Nat.fib d :=
      Eq.trans (Nat.ModEq.add_right_cancel Nat.ModEq.rfl ha)
        (Nat.mod_eq_of_lt (by omega : d*p - Nat.fib d < d*p))
    rw [hrem]
    omega

/-- 使 p 整除 F_r 的最小正指标 r。在实际计数中 n 自身给出存在性。 -/
private def entry (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 0 < n ∧ p ∣ Nat.fib n then Nat.find h else 0

private lemma entry_spec {p : ℕ} (h : 0 < entry p) : p ∣ Nat.fib (entry p) := by
  classical
  unfold entry at *
  split at h <;> rename_i he
  · rw [dif_pos he]
    exact (Nat.find_spec he).2
  · omega

private lemma entry_dvd {p n : ℕ} (hn : 0 < n) (hd : p ∣ Nat.fib n) :
    0 < entry p ∧ entry p ∣ n := by
  classical
  have he : ∃ m : ℕ, 0 < m ∧ p ∣ Nat.fib m := ⟨n, hn, hd⟩
  unfold entry
  rw [dif_pos he]
  obtain ⟨hpos, hdv⟩ := Nat.find_spec he
  refine ⟨hpos, Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left _ hpos) ?_)⟩
  apply Nat.find_min' he
  exact ⟨Nat.gcd_pos_of_pos_left _ hpos, by rw [Nat.fib_gcd]; exact Nat.dvd_gcd hdv hd⟩

private def modulus (d : ℕ) := if d.Prime then d * entry d else d

private lemma modulus_dvd {n d : ℕ} (hn : 0 < n) (hs : n ∣ Nat.fib n)
    (hd : d ∣ n) (h5 : 5 < d) : modulus d ∣ n := by
  unfold modulus
  split <;> rename_i hp
  · obtain ⟨hpos, hr⟩ := entry_dvd hn (hd.trans hs)
    refine (hp.coprime_iff_not_dvd.mpr ?_).mul_dvd_of_dvd_of_dvd hd hr
    rintro ⟨k, hk⟩
    rw [mul_comm] at hk
    have hk0 : 0 < k := Nat.pos_of_mul_pos_right (hk ▸ hpos : 0 < k*d)
    have hf := entry_spec hpos
    rw [hk] at hf
    have hfk : d ∣ Nat.fib k := by
      rcases fib_prime hp h5 k with h | h
      · have hle := Nat.fib_mono (Nat.le_mul_of_pos_right k hp.pos)
        simpa [Nat.sub_sub_self hle] using Nat.dvd_sub hf h
      · exact (Nat.dvd_add_right hf).mp h
    have hle := Nat.le_of_dvd hk0 (entry_dvd hk0 hfk).2
    rw [hk] at hle
    exact (lt_mul_of_one_lt_right hk0 hp.one_lt).not_ge hle
  · exact hd

private lemma log_fib_le (r : ℕ) : log (Nat.fib r) ≤ (r : ℝ) := by
  have hb : Nat.fib r ≤ 2 ^ r := by
    induction r using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih ih' =>
      rw [Nat.fib_add_two, pow_succ, pow_succ]
      rw [pow_succ] at ih'
      omega
  rcases r.eq_zero_or_pos with h | h
  · simp [h]
  have hl : (Nat.fib r : ℝ) ≤ 2 ^ r := by exact_mod_cast hb
  apply (log_le_log (Nat.cast_pos.mpr (Nat.fib_pos.mpr h)) hl).trans
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])

private def smallTerm (p : ℕ) : ℝ :=
  if p ∈ (Nat.fib (entry p)).divisors then vonMangoldt p / (entry p : ℝ)^3 else 0

private lemma small_nonneg (p : ℕ) : 0 ≤ smallTerm p := by
  unfold smallTerm
  split
  · exact div_nonneg vonMangoldt_nonneg (by positivity)
  · exact le_rfl

/-- Group the primes of small entry index by that index. The sum of Λ
over *all* divisors of F_r is log F_r, at most r. -/
private lemma small_summable : Summable smallTerm := by
  have ht := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  refine summable_of_sum_le (fun p => small_nonneg p) (c := ∑' r : ℕ, 1 / (r : ℝ)^2) ?_
  intro s
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image entry) (g := entry)
    (fun i hi => mem_image_of_mem entry hi) smallTerm]
  refine le_trans ?_ (ht.sum_le_tsum (s.image entry) (fun i _ => by positivity))
  refine sum_le_sum fun r _ => ?_
  let u := s.filter (fun p => entry p = r)
  calc
    ∑ p ∈ u, smallTerm p =
        ∑ p ∈ u.filter (fun p => p ∈ (Nat.fib r).divisors), vonMangoldt p / (r : ℝ)^3 := by
          rw [sum_filter (s := u) (fun p => p ∈ (Nat.fib r).divisors)]
          exact sum_congr rfl fun p hp => by
            unfold smallTerm
            rw [(mem_filter.mp hp).2]
    _ ≤ ∑ p ∈ (Nat.fib r).divisors, vonMangoldt p / (r : ℝ)^3 := by
          apply sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
          exact fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity)
    _ ≤ 1 / (r : ℝ)^2 := by
          rw [← sum_div, vonMangoldt_sum]
          apply (div_le_div_of_nonneg_right (log_fib_le r) (by positivity : 0 ≤ (r : ℝ)^3)).trans
          rcases r.eq_zero_or_pos with h | h
          · simp [h]
          · have : 0 < (r : ℝ) := by positivity
            exact le_of_eq (by field_simp)

private lemma large_estimate {p r : ℕ} (hp : 0 < p) (hr : p < r^2) :
    log (p : ℝ) / ((p : ℝ) * r) ≤ 4 * (1 / (p : ℝ) ^ (5/4 : ℝ)) := by
  have hp' : 0 < (p : ℝ) := by positivity
  have h : (p : ℝ) ^ (1/2 : ℝ) ≤ r := by
    rw [← sqrt_eq_rpow, sqrt_le_iff]
    exact ⟨by positivity, by exact_mod_cast hr.le⟩
  calc
    _ ≤ ((p : ℝ) ^ (1/4 : ℝ) / (1/4)) / ((p : ℝ) * (p : ℝ) ^ (1/2 : ℝ)) := by
      apply le_trans (div_le_div_of_nonneg_right
        (log_le_rpow_div hp'.le (by norm_num : (0:ℝ) < 1/4)) (by positivity))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left h hp'.le)
    _ = _ := by
      field_simp
      rw [← Real.rpow_add hp', show (1:ℝ)/4 + 5/4 = 1 + 1/2 by norm_num,
        Real.rpow_add hp', Real.rpow_one]

private def weight (d : ℕ) : ℝ := vonMangoldt d / modulus d

private lemma weight_nonneg (d : ℕ) : 0 ≤ weight d :=
  div_nonneg vonMangoldt_nonneg (by positivity)

/-- 对素数 p，若 r² ≤ p 就按 r 分组求和，若 r² > p 就用 4 / p^(5/4) 控制该项。 -/
private lemma weight_summable : Summable weight := by
  have hn : Summable (fun d : ℕ => (if d.Prime then 0 else vonMangoldt d) / (d : ℝ)) := by
    refine (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr fun n => ?_
    simp [vonMangoldt.residueClass, Set.indicator, Subsingleton.elim (n : ZMod 1) 0]
  have hg := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 5/4)).mul_left 4
  refine ((hn.add hg).add small_summable).of_nonneg_of_le weight_nonneg fun d => ?_
  have h₁ : 0 ≤ (if d.Prime then 0 else vonMangoldt d) / (d : ℝ) :=
    div_nonneg (by split <;> simp) (by positivity)
  have h₂ : 0 ≤ 4 * (1 / (d : ℝ) ^ (5 / 4 : ℝ)) := by positivity
  have h₃ := small_nonneg d
  unfold weight modulus
  by_cases hp : d.Prime
  · rw [if_pos hp, Nat.cast_mul]
    rcases (entry d).eq_zero_or_pos with he | he
    · rw [he, Nat.cast_zero, mul_zero, div_zero]
      exact add_nonneg (add_nonneg h₁ h₂) h₃
    rcases lt_or_ge d (entry d ^ 2) with h | h
    · apply le_trans _ (le_add_of_le_of_nonneg (le_add_of_nonneg_left h₁) h₃)
      rw [vonMangoldt_apply_prime hp]
      exact large_estimate hp.pos h
    · apply le_trans _ (le_add_of_nonneg_left (add_nonneg h₁ h₂))
      unfold smallTerm
      rw [if_pos (Nat.mem_divisors.mpr ⟨entry_spec he, (Nat.fib_pos.mpr he).ne'⟩)]
      apply div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
      rw [pow_succ]
      gcongr
      exact_mod_cast h
  · rw [if_neg hp, if_neg hp]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right h₂) h₃

private def zeros (N : ℕ) := (Icc 1 N).filter (fun n => a n = 0)

private lemma zero_spec {N n : ℕ} (hn : n ∈ zeros N) :
    0 < n ∧ n ≤ N ∧ n ∣ Nat.fib n := by
  obtain ⟨hi, h⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  refine ⟨hl, hu, Nat.dvd_of_mod_eq_zero ?_⟩
  have := Nat.mod_lt (Nat.fib n) hl
  unfold a at h
  omega

private lemma tail {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset ℕ, range 6 ⊆ s ∧ ∀ u : Finset ℕ, ∑ d ∈ u \ s, weight d ≤ ε := by
  have hev : ∀ᶠ s : Finset ℕ in atTop, (∑' d, weight d) - ε < ∑ d ∈ s, weight d :=
    weight_summable.hasSum.eventually (lt_mem_nhds (sub_lt_self _ he))
  obtain ⟨s, hs, ht⟩ := ((eventually_ge_atTop (range 6)).and hev).exists
  refine ⟨s, hs, fun u => ?_⟩
  have hu := weight_summable.sum_le_tsum (s ∪ (u \ s)) (fun i _ => weight_nonneg i)
  rw [sum_union disjoint_sdiff] at hu
  linarith

private lemma log_one {N n : ℕ} (hn : n ∈ zeros N) {s : Finset ℕ} (hs : range 6 ⊆ s) :
    log (n : ℝ) ≤ (∑ d ∈ s, vonMangoldt d) +
      ∑ d ∈ range (N+1) \ s, if modulus d ∣ n then vonMangoldt d else 0 := by
  obtain ⟨hpos, hub, hdv⟩ := zero_spec hn
  rw [← vonMangoldt_sum, ← sum_filter_add_sum_filter_not n.divisors (fun d => d ∈ s)]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
      (fun _ _ _ => vonMangoldt_nonneg)
  · rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro d hd
    obtain ⟨hm, hns⟩ := mem_filter.mp hd
    have hdn := (Nat.mem_divisors.mp hm).1
    have h5 : 5 < d := by
      by_contra! hc
      exact hns (hs (mem_range.mpr (by omega)))
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd hpos hdn).trans hub)), hns⟩,
      modulus_dvd hpos hdv hdn h5⟩

private lemma count_multiples (N d : ℕ) :
    (∑ n ∈ zeros N, if modulus d ∣ n then vonMangoldt d else 0) ≤ (N : ℝ) * weight d := by
  have hc : ((zeros N).filter (fun n => modulus d ∣ n)).card ≤ N / modulus d := by
    rw [← Nat.card_multiples']
    apply card_le_card
    intro n hn
    obtain ⟨hz, hm⟩ := mem_filter.mp hn
    obtain ⟨hpos, hle, _⟩ := zero_spec hz
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpos.ne', hm⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hc).trans (Nat.cast_div_le (α := ℝ))) vonMangoldt_nonneg) ?_
  unfold weight
  exact le_of_eq (by ring)

/-- 交换求和次序后，有限部分对每个零值贡献至多 C，其余部分合计至多 εN。 -/
private lemma log_sum_bound {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ zeros N, log (n : ℝ) ≤
      ((zeros N).card : ℝ) * C + (N : ℝ) * ε := by
  obtain ⟨s, hs, ht⟩ := tail he
  refine ⟨∑ d ∈ s, vonMangoldt d, fun N => ?_⟩
  apply (sum_le_sum fun n hn => log_one hn hs).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
  apply add_le_add le_rfl
  apply (sum_le_sum fun d _ => count_multiples N d).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (ht _) (by positivity)

/-- Replacing log n by log N costs a constant per term and an arbitrarily
small multiple of N, by summing log(N/(K n²)) ≤ N/(K n²). -/
private lemma log_replace {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 0 < K) :
    ((zeros N).card : ℝ) * log (N : ℝ) ≤
      ((zeros N).card : ℝ) * log K + 2 * (∑ n ∈ zeros N, log (n : ℝ)) +
        (N : ℝ) / K * (∑' n : ℕ, 1 / (n : ℝ)^2) := by
  have hpt (n : ℕ) (hn : n ∈ zeros N) :
      log (N : ℝ) ≤ log K + 2 * log (n : ℝ) + (N : ℝ) / K * (1 / (n : ℝ)^2) := by
    have hh := (zero_spec hn).1
    have h := log_le_self (show 0 ≤ (N : ℝ) / (K * (n : ℝ)^2) by positivity)
    rw [log_div (by positivity) (by positivity), log_mul hK.ne' (by positivity), log_pow,
      Nat.cast_ofNat, ← div_div] at h
    rw [mul_one_div]
    linarith
  have hu := sum_le_sum hpt
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← mul_sum] at hu
  refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _
    (fun i _ => by positivity)

private lemma zeros_sparse {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (freq 0 N : ℝ) * log (N : ℝ) ≤ ε * N := by
  obtain ⟨C, hC⟩ := log_sum_bound (show 0 < ε / 8 by positivity)
  let T := ∑' n : ℕ, 1 / (n : ℝ)^2
  let K := (|T| + 1) / (ε / 4)
  have hK : 0 < K := by unfold K; positivity
  have hT : T / K ≤ ε / 4 := by
    rw [div_le_iff₀ hK, show ε / 4 * K = |T| + 1 by
      unfold K; exact mul_div_cancel₀ _ (by positivity)]
    linarith [le_abs_self T]
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2 * (log K + 2 * C)), eventually_gt_atTop 0]
    with N hlog hN
  have ha := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (zeros N).card)
  have hb : (N : ℝ) / K * T ≤ (N : ℝ) * (ε / 4) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    gcongr
  have hc := log_replace hN hK
  change ((zeros N).card : ℝ) * log (N : ℝ) ≤ ε * N
  change ((zeros N).card : ℝ) * log (N : ℝ) ≤
    ((zeros N).card : ℝ) * log K + 2 * (∑ n ∈ zeros N, log (n : ℝ)) + (N : ℝ) / K * T at hc
  linarith only [ha, hb, hc, hC N]

private lemma prime_hits {d : ℕ} (hd : 0 < d) (hs : d ∣ Nat.fib d) (N : ℕ) :
    (N / d).primeCounting ≤ freq (Nat.fib d) N + (2 * Nat.fib d + d + 6) := by
  let B := 2 * Nat.fib d + d + 6
  let s := (N/d).primesLE
  have hc : (s \ range B).card ≤ freq (Nat.fib d) N := by
    unfold freq
    refine card_le_card_of_injOn (fun p => d * p) ?_ (fun _ _ _ _ h => Nat.mul_left_cancel hd h)
    intro p hp
    obtain ⟨hm, hb⟩ := mem_sdiff.mp hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hm
    have hlarge : 2 * Nat.fib d + d + 5 < p := by
      simp only [mem_range, B] at hb
      omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hprime.pos, ?_⟩,
      at_multiple hd hs hprime hlarge⟩
    exact (Nat.mul_le_mul_left d hle).trans (Nat.mul_div_le N d)
  have hh := card_le_card_sdiff_add_card (s := s) (t := range B)
  rw [card_range] at hh
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact hh.trans (Nat.add_le_add_right hc B)

private lemma log_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, log (m : ℝ) ≤ ε * m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (isLittleO_log_id_atTop.bound he)]
    with m hm
  simpa [Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg m)] using hm

private lemma primes_lower (B : ℕ) :
    ∀ᶠ m : ℕ in atTop, (m : ℝ) / 4 + B * log (m : ℝ) ≤
      (m.primeCounting : ℝ) * log (m : ℝ) := by
  have h1 := log_small (by norm_num : (0:ℝ) < 1/8)
  have h2 := log_small (show 0 < 1 / (8 * ((B : ℝ) + 1)) by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp h1
  filter_upwards [eventually_ge_atTop M, h2, eventually_ge_atTop 1] with m hm hb hm1
  have ha := hM (m+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at ha
  have hc : ((B : ℝ) + 1) * log (m : ℝ) ≤ (m : ℝ) / 8 := by
    apply (mul_le_mul_of_nonneg_left hb (show 0 ≤ (B : ℝ) + 1 by positivity)).trans
    exact le_of_eq (by field_simp)
  have hd : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have he : (5/8 : ℝ) * m ≤ (m : ℝ) * log 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
  have hf := (Chebyshev.psi_ge m).trans (Chebyshev.psi_le_primeCounting_mul_log m)
  linarith only [ha, hc, hd, he, hf, log_natCast_nonneg m]

private lemma beats_zero {d : ℕ} (hd : 0 < d) (hs : d ∣ Nat.fib d) :
    ∀ᶠ N : ℕ in atTop, freq 0 N < freq (Nat.fib d) N := by
  let B := 2 * Nat.fib d + d + 6
  have hdiv : Tendsto (fun N : ℕ => N / d) atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    exact (eventually_ge_atTop (m*d)).mono fun _ h => (Nat.le_div_iff_mul_le hd).mpr h
  have hz := zeros_sparse (show 0 < 1 / (16 * (d : ℝ)) by positivity)
  filter_upwards [hz, hdiv.eventually (primes_lower B), hdiv.eventually_gt_atTop 0]
    with N hN hp hm
  let m := N / d
  change 0 < m at hm
  have hmn : m ≤ N := Nat.div_le_self _ _
  have hnm : N < (m+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hbound : (N : ℝ) ≤ 2 * (m : ℝ) * d := by
    exact_mod_cast (hnm.le.trans (Nat.mul_le_mul_right d (by omega : m + 1 ≤ 2*m)))
  have hu : (freq 0 N : ℝ) * log (m : ℝ) ≤ (m : ℝ) / 8 := by
    calc
      _ ≤ (freq 0 N : ℝ) * log (N : ℝ) := by
        gcongr
      _ ≤ _ := hN
      _ ≤ 1 / (16 * (d : ℝ)) * (2 * m * d) := by gcongr
      _ = _ := by field_simp; norm_num
  by_contra! h
  have hv : m.primeCounting ≤ freq 0 N + B :=
    (prime_hits hd hs N).trans (Nat.add_le_add_right h _)
  have hw : (m.primeCounting : ℝ) * log (m : ℝ) ≤
      ((freq 0 N : ℝ) + B) * log (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (log_natCast_nonneg _)
  have hm' : (0:ℝ) < m := by positivity
  change (m : ℝ) / 4 + B * log (m : ℝ) ≤ (m.primeCounting : ℝ) * log (m : ℝ) at hp
  linarith only [hu, hw, hp, hm']

/-- Starting at 12, doubling preserves the self-divisibility property. -/
private def idx (i : ℕ) : ℕ := 12 * 2 ^ i

private lemma idx_ge (i : ℕ) : 2 ≤ idx i :=
  le_trans (by decide : 2 ≤ 12) (Nat.le_mul_of_pos_right 12 (by positivity))

private lemma idx_double (i : ℕ) : idx (i+1) = 2 * idx i := by
  unfold idx
  rw [pow_succ]
  ring

private lemma idx_self (i : ℕ) : idx i ∣ Nat.fib (idx i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have he : 2 ∣ idx i := dvd_mul_of_dvd_left (by decide : 2 ∣ 12) _
    rw [idx_double, Nat.fib_two_mul, mul_comm 2 (idx i)]
    exact Nat.mul_dvd_mul ih (Nat.dvd_sub (dvd_mul_right _ _) (he.trans ih))

private lemma distinct_values : Function.Injective (fun i => Nat.fib (idx i)) := by
  apply StrictMono.injective
  refine strictMono_nat_of_lt_succ fun i => ?_
  apply (Nat.fib_lt_fib (idx_ge i)).mpr
  rw [idx_double]
  have := idx_ge i
  omega

theorem zero_rank (R : ℕ) : ∀ᶠ N : ℕ in atTop, R < ahead 0 N := by
  have hall : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range (R+1),
      Nat.fib (idx i) ≤ N ∧ freq 0 N < freq (Nat.fib (idx i)) N := by
    apply (eventually_all_finset _).mpr
    intro i _
    have := idx_ge i
    exact (eventually_ge_atTop _).and (beats_zero (by omega) (idx_self i))
  filter_upwards [hall] with N hN
  let s := (range (R+1)).image (fun i => Nat.fib (idx i))
  have hc : s.card = R+1 := by
    unfold s
    rw [card_image_of_injective _ distinct_values, card_range]
  apply Nat.lt_of_succ_le
  rw [Nat.succ_eq_add_one, ← hc]
  unfold ahead
  apply card_le_card
  intro k hk
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hN i hi).1), (hN i hi).2⟩

end
end A182167

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a182167_c2.main) := by
  intro h
  obtain ⟨R, hR⟩ := (h 0).mpr ⟨0, Nat.fib_zero.symm⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp (A182167.zero_rank R)
  obtain ⟨N, hN, hr⟩ := hR M
  exact (hM N hN).not_ge hr
