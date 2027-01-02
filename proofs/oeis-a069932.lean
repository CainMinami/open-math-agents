import OMAStatements.S_oeis_a069932

/-
For A069932, double count the multiples of each totient in its truncated interval.
The positive limit is Landau’s reciprocal-totient constant (1900).
See Bordellès and Cloitre, J. Integer Seq. 16 (2013), Article 13.6.3, p. 1.
The pinned target requests existence. The summable witness below is its Euler-product expansion.
-/

namespace TotientMean
open Finset Filter Topology

noncomputable def weight (p : ℕ) : ℝ := if p.Prime then ((p-1 : ℕ) : ℝ)⁻¹ else 0
noncomputable def w (s : Finset ℕ) : ℝ := ∏ p ∈ s, weight p
def den (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
noncomputable def coeff (s : Finset ℕ) : ℝ := w s / den s

lemma weight_nn (p : ℕ) : 0 ≤ weight p := by unfold weight; split <;> positivity
lemma w_nn (s : Finset ℕ) : 0 ≤ w s := prod_nonneg fun p _ ↦ weight_nn p
lemma coeff_nn (s : Finset ℕ) : 0 ≤ coeff s := div_nonneg (w_nn s) (Nat.cast_nonneg _)

lemma coeff_sum : Summable coeff := by
  have h (p : ℕ) : 0 ≤ weight p / p := div_nonneg (weight_nn p) p.cast_nonneg
  refine (summable_finsetProd_of_summable_nonneg h (.of_nonneg_of_le h (fun p ↦ ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2))).congr fun s ↦ by
      simp [coeff,w,den,prod_div_distrib]
  unfold weight
  split
  next hp =>
    have : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [Nat.cast_pred hp.pos, inv_eq_one_div, div_div, mul_one_div,
      div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  next => simp

lemma zero_term {k : ℕ} (hk : 0 < k) (s : Finset ℕ) (hs : s ∉ k.primeFactors.powerset) :
    (if den s ∣ k then w s else 0) = 0 := by
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  obtain ⟨p, hp, hq⟩ := not_subset.mp (mt mem_powerset.mpr hs)
  exact prod_eq_zero hp (if_neg fun hr ↦
    hq (Nat.mem_primeFactors.mpr ⟨hr, (dvd_prod_of_mem id hp).trans h, hk.ne'⟩))

lemma expand_all {k : ℕ} (hk : 0 < k) :
    (k:ℝ)/k.totient = ∑' s : Finset ℕ, if den s ∣ k then w s else 0 := by
  have h := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors k)
  push_cast at h
  rw [tsum_eq_sum (zero_term hk), h, div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hk.ne'),
    ← prod_inv_distrib, sum_congr rfl fun s hs ↦ if_pos (show den s ∣ k from
      (prod_dvd_prod_of_subset s _ id (mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd k))]
  unfold w
  rw [← prod_one_add]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp := Nat.prime_of_mem_primeFactors hp
  have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have : (p:ℝ) - 1 ≠ 0 := by linarith
  simp [weight, hp, Nat.cast_pred hp.pos]
  field_simp
  ring

lemma swap (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Ioc 0 n, (k:ℝ)/k.totient * f k) = ∑' s, w s * ∑ k ∈ Ioc 0 n, (if den s ∣ k then f k else 0) := by
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [Summable.tsum_finsetSum]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [expand_all (mem_Ioc.mp hk).1, ← tsum_mul_right]
    simp_rw [ite_mul, zero_mul]
  · intro k hk
    simpa only [ite_mul, zero_mul] using
      (summable_of_ne_finset_zero (zero_term (mem_Ioc.mp hk).1)).mul_right (f k)

lemma hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma hbound (n d : ℕ) : (harmonic (n/d) : ℝ) ≤ 1 + Real.log n := by
  refine (harmonic_le_one_add_log _).trans (add_le_add_right ?_ 1)
  rcases (n/d).eq_zero_or_pos with h | h
  · simp [h, Real.log_natCast_nonneg]
  · exact Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr (Nat.div_le_self n d))

lemma hratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (harmonic (n / d) : ℝ) / Real.log n) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ 1 - Real.log d / Real.log n) (h := fun n : ℕ ↦ 1 + 1 / Real.log n)
  · simpa using (hlog.const_div_atTop (Real.log d)).const_sub 1
  · simpa using (hlog.const_div_atTop 1).const_add 1
  all_goals filter_upwards [hlog.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
  · have h := Real.log_le_log (Nat.cast_pos.mpr hn0) (Nat.cast_le (α := ℝ).mpr
      ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d))).le)
    push_cast at h
    rw [Real.log_mul (by positivity) (by positivity)] at h
    rw [one_sub_div hn.ne']
    gcongr
    have := log_add_one_le_harmonic (n/d)
    push_cast at this
    linarith
  · rw [one_add_div hn.ne']
    gcongr
    linarith [hbound n d]

lemma weighted_multiples (n d : ℕ) :
    (∑ k ∈ Ioc 0 n, if d ∣ k then (k:ℝ)⁻¹ else 0) = (harmonic (n/d) : ℝ)/d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top n.zero_le, ih, Nat.succ_div]
    split_ifs with h
    · have e : (((n/d : ℕ):ℝ)+1)*d = n+1 := by
        exact_mod_cast Nat.succ_div_of_dvd h ▸ Nat.div_mul_cancel h
      rw [harmonic_succ]
      push_cast
      rw [← e, mul_inv]
      ring
    · simp

lemma raw_multiples (n d : ℕ) :
    (∑ k ∈ Ioc 0 n, if d ∣ k then (1:ℝ) else 0) = (n/d : ℕ) := by
  rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

lemma recip_expand (n : ℕ) :
    (∑ k ∈ Ioc 0 n, (k.totient:ℝ)⁻¹) = ∑' s, coeff s * (harmonic (n/den s):ℝ) := by
  calc
    _ = ∑ k ∈ Ioc 0 n, (k:ℝ)/k.totient * (k:ℝ)⁻¹ := sum_congr rfl fun k hk ↦ by
      have := (mem_Ioc.mp hk).1.ne'
      field_simp
    _ = _ := by
      rw [swap]
      exact tsum_congr fun s ↦ by rw [weighted_multiples]; unfold coeff; ring

lemma raw_bound (n : ℕ) :
    (∑ k ∈ Ioc 0 n, (k:ℝ)/k.totient) ≤ n * ∑' s, coeff s := by
  have h := swap n fun _ ↦ 1
  simp only [mul_one, raw_multiples] at h
  have hle (s) : w s * ((n / den s : ℕ) : ℝ) ≤ n * coeff s :=
    (mul_le_mul_of_nonneg_left Nat.cast_div_le (w_nn s)).trans_eq (by unfold coeff; ring)
  rw [h, ← tsum_mul_left]
  exact (Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (w_nn s) (Nat.cast_nonneg _)) hle
    (coeff_sum.mul_left _)).tsum_le_tsum hle (coeff_sum.mul_left _)

lemma count_real (n : ℕ) :
    (∑ t ∈ Icc 1 n, (OMA.S_oeis_a069932.a t : ℝ)) =
       ∑ k ∈ Ioc 0 n, (((n/k.totient : ℕ):ℝ)-(((k-1)/k.totient:ℕ):ℝ)) := by
  simp only [OMA.S_oeis_a069932.a, natCast_card_filter]
  rw [sum_comm' (t' := Ioc 0 n) (s' := fun k ↦ Ioc (k-1) n) (by simp; omega)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [eq_sub_iff_add_eq', ← raw_multiples, ← raw_multiples]
  exact sum_Ioc_consecutive _ (Nat.zero_le _) (by have := mem_Ioc.mp hk; omega)

lemma reciprocal_limit :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Ioc 0 n, (k.totient:ℝ)⁻¹)/Real.log n)
      atTop (𝓝 (∑' s, coeff s)) := by
  have hf (s) : Tendsto (fun n : ℕ ↦ coeff s * ((harmonic (n/den s):ℝ)/Real.log n)) atTop (𝓝 (coeff s)) := by
    by_cases hd : den s = 0
    · simp [coeff,hd]
    · simpa using (hratio _ (Nat.pos_of_ne_zero hd)).const_mul (coeff s)
  have ht := tendsto_tsum_of_dominated_convergence (coeff_sum.mul_right 2) hf (by
    filter_upwards [hlog.eventually_ge_atTop 1] with n hn s
    have hh : 0 ≤ (harmonic (n/den s):ℝ) := Rat.cast_nonneg.mpr (sum_nonneg fun _ _ ↦ by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg (coeff_nn s) (div_nonneg hh (by linarith)))]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by linarith)).mpr (by linarith [hbound n (den s)])) (coeff_nn s))
  refine ht.congr fun n ↦ ?_
  rw [recip_expand, ← tsum_div_const]
  simp only [mul_div_assoc]

end TotientMean

open TotientMean Finset Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a069932.main := by
  let C := ∑' s, coeff s
  refine ⟨C, coeff_sum.tsum_pos coeff_nn ∅ (by simp [coeff, w, den]), ?_⟩
  have hF := reciprocal_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hF.sub (hlog.const_div_atTop (1+C))) hF
  all_goals
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hL : 0 < Real.log n := Real.log_pos (Nat.one_lt_cast.mpr hn)
    have hn0 : (0:ℝ) < n := by positivity
    rw [count_real, ← div_div _ (n:ℝ)]
  · rw [← sub_div]
    gcongr
    rw [le_div_iff₀ hn0]
    have h := sum_le_sum (s := Ioc 0 n) fun k _ ↦ show
        (n:ℝ)*(k.totient:ℝ)⁻¹ - 1 - k/k.totient ≤ ((n/k.totient : ℕ):ℝ) - (((k-1)/k.totient : ℕ):ℝ) by
      have h1 := Nat.sub_one_lt_floor ((n:ℝ)/k.totient)
      rw [Nat.floor_div_eq_div, div_eq_mul_inv] at h1
      have h2 : (((k-1)/k.totient : ℕ):ℝ) ≤ k/k.totient :=
        (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le k 1))).trans Nat.cast_div_le
      linarith
    simp [sum_sub_distrib, ← mul_sum] at h ⊢
    linarith [raw_bound n]
  · gcongr
    rw [div_le_iff₀' hn0, mul_sum]
    exact sum_le_sum fun k _ ↦ (sub_le_self _ (Nat.cast_nonneg _)).trans Nat.cast_div_le
