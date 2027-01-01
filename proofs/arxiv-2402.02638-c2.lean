import OMAStatements.S_arxiv_2402_02638_c2

namespace OMA_2402_02638_c2_Proof

open OMA.S_arxiv_2402_02638_c2 MeasureTheory Filter Topology

-- =====================================================================
-- Section 1: Gamma lower bounds, Mittag-Leffler convergence & derivatives
-- =====================================================================

private lemma exists_gamma_pos_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1 ≤ x → c * ((Nat.floor x - 1).factorial : ℝ) ≤ Real.Gamma x := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc (1 : ℝ) 2) :=
    fun x hx => (Real.differentiableAt_Gamma (fun m => by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num⟩ hcont
  have hc_pos : 0 < Real.Gamma x0 := Real.Gamma_pos_of_pos (by linarith [hx0.1])
  refine ⟨Real.Gamma x0, hc_pos, ?_⟩
  have hind : ∀ k : ℕ, ∀ y ∈ Set.Icc (1 : ℝ) 2,
      Real.Gamma x0 * (k.factorial : ℝ) ≤ Real.Gamma (y + (k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Nat.cast_zero, add_zero]
      exact hmin hy
    | succ k ih =>
      intro y hy
      have hyk_ne : y + (k : ℝ) ≠ 0 := by linarith [hy.1]
      have hrec : Real.Gamma (y + ((k + 1 : ℕ) : ℝ)) = (y + (k : ℝ)) * Real.Gamma (y + (k : ℝ)) := by
        rw [show y + ((k + 1 : ℕ) : ℝ) = (y + (k : ℝ)) + 1 by push_cast; ring,
          Real.Gamma_add_one hyk_ne]
      rw [hrec, Nat.factorial_succ, Nat.cast_mul]
      calc Real.Gamma x0 * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
          = ((k + 1 : ℕ) : ℝ) * (Real.Gamma x0 * (k.factorial : ℝ)) := by ring
        _ ≤ (y + (k : ℝ)) * Real.Gamma (y + (k : ℝ)) :=
            mul_le_mul (by push_cast; linarith [hy.1]) (ih y hy) (by positivity) (by linarith [hy.1])
  intro x hx
  have hf1 : 1 ≤ Nat.floor x := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have := Nat.lt_floor_add_one x; rw [h0] at this; norm_num at this; linarith
  set k := Nat.floor x - 1 with hk_def
  have hk_eq : (k : ℝ) + 1 = (Nat.floor x : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hf1)
  have hy_mem : x - (k : ℝ) ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨by have := Nat.floor_le (by linarith : 0 ≤ x); linarith,
     by have := Nat.lt_floor_add_one x; linarith⟩
  have := hind k (x - (k : ℝ)) hy_mem
  rwa [sub_add_cancel] at this

private lemma summable_pow_div_Gamma {β ν R : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hR : 0 ≤ R) :
    Summable (fun n : ℕ => R ^ n / Real.Gamma ((n : ℝ) * β + ν)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_gamma_pos_lower_bound
  obtain ⟨q, hq⟩ := exists_nat_gt (2 / β)
  have hq_pos : 0 < q := by
    by_contra h0; push Not at h0
    have hqz : q = 0 := Nat.eq_zero_of_le_zero h0
    rw [hqz] at hq; norm_num at hq
    exact absurd hq (not_lt_of_ge (div_pos (by norm_num) hβ).le)
  have hqβ : 2 ≤ (q : ℝ) * β := ((div_lt_iff₀ hβ).mp hq).le
  set S := max R 1 with hS_def
  have hR1 : 1 ≤ S := le_max_right R 1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * q : ℝ)
  have hle_ev : ∀ n : ℕ, N0 ≤ n →
      R ^ n / Real.Gamma ((n : ℝ) * β + ν) ≤
        S ^ q * ((S ^ q) ^ (n / q) / (c * ((n / q).factorial : ℝ))) := by
    intro n hn
    have hnq_ge : 1 ≤ n / q := by
      have h1 : (2 * q : ℝ) < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hn)
      have h2 : q ≤ n := by
        have : (q : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
        exact_mod_cast this
      exact (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
    have harg_ge : ((n / q + 1 : ℕ) : ℝ) ≤ (n : ℝ) * β + ν := by
      have hdiv_r : ((n / q : ℕ) : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.div_mul_le_self n q)
      have h1 : 2 * ((n / q : ℕ) : ℝ) ≤ (n : ℝ) * β := calc
        2 * ((n / q : ℕ) : ℝ) = ((n / q : ℕ) : ℝ) * 2 := by ring
        _ ≤ ((n / q : ℕ) : ℝ) * ((q : ℝ) * β) := mul_le_mul_of_nonneg_left hqβ (by positivity)
        _ = (((n / q : ℕ) : ℝ) * (q : ℝ)) * β := by ring
        _ ≤ (n : ℝ) * β := mul_le_mul_of_nonneg_right hdiv_r hβ.le
      have hnq_r : (1 : ℝ) ≤ ((n / q : ℕ) : ℝ) := by exact_mod_cast hnq_ge
      push_cast; linarith
    have harg1 : 1 ≤ (n : ℝ) * β + ν := by
      exact le_trans (by exact_mod_cast Nat.succ_pos (n / q)) harg_ge
    have hfl : n / q ≤ Nat.floor ((n : ℝ) * β + ν) - 1 := by
      have h1 : n / q + 1 ≤ Nat.floor ((n : ℝ) * β + ν) := Nat.le_floor harg_ge
      omega
    have hgam_lb : c * ((n / q).factorial : ℝ) ≤ Real.Gamma ((n : ℝ) * β + ν) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le hfl) hc_pos.le).trans (hc _ harg1)
    have hn_le : n ≤ q + q * (n / q) := by
      have h1 := Nat.div_add_mod n q; have h2 := Nat.mod_lt n hq_pos; omega
    have hpow_ub : R ^ n ≤ S ^ q * (S ^ q) ^ (n / q) := calc
      R ^ n ≤ S ^ n := pow_le_pow_left₀ hR (le_max_left R 1) n
      _ ≤ S ^ (q + q * (n / q)) := pow_le_pow_right₀ hR1 hn_le
      _ = S ^ q * (S ^ q) ^ (n / q) := by rw [pow_add, pow_mul]
    calc R ^ n / Real.Gamma ((n : ℝ) * β + ν)
        ≤ (S ^ q * (S ^ q) ^ (n / q)) / (c * ((n / q).factorial : ℝ)) :=
          div_le_div₀ (by positivity) hpow_ub (by positivity) hgam_lb
      _ = S ^ q * ((S ^ q) ^ (n / q) / (c * ((n / q).factorial : ℝ))) := by ring
  have hsum_div : Summable (fun n : ℕ => (S ^ q) ^ (n / q) / ((n / q).factorial : ℝ)) := by
    have hbase : Summable (fun k : ℕ => (S ^ q) ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (S ^ q)
    refine summable_of_sum_range_le (c := (q : ℝ) * ∑' k : ℕ, (S ^ q) ^ k / (k.factorial : ℝ))
      (fun n => by positivity) (fun N => ?_)
    let blk : ℕ → Finset ℕ := fun k => (Finset.range q).image (fun r => q * k + r)
    have hdisj : Set.PairwiseDisjoint (Finset.range (N / q + 1) : Set ℕ) blk := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp h2
      have hk1 : (q * k₁ + r₁) / q = k₁ := by
        rw [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hr₁), add_zero]
      have hk2 : (q * k₂ + r₂) / q = k₂ := by
        rw [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hr₂), add_zero]
      exact hne (hk1.symm.trans ((congr_arg (· / q) heq.symm).trans hk2))
    have hsub : Finset.range N ⊆ (Finset.range (N / q + 1)).biUnion blk := fun n hn => by
      have hnN := Finset.mem_range.mp hn
      refine Finset.mem_biUnion.mpr ⟨n / q, Finset.mem_range.mpr (by
        have := Nat.div_le_div_right hnN.le (c := q); omega),
        Finset.mem_image.mpr ⟨n % q, Finset.mem_range.mpr (Nat.mod_lt n hq_pos),
          Nat.div_add_mod n q⟩⟩
    calc ∑ n ∈ Finset.range N, (S ^ q) ^ (n / q) / ((n / q).factorial : ℝ)
        ≤ ∑ n ∈ (Finset.range (N / q + 1)).biUnion blk,
            (S ^ q) ^ (n / q) / ((n / q).factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.range (N / q + 1), ∑ n ∈ blk k,
            (S ^ q) ^ (n / q) / ((n / q).factorial : ℝ) :=
          Finset.sum_biUnion hdisj
      _ = ∑ k ∈ Finset.range (N / q + 1), (q : ℝ) * ((S ^ q) ^ k / (k.factorial : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_image (fun r₁ _ r₂ _ h => Nat.add_left_cancel h)]
          have : ∑ r ∈ Finset.range q,
              (S ^ q) ^ ((q * k + r) / q) / (((q * k + r) / q).factorial : ℝ) =
              ∑ _r ∈ Finset.range q, (S ^ q) ^ k / (k.factorial : ℝ) :=
            Finset.sum_congr rfl fun r hr => by
              have hdiv : (q * k + r) / q = k := by
                rw [Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
              rw [hdiv]
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (q : ℝ) * ∑ k ∈ Finset.range (N / q + 1), (S ^ q) ^ k / (k.factorial : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (q : ℝ) * ∑' k : ℕ, (S ^ q) ^ k / (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (hbase.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
  have hmaj' : Summable (fun n : ℕ =>
      S ^ q * ((S ^ q) ^ (n / q) / (c * ((n / q).factorial : ℝ)))) :=
    (hsum_div.mul_left (S ^ q / c)).congr fun n => by ring
  rw [← summable_nat_add_iff N0]
  exact Summable.of_nonneg_of_le (fun n => by
    have : 0 < Real.Gamma (((n + N0 : ℕ) : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
    positivity)
    (fun n => hle_ev (n + N0) (Nat.le_add_left N0 n))
    (hmaj'.comp_injective (add_left_injective N0))

private lemma summable_mlScalar_term {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (z : ℂ) :
    Summable (fun n : ℕ => z ^ n / Complex.Gamma (↑((n : ℝ) * β + ν))) := by
  refine Summable.of_norm_bounded (summable_pow_div_Gamma hβ hν (norm_nonneg z)) fun n => ?_
  have hpos : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
  rw [norm_div, norm_pow, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos.le]

private lemma choose_mul_fac_eq_div (n k : ℕ) :
    ((n + k).factorial / n.factorial : ℕ) = k.factorial * (n + k).choose k := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
  rw [Nat.add_sub_cancel] at hc
  refine Nat.div_eq_of_eq_mul_right (Nat.factorial_pos n) ?_
  rw [← hc]; ring

private lemma summable_choose_pow_div_Gamma {β ν R : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hR : 0 ≤ R) (k : ℕ) :
    Summable (fun n : ℕ =>
      ((n + k).choose k : ℝ) * R ^ n / Real.Gamma (((n + k : ℕ) : ℝ) * β + ν)) := by
  set S := max R 1 with hS_def
  have hbase := summable_pow_div_Gamma hβ hν (show 0 ≤ S * 2 by positivity)
  refine Summable.of_nonneg_of_le (fun n => by
    have : 0 < Real.Gamma (((n + k : ℕ) : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
    positivity) (fun n => ?_) (hbase.comp_injective (add_left_injective k))
  have hch_le : ((n + k).choose k : ℝ) ≤ 2 ^ (n + k) := by
    exact_mod_cast (Nat.choose_le_two_pow (n + k) k)
  have hR_le : R ^ n ≤ S ^ (n + k) :=
    (pow_le_pow_left₀ hR (le_max_left R 1) n).trans
      (pow_le_pow_right₀ (le_max_right R 1) (Nat.le_add_right n k))
  have hg_pos : 0 < Real.Gamma (((n + k : ℕ) : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
  calc ((n + k).choose k : ℝ) * R ^ n / Real.Gamma (((n + k : ℕ) : ℝ) * β + ν)
      ≤ (2 ^ (n + k) * S ^ (n + k)) / Real.Gamma (((n + k : ℕ) : ℝ) * β + ν) := by gcongr
    _ = (S * 2) ^ (n + k) / Real.Gamma (((n + k : ℕ) : ℝ) * β + ν) := by rw [mul_pow]; ring

private lemma summable_desc_pow_div_Gamma {β ν R : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hR : 0 ≤ R) (k : ℕ) :
    Summable (fun n : ℕ =>
      (((n + k).factorial / n.factorial : ℕ) : ℝ) * R ^ n / Real.Gamma (((n + k : ℕ) : ℝ) * β + ν)) :=
  ((summable_choose_pow_div_Gamma hβ hν hR k).mul_left (k.factorial : ℝ)).congr fun n => by
    rw [choose_mul_fac_eq_div]; push_cast; ring

private lemma mlScalar_hasDerivAt_series {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (k : ℕ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ => ∑' n : ℕ, (((n + k).factorial / n.factorial : ℕ) : ℂ) * w ^ n /
        Complex.Gamma (↑(((n + k : ℕ) : ℝ) * β + ν)))
      (∑' n : ℕ, (((n + (k + 1)).factorial / n.factorial : ℕ) : ℂ) * z ^ n /
        Complex.Gamma (↑(((n + (k + 1) : ℕ) : ℝ) * β + ν))) z := by
  set R := ‖z‖ + 1 with hR_def
  have hR_pos : 0 < R := by positivity
  let g : ℕ → ℂ → ℂ := fun n w =>
    (((n + k).factorial / n.factorial : ℕ) : ℂ) * w ^ n /
      Complex.Gamma (↑(((n + k : ℕ) : ℝ) * β + ν))
  let g' : ℕ → ℂ → ℂ := fun n w =>
    match n with
    | 0 => 0
    | m + 1 => (((m + (k + 1)).factorial / m.factorial : ℕ) : ℂ) * w ^ m /
        Complex.Gamma (↑(((m + (k + 1) : ℕ) : ℝ) * β + ν))
  let u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | m + 1 => (((m + (k + 1)).factorial / m.factorial : ℕ) : ℝ) * R ^ m /
        Real.Gamma (((m + (k + 1) : ℕ) : ℝ) * β + ν)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact summable_desc_pow_div_Gamma hβ hν hR_pos.le (k + 1)
  have hhg : ∀ n w, w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g n) (g' n w) w := by
    intro n w _
    cases n with
    | zero =>
      simp only [g, g', pow_zero, mul_one]; exact hasDerivAt_const w _
    | succ m =>
      have h1 := ((hasDerivAt_pow (m + 1) w).const_mul
        (((m + 1 + k).factorial / (m + 1).factorial : ℕ) : ℂ)).div_const
        (Complex.Gamma (↑(((m + 1 + k : ℕ) : ℝ) * β + ν)))
      refine h1.congr_deriv ?_
      have hfac : (m + 1 + k).factorial / (m + 1).factorial * (m + 1) =
          (m + (k + 1)).factorial / m.factorial := by
        rw [show m + (k + 1) = m + 1 + k by omega]
        have h1' : (m + 1 + k).factorial / (m + 1).factorial * (m + 1).factorial =
            (m + 1 + k).factorial :=
          Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
        have h2' : (m + 1 + k).factorial / m.factorial * m.factorial =
            (m + 1 + k).factorial :=
          Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
        have hmul : ((m + 1 + k).factorial / (m + 1).factorial * (m + 1)) * m.factorial =
            ((m + 1 + k).factorial / m.factorial) * m.factorial := by
          calc ((m + 1 + k).factorial / (m + 1).factorial * (m + 1)) * m.factorial
              = ((m + 1 + k).factorial / (m + 1).factorial) * ((m + 1) * m.factorial) := by ring
            _ = ((m + 1 + k).factorial / (m + 1).factorial) * (m + 1).factorial := by
                rw [Nat.factorial_succ]
            _ = (m + 1 + k).factorial := h1'
            _ = ((m + 1 + k).factorial / m.factorial) * m.factorial := h2'.symm
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) hmul
      have hfac_c : (((m + 1 + k).factorial / (m + 1).factorial : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) =
          (((m + (k + 1)).factorial / m.factorial : ℕ) : ℂ) := by
        rw [show m + 1 + k = m + (k + 1) by omega] at hfac ⊢
        exact_mod_cast hfac
      simp only [g', show m + 1 + k = m + (k + 1) by omega, Nat.add_sub_cancel]
      rw [show (((m + (k + 1)).factorial / (m + 1).factorial : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * w ^ m) =
          (((m + 1 + k).factorial / (m + 1).factorial : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * w ^ m by
            rw [show m + 1 + k = m + (k + 1) by omega]; ring, hfac_c]
  have hbound : ∀ n w, w ∈ Metric.ball (0 : ℂ) R → ‖g' n w‖ ≤ u n := by
    intro n w hw
    cases n with
    | zero => simp [g', u]
    | succ m =>
      have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le
      have hpos : 0 < Real.Gamma (((m + (k + 1) : ℕ) : ℝ) * β + ν) :=
        Real.Gamma_pos_of_pos (by positivity)
      simp only [g', u, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
        Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      gcongr
  have h0 : Summable (fun n => g n 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by
      have hn0 : n ≠ 0 := by simpa using hn
      simp only [g, zero_pow hn0, mul_zero, zero_div]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hhg hbound (Metric.mem_ball_self hR_pos) h0 hz_mem
  have hts : (∑' n : ℕ, g' n z) = ∑' m : ℕ, g' (m + 1) z := by
    rw [(hu.of_norm_bounded fun n => hbound n z hz_mem).tsum_eq_zero_add]
    simp [g']
  rwa [hts] at hd

private lemma mlScalar_iteratedDeriv {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (k : ℕ) :
    ∀ z : ℂ, iteratedDeriv k (mlScalar β ν) z =
      ∑' n : ℕ, (((n + k).factorial / n.factorial : ℕ) : ℂ) * z ^ n /
        Complex.Gamma (↑(((n + k : ℕ) : ℝ) * β + ν)) := by
  induction k with
  | zero =>
    intro z
    simp [iteratedDeriv_zero, Nat.div_self (Nat.factorial_pos _), mlScalar]
  | succ k ih =>
    intro z
    rw [iteratedDeriv_succ, show iteratedDeriv k (mlScalar β ν) = _ from funext ih]
    exact (mlScalar_hasDerivAt_series hβ hν k z).deriv

private lemma mlScalar_differentiable {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) :
    Differentiable ℂ (mlScalar β ν) := fun z => by
  have hd := mlScalar_hasDerivAt_series hβ hν 0 z
  have hfn : (fun w : ℂ => ∑' n : ℕ, (((n + 0).factorial / n.factorial : ℕ) : ℂ) * w ^ n /
      Complex.Gamma (↑(((n + 0 : ℕ) : ℝ) * β + ν))) = mlScalar β ν := by
    ext w; simp [Nat.div_self (Nat.factorial_pos _), mlScalar]
  rw [hfn] at hd
  exact hd.differentiableAt

private lemma mlScalar_continuous {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) :
    Continuous (mlScalar β ν) := (mlScalar_differentiable hβ hν).continuous

private lemma mlScalar_norm_le {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖mlScalar β ν z‖ ≤ ∑' n : ℕ, R ^ n / Real.Gamma ((n : ℝ) * β + ν) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  calc ‖mlScalar β ν z‖
      ≤ ∑' n : ℕ, ‖z ^ n / Complex.Gamma (↑((n : ℝ) * β + ν))‖ :=
        norm_tsum_le_tsum_norm (summable_mlScalar_term hβ hν z).norm
    _ ≤ ∑' n : ℕ, R ^ n / Real.Gamma ((n : ℝ) * β + ν) :=
        Summable.tsum_le_tsum (fun n => by
          have hpos : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
          rw [norm_div, norm_pow, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos.le]
          gcongr) (summable_mlScalar_term hβ hν z).norm (summable_pow_div_Gamma hβ hν hR)

private lemma mlFun_continuousOn {β ν T : ℝ} {μ : ℂ} (hβ : 0 < β) (hν : 0 < ν) :
    ContinuousOn (mlFun β ν μ) (Set.Ioc 0 T) := fun τ hτ =>
  ((Complex.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_rpow_const τ (ν - 1) (Or.inl hτ.1.ne'))).mul
    ((mlScalar_continuous hβ hν).continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const τ β (Or.inl hτ.1.ne'))).mul continuousAt_const))).continuousWithinAt

private lemma mlFun_norm_le {β ν T : ℝ} {μ : ℂ} (hβ : 0 < β) (hν : 0 < ν)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 T) :
    ‖mlFun β ν μ τ‖ ≤
      (∑' n : ℕ, (T ^ β * ‖μ‖) ^ n / Real.Gamma ((n : ℝ) * β + ν)) * τ ^ (ν - 1) := by
  simp only [mlFun, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _)]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (mlScalar_norm_le hβ hν ?_) (Real.rpow_nonneg hτ.1.le _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2 hβ.le) (norm_nonneg μ)

-- =====================================================================
-- Section 2: Beta integral, Laplace power, convolution & RL integral
-- =====================================================================

private lemma integrable_of_bound_rpow {f : ℝ → ℂ} {α T M : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hf : ContinuousOn f (Set.Ioc 0 T))
    (hM : ∀ τ ∈ Set.Ioc 0 T, ‖f τ‖ ≤ M * τ ^ (α - 1)) :
    IntegrableOn f (Set.Ioc 0 T) := by
  have hdom : IntegrableOn (fun τ : ℝ => M * τ ^ (α - 1)) (Set.Ioc 0 T) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))).const_mul M
  exact hdom.mono' (hf.aestronglyMeasurable measurableSet_Ioc)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ; exact hM τ hτ)

private lemma ae_Ioo_ne_endpoints (t : ℝ) : ∀ᵐ τ : ℝ ∂volume, τ ≠ 0 ∧ τ ≠ t := by
  have : {τ : ℝ | ¬ (τ ≠ 0 ∧ τ ≠ t)} ⊆ ({0, t} : Set ℝ) := fun τ hτ => by
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hτ; simpa using hτ
  exact measure_mono_null this ((Set.toFinite _).measure_zero volume)

private lemma real_beta_integral_eq {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    (∫ τ in (0 : ℝ)..t, τ ^ (α - 1) * (t - τ) ^ (β - 1)) =
      (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) := by
  have hscale := Complex.betaIntegral_scaled (α : ℂ) (β : ℂ) ht
  have heq : (∫ τ in (0 : ℝ)..t, (τ : ℂ) ^ ((α : ℂ) - 1) * ((t : ℂ) - (τ : ℂ)) ^ ((β : ℂ) - 1)) =
      ((∫ τ in (0 : ℝ)..t, τ ^ (α - 1) * (t - τ) ^ (β - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_Ioo_ne_endpoints t] with τ ⟨h0, ht0⟩ hmem
    rw [Set.uIoc_of_le ht.le] at hmem
    have hτ0 : 0 < τ := lt_of_le_of_ne hmem.1.le (Ne.symm h0)
    have hsub0 : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hmem.2 ht0)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hτ0.le, Complex.ofReal_cpow hsub0.le,
      Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  rw [heq] at hscale
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (α : ℂ)) (t := (β : ℂ))
    (by simp [hα]) (by simp [hβ])
  have hGsum_c : Complex.Gamma ((α : ℂ) + (β : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hbeq : Complex.betaIntegral (α : ℂ) (β : ℂ) =
      Complex.Gamma (α : ℂ) * Complex.Gamma (β : ℂ) / Complex.Gamma ((α : ℂ) + (β : ℂ)) :=
    (eq_div_iff hGsum_c).mpr (by rw [mul_comm]; exact hbeta.symm)
  have hcpow : (t : ℂ) ^ ((α : ℂ) + (β : ℂ) - 1) = ((t ^ (α + β - 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow ht.le, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  rw [hbeq, hcpow, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show (α : ℂ) + (β : ℂ) = ((α + β : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal] at hscale
  have hcast : ((t ^ (α + β - 1) : ℝ) : ℂ) * ((Real.Gamma α : ℂ) * (Real.Gamma β : ℂ) / (Real.Gamma (α + β) : ℂ)) =
      (((Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast] at hscale
  exact Complex.ofReal_injective hscale

private lemma rlInt_rpow {β γ t : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 < t) :
    rlInt β (fun τ => ((τ ^ (γ - 1) : ℝ) : ℂ)) t =
      (Complex.Gamma (γ : ℂ) / Complex.Gamma ((γ + β : ℝ) : ℂ)) *
        ((t ^ (γ + β - 1) : ℝ) : ℂ) := by
  rw [rlInt, if_neg hβ.ne']
  have heq : (∫ τ in (0 : ℝ)..t, (((t - τ) ^ (β - 1) : ℝ) : ℂ) * ((τ ^ (γ - 1) : ℝ) : ℂ)) =
      ((∫ τ in (0 : ℝ)..t, τ ^ (γ - 1) * (t - τ) ^ (β - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun τ _ => by rw [Complex.ofReal_mul]; ring
  rw [heq, real_beta_integral_eq hγ hβ ht, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal]
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGsum : Real.Gamma (γ + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  push_cast
  field_simp [hGβ, hGsum]

private lemma integrable_rpow_prod_Ioo {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ => τ ^ (α - 1) * (t - τ) ^ (β - 1)) (Set.Ioo 0 t) := by
  have hbc := Complex.betaIntegral_convergent (u := (α : ℂ)) (v := (β : ℂ))
    (by simp [hα]) (by simp [hβ])
  have h1 : IntegrableOn
      (fun s : ℝ => ((s : ℂ) ^ ((α : ℂ) - 1) * (1 - (s : ℂ)) ^ ((β : ℂ) - 1)).re) (Set.Ioc 0 1) :=
    Complex.reCLM.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hbc)
  have hre : IntegrableOn (fun s : ℝ => s ^ (α - 1) * (1 - s) ^ (β - 1)) (Set.Ioo 0 1) := by
    refine (h1.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun s hs => ?_) measurableSet_Ioo
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
    have : (s : ℂ) ^ ((α : ℂ) - 1) * (1 - (s : ℂ)) ^ ((β : ℂ) - 1) =
        ((s ^ (α - 1) * (1 - s) ^ (β - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hs.1.le, Complex.ofReal_cpow h1s,
        Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
    change ((s : ℂ) ^ ((α : ℂ) - 1) * (1 - (s : ℂ)) ^ ((β : ℂ) - 1)).re = _
    rw [this, Complex.ofReal_re]
  have hre_ind : Integrable (Set.indicator (Set.Ioo (0 : ℝ) 1)
      (fun s : ℝ => s ^ (α - 1) * (1 - s) ^ (β - 1))) volume :=
    hre.integrable_indicator measurableSet_Ioo
  have hc := (hre_ind.comp_mul_left' (inv_ne_zero ht.ne')).integrableOn (s := Set.Ioo 0 t)
  refine IntegrableOn.congr_fun (hc.const_mul (t ^ (α + β - 2))) (fun τ hτ => ?_) measurableSet_Ioo
  have hmem : t⁻¹ * τ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (inv_pos.mpr ht) hτ.1, by
      have := mul_lt_mul_of_pos_left hτ.2 (inv_pos.mpr ht)
      rwa [inv_mul_cancel₀ ht.ne'] at this⟩
  rw [Set.indicator_of_mem hmem]
  have hsub_nn : 0 ≤ t - τ := sub_nonneg.mpr hτ.2.le
  rw [Real.mul_rpow (inv_pos.mpr ht).le hτ.1.le,
    show 1 - t⁻¹ * τ = t⁻¹ * (t - τ) by field_simp [ht.ne'],
    Real.mul_rpow (inv_pos.mpr ht).le hsub_nn, Real.inv_rpow ht.le, Real.inv_rpow ht.le,
    show α + β - 2 = (α - 1) + (β - 1) by ring, Real.rpow_add ht]
  have htp1 : t ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have htp2 : t ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  field_simp [htp1, htp2]

private lemma laplace_rpow_real {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-(s * t)) * t ^ (γ - 1)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * t ^ (γ - 1)) = Real.Gamma γ / s ^ γ := by
  have hint_real : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (γ - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hγ
  have hval_real : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (γ - 1) = Real.Gamma γ :=
    (Real.Gamma_eq_integral hγ).symm
  have hcomp_int : IntegrableOn (fun t : ℝ => Real.exp (-(s * t)) * (s * t) ^ (γ - 1)) (Set.Ioi 0) := by
    have hi := (hint_real.integrable_indicator measurableSet_Ioi).comp_mul_left' hs.ne'
    exact IntegrableOn.congr_fun (hi.integrableOn (s := Set.Ioi 0)) (fun t ht => by
      rw [Set.indicator_of_mem (show s * t ∈ Set.Ioi (0 : ℝ) from mul_pos hs ht)]) measurableSet_Ioi
  constructor
  · refine IntegrableOn.congr_fun (hcomp_int.const_mul ((s ^ (γ - 1))⁻¹)) (fun t ht => ?_) measurableSet_Ioi
    rw [Real.mul_rpow hs.le ht.le]
    have hsp : s ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    field_simp [hsp]
  · have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => Real.exp (-u) * u ^ (γ - 1)) 0 hs
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [hval_real] at hcomp
    have hfn : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * (s * t) ^ (γ - 1) =
        s ^ (γ - 1) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * t ^ (γ - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.mul_rpow hs.le ht.le]; ring
    rw [hfn] at hcomp
    have hs1 : s ^ γ = s * s ^ (γ - 1) := by
      conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
      rw [Real.rpow_add hs, Real.rpow_one]
    have hsp1 : s ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    rw [hs1]
    calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * t ^ (γ - 1)
        = (s ^ (γ - 1))⁻¹ * (s ^ (γ - 1) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * t ^ (γ - 1)) := by
            field_simp [hsp1]
      _ = (s ^ (γ - 1))⁻¹ * (s⁻¹ * Real.Gamma γ) := by rw [hcomp]
      _ = Real.Gamma γ / (s * s ^ (γ - 1)) := by field_simp [hs.ne', hsp1]

private lemma laplace_rpow {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    IntegrableOn
      (fun t : ℝ => Complex.exp (-((s * t : ℝ) : ℂ)) * ((t ^ (γ - 1) : ℝ) : ℂ)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((s * t : ℝ) : ℂ)) * ((t ^ (γ - 1) : ℝ) : ℂ)) =
      Complex.Gamma (γ : ℂ) / ((s ^ γ : ℝ) : ℂ) := by
  have ⟨hi, hv⟩ := laplace_rpow_real hγ hs
  have heq : ∀ t : ℝ, Complex.exp (-((s * t : ℝ) : ℂ)) * ((t ^ (γ - 1) : ℝ) : ℂ) =
      ((Real.exp (-(s * t)) * t ^ (γ - 1) : ℝ) : ℂ) := fun t => by
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
  have hint_c : IntegrableOn
      (fun t : ℝ => Complex.exp (-((s * t : ℝ) : ℂ)) * ((t ^ (γ - 1) : ℝ) : ℂ)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hi)
      (fun t _ => (heq t).symm) measurableSet_Ioi
  refine ⟨hint_c, ?_⟩
  simp_rw [heq]
  have hcomm := Complex.ofRealCLM.integral_comp_comm hi
  change ∫ t in Set.Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-(s * t)) * t ^ (γ - 1)) = _
  rw [hcomm, show Complex.ofRealCLM (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * t ^ (γ - 1)) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s * t)) * t ^ (γ - 1) : ℝ) : ℂ) from rfl,
    hv, Complex.ofReal_div, Complex.Gamma_ofReal]

private lemma volConv_comm (f g : ℝ → ℂ) (t : ℝ) : volConv f g t = volConv g f t := by
  unfold volConv
  have h := intervalIntegral.integral_comp_sub_left (fun τ : ℝ => f (t - τ) * g τ) t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at h
  calc ∫ τ in (0 : ℝ)..t, f τ * g (t - τ)
      = ∫ τ in (0 : ℝ)..t, f (t - (t - τ)) * g (t - τ) := intervalIntegral.integral_congr fun _ _ => by simp
    _ = ∫ τ in (0 : ℝ)..t, f (t - τ) * g τ := h
    _ = ∫ τ in (0 : ℝ)..t, g τ * f (t - τ) := intervalIntegral.integral_congr fun _ _ => mul_comm _ _

private lemma rlInt_eq_volConv {β t : ℝ} (hβ : 0 < β) (f : ℝ → ℂ) :
    rlInt β f t = volConv f (fun r => (Complex.Gamma (β : ℂ))⁻¹ * ((r ^ (β - 1) : ℝ) : ℂ)) t := by
  rw [rlInt, if_neg hβ.ne', volConv, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ => by ring

private lemma rlInt_const_mul {β t : ℝ} (c : ℂ) (f : ℝ → ℂ) :
    rlInt β (fun τ => c * f τ) t = c * rlInt β f t := by
  by_cases hβ : β = 0
  · simp [rlInt, hβ]
  · simp only [rlInt, if_neg hβ]
    calc (Complex.Gamma (β : ℂ))⁻¹ * ∫ τ in (0 : ℝ)..t, (((t - τ) ^ (β - 1) : ℝ) : ℂ) * (c * f τ)
        = (Complex.Gamma (β : ℂ))⁻¹ * ∫ τ in (0 : ℝ)..t, c * ((((t - τ) ^ (β - 1) : ℝ) : ℂ) * f τ) := by
          congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
      _ = (Complex.Gamma (β : ℂ))⁻¹ * (c * ∫ τ in (0 : ℝ)..t, (((t - τ) ^ (β - 1) : ℝ) : ℂ) * f τ) := by
          rw [intervalIntegral.integral_const_mul]
      _ = _ := by ring

-- Master triple-kernel associativity for Volterra convolution!
private lemma volConv_assoc {f g h : ℝ → ℂ} {α β γ t Mf Mg Mh : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 < t)
    (hf_c : ContinuousOn f (Set.Ioc 0 t)) (hg_c : ContinuousOn g (Set.Ioc 0 t))
    (hh_c : ContinuousOn h (Set.Ioc 0 t))
    (hf_b : ∀ τ ∈ Set.Ioc 0 t, ‖f τ‖ ≤ Mf * τ ^ (α - 1))
    (hg_b : ∀ τ ∈ Set.Ioc 0 t, ‖g τ‖ ≤ Mg * τ ^ (β - 1))
    (hh_b : ∀ τ ∈ Set.Ioc 0 t, ‖h τ‖ ≤ Mh * τ ^ (γ - 1)) :
    volConv (volConv f g) h t = volConv f (volConv g h) t := by
  have hMf_nn : 0 ≤ Mf := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf_b t ⟨ht, le_rfl⟩)) (Real.rpow_pos_of_pos ht _)
  have hMg_nn : 0 ≤ Mg := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg_b t ⟨ht, le_rfl⟩)) (Real.rpow_pos_of_pos ht _)
  have hMh_nn : 0 ≤ Mh := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hh_b t ⟨ht, le_rfl⟩)) (Real.rpow_pos_of_pos ht _)
  let μ := volume.restrict (Set.Ioo (0 : ℝ) t)
  let K : ℝ × ℝ → ℂ := fun p => if p.2 < p.1 then f p.2 * g (p.1 - p.2) * h (t - p.1) else 0
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    have hf_m : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (μ.prod μ) :=
      ((hf_c.mono Set.Ioo_subset_Ioc_self).aestronglyMeasurable measurableSet_Ioo).comp_snd
    have hh_m : AEStronglyMeasurable (fun p : ℝ × ℝ => h (t - p.1)) (μ.prod μ) :=
      (((hh_c.mono Set.Ioo_subset_Ioc_self).comp (continuous_const.sub continuous_id).continuousOn
        fun s hs => ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩).aestronglyMeasurable measurableSet_Ioo).comp_fst
    have hg_m : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        if p.2 < p.1 then g (p.1 - p.2) else 0) (μ.prod μ) := by
      have hopen : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
      have hsub_c : ContinuousOn (fun p : ℝ × ℝ => g (p.1 - p.2))
          {p : ℝ × ℝ | p.2 < p.1 ∧ 0 < p.1 ∧ p.1 < t ∧ 0 < p.2 ∧ p.2 < t} :=
        hg_c.comp (continuous_fst.sub continuous_snd).continuousOn fun p hp =>
          ⟨sub_pos.mpr hp.1, (sub_le_self p.1 hp.2.2.2.1.le).trans hp.2.2.1.le⟩
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := hopen.measurableSet
      have hm_on : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.1 - p.2))
          ((μ.prod μ).restrict {p : ℝ × ℝ | p.2 < p.1}) := by
        have heq_m : (μ.prod μ).restrict {p : ℝ × ℝ | p.2 < p.1} =
            volume.restrict {p : ℝ × ℝ | p.2 < p.1 ∧ 0 < p.1 ∧ p.1 < t ∧ 0 < p.2 ∧ p.2 < t} := by
          rw [Measure.prod_restrict, Measure.restrict_restrict hset]
          congr 1; ext ⟨s, u⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_ofPred_eq]; tauto
        rw [heq_m]
        exact hsub_c.aestronglyMeasurable (hset.inter
          ((measurableSet_lt measurable_const measurable_fst).inter
            ((measurableSet_lt measurable_fst measurable_const).inter
              ((measurableSet_lt measurable_const measurable_snd).inter
                (measurableSet_lt measurable_snd measurable_const)))))
      exact (AEStronglyMeasurable.piecewise hset hm_on aestronglyMeasurable_const).congr
        (ae_of_all _ fun p => by
          by_cases h : p.2 < p.1
          · change (if p.2 < p.1 then g (p.1 - p.2) else 0) = if p.2 < p.1 then g (p.1 - p.2) else 0; rfl
          · change (if p.2 < p.1 then g (p.1 - p.2) else 0) = if p.2 < p.1 then g (p.1 - p.2) else 0; rfl)
    refine (hg_m.mul (hf_m.mul hh_m)).congr (ae_of_all _ fun p => ?_)
    change (if p.2 < p.1 then g (p.1 - p.2) else 0) * (f p.2 * h (t - p.1)) =
      if p.2 < p.1 then f p.2 * g (p.1 - p.2) * h (t - p.1) else 0
    by_cases h : p.2 < p.1
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h, zero_mul]
  have hK_int : Integrable K (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hK_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hd : 0 < t - u := sub_pos.mpr hu.2
      have hdom_s : IntegrableOn (fun s : ℝ =>
          (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1))) (Set.Ioo u t) := by
        have hi := ((integrable_rpow_prod_Ioo hβ hγ hd).integrable_indicator measurableSet_Ioo).comp_sub_right u
        exact IntegrableOn.congr_fun ((hi.integrableOn (s := Set.Ioo u t)).const_mul _) (fun s hs => by
          simp only [Set.indicator_of_mem (show s - u ∈ Set.Ioo (0 : ℝ) (t - u) from ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
          rw [show t - u - (s - u) = t - s by ring]) measurableSet_Ioo
      have hdom_all : Integrable (fun s : ℝ =>
          if u < s then (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1)) else 0) μ := by
        change IntegrableOn _ (Set.Ioo (0 : ℝ) t) volume
        rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
        refine (hdom_s.integrable_indicator measurableSet_Ioo).congr (ae_of_all _ fun s => ?_)
        by_cases h1 : s ∈ Set.Ioo u t
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) t from ⟨hu.1.trans h1.1, h1.2⟩), if_pos h1.1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : s ∈ Set.Ioo (0 : ℝ) t
          · rw [Set.indicator_of_mem h2, if_neg (fun hlt => h1 ⟨hlt, h2.2⟩)]
          · rw [Set.indicator_of_notMem h2]
      refine hdom_all.mono' ?_ ?_
      · have hcont_s : ContinuousOn (fun s : ℝ => f u * g (s - u) * h (t - s)) (Set.Ioo u t) :=
          (continuousOn_const.mul (hg_c.comp (continuous_id.sub continuous_const).continuousOn
            fun s hs => ⟨sub_pos.mpr hs.1, (sub_le_self s hu.1.le).trans hs.2.le⟩)).mul
          (hh_c.comp (continuous_const.sub continuous_id).continuousOn
            fun s hs => ⟨sub_pos.mpr hs.2, by linarith [hu.1, hs.1]⟩)
        have hioo : AEStronglyMeasurable (fun s : ℝ =>
            Set.indicator (Set.Ioo u t) (fun s => f u * g (s - u) * h (t - s)) s) μ :=
          ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
            (hcont_s.aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self
        refine hioo.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hlt : u < s
        · rw [Set.indicator_of_mem (show s ∈ Set.Ioo u t from ⟨hlt, hs.2⟩)]; simp [K, hlt]
        · rw [Set.indicator_of_notMem (fun hm => hlt hm.1)]; simp [K, hlt]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hlt : u < s
        · simp only [K, if_pos hlt, norm_mul]
          have hnn1 : 0 ≤ u ^ (α - 1) := Real.rpow_nonneg hu.1.le _
          have hnn2 : 0 ≤ (s - u) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _
          have hnn3 : 0 ≤ (t - s) ^ (γ - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
          calc ‖f u‖ * ‖g (s - u)‖ * ‖h (t - s)‖
              ≤ (Mf * u ^ (α - 1)) * (Mg * (s - u) ^ (β - 1)) * (Mh * (t - s) ^ (γ - 1)) :=
                mul_le_mul (mul_le_mul (hf_b u ⟨hu.1, hu.2.le⟩)
                  (hg_b (s - u) ⟨sub_pos.mpr hlt, by linarith [hu.1, hs.2]⟩)
                  (norm_nonneg _) (mul_nonneg hMf_nn hnn1))
                  (hh_b (t - s) ⟨sub_pos.mpr hs.2, by linarith [hu.1, hlt]⟩)
                  (norm_nonneg _) (mul_nonneg (mul_nonneg hMf_nn hnn1) (mul_nonneg hMg_nn hnn2))
            _ = (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1)) := by ring
        · simp [K, hlt]
    · have hdom_u : IntegrableOn (fun u : ℝ =>
          (Mf * Mg * Mh * (Real.Gamma β * Real.Gamma γ / Real.Gamma (β + γ))) *
            (u ^ (α - 1) * (t - u) ^ (β + γ - 1))) (Set.Ioo 0 t) :=
        (integrable_rpow_prod_Ioo hα (by linarith) ht).const_mul _
      refine hdom_u.mono' hK_meas.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hd : 0 < t - u := sub_pos.mpr hu.2
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _)]
      have hdom_s : IntegrableOn (fun s : ℝ =>
          (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1))) (Set.Ioo u t) := by
        have hi := ((integrable_rpow_prod_Ioo hβ hγ hd).integrable_indicator measurableSet_Ioo).comp_sub_right u
        exact IntegrableOn.congr_fun ((hi.integrableOn (s := Set.Ioo u t)).const_mul _) (fun s hs => by
          simp only [Set.indicator_of_mem (show s - u ∈ Set.Ioo (0 : ℝ) (t - u) from ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
          rw [show t - u - (s - u) = t - s by ring]) measurableSet_Ioo
      have hdom_all : Integrable (fun s : ℝ =>
          if u < s then (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1)) else 0) μ := by
        change IntegrableOn _ (Set.Ioo (0 : ℝ) t) volume
        rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
        refine (hdom_s.integrable_indicator measurableSet_Ioo).congr (ae_of_all _ fun s => ?_)
        by_cases h1 : s ∈ Set.Ioo u t
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) t from ⟨hu.1.trans h1.1, h1.2⟩), if_pos h1.1]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : s ∈ Set.Ioo (0 : ℝ) t
          · rw [Set.indicator_of_mem h2, if_neg (fun hlt => h1 ⟨hlt, h2.2⟩)]
          · rw [Set.indicator_of_notMem h2]
      calc (∫ s, ‖K (s, u)‖ ∂μ)
          ≤ ∫ s, (if u < s then (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1)) else 0) ∂μ := by
            have hle_pt : ∀ᵐ s ∂μ, ‖K (s, u)‖ ≤
                if u < s then (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1)) else 0 := by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              by_cases hlt : u < s
              · simp only [K, if_pos hlt, norm_mul]
                have hnn1 : 0 ≤ u ^ (α - 1) := Real.rpow_nonneg hu.1.le _
                have hnn2 : 0 ≤ (s - u) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _
                have hnn3 : 0 ≤ (t - s) ^ (γ - 1) := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _
                calc ‖f u‖ * ‖g (s - u)‖ * ‖h (t - s)‖
                    ≤ (Mf * u ^ (α - 1)) * (Mg * (s - u) ^ (β - 1)) * (Mh * (t - s) ^ (γ - 1)) :=
                      mul_le_mul (mul_le_mul (hf_b u ⟨hu.1, hu.2.le⟩)
                        (hg_b (s - u) ⟨sub_pos.mpr hlt, by linarith [hu.1, hs.2]⟩)
                        (norm_nonneg _) (mul_nonneg hMf_nn hnn1))
                        (hh_b (t - s) ⟨sub_pos.mpr hs.2, by linarith [hu.1, hlt]⟩)
                        (norm_nonneg _) (mul_nonneg (mul_nonneg hMf_nn hnn1) (mul_nonneg hMg_nn hnn2))
                  _ = (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1)) := by ring
              · simp [K, hlt]
            have hKs_m : AEStronglyMeasurable (fun s : ℝ => ‖K (s, u)‖) μ := by
              have hc : ContinuousOn (fun s : ℝ => ‖f u * g (s - u) * h (t - s)‖) (Set.Ioo u t) :=
                ((continuousOn_const.mul (hg_c.comp (continuous_id.sub continuous_const).continuousOn
                  fun s hs => ⟨sub_pos.mpr hs.1, (sub_le_self s hu.1.le).trans hs.2.le⟩)).mul
                (hh_c.comp (continuous_const.sub continuous_id).continuousOn
                  fun s hs => ⟨sub_pos.mpr hs.2, (sub_le_self t (hu.1.trans hs.1).le)⟩)).norm
              refine (((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
                (hc.aestronglyMeasurable measurableSet_Ioo)).mono_measure Measure.restrict_le_self).congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              by_cases hlt : u < s
              · rw [Set.indicator_of_mem (show s ∈ Set.Ioo u t from ⟨hlt, hs.2⟩)]; simp [K, hlt]
              · rw [Set.indicator_of_notMem (fun hm => hlt hm.1)]; simp [K, hlt]
            exact MeasureTheory.integral_mono_ae (hdom_all.mono' hKs_m
              (by filter_upwards [hle_pt] with s hs; rwa [Real.norm_of_nonneg (norm_nonneg _)]))
              hdom_all hle_pt
        _ = (Mf * Mg * Mh * u ^ (α - 1)) * ∫ v in (0 : ℝ)..(t - u), v ^ (β - 1) * ((t - u) - v) ^ (γ - 1) := by
            have h1 : (∫ s, (if u < s then (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1)) else 0) ∂μ) =
                ∫ s in Set.Ioo u t, (Mf * Mg * Mh * u ^ (α - 1)) * ((s - u) ^ (β - 1) * (t - s) ^ (γ - 1)) := by
              show ∫ s in Set.Ioo (0 : ℝ) t, _ = _
              rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
                ← MeasureTheory.integral_indicator measurableSet_Ioo]
              congr 1; ext s
              by_cases h1 : s ∈ Set.Ioo u t
              · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) t from ⟨hu.1.trans h1.1, h1.2⟩), if_pos h1.1]
              · rw [Set.indicator_of_notMem h1]
                by_cases h2 : s ∈ Set.Ioo (0 : ℝ) t
                · rw [Set.indicator_of_mem h2, if_neg (fun hlt => h1 ⟨hlt, h2.2⟩)]
                · rw [Set.indicator_of_notMem h2]
            rw [h1, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hu.2.le]
            congr 1
            have := intervalIntegral.integral_comp_add_left
              (fun s : ℝ => (s - u) ^ (β - 1) * (t - s) ^ (γ - 1)) u (a := 0) (b := t - u)
            simp only [add_zero, add_sub_cancel] at this
            rw [← this]
            exact intervalIntegral.integral_congr fun v _ => by ring_nf
        _ = (Mf * Mg * Mh * (Real.Gamma β * Real.Gamma γ / Real.Gamma (β + γ))) *
              (u ^ (α - 1) * (t - u) ^ (β + γ - 1)) := by
            rw [real_beta_integral_eq hβ hγ hd]; ring
  have hlhs : volConv (volConv f g) h t = ∫ s, ∫ u, K (s, u) ∂μ ∂μ := by
    unfold volConv
    rw [intervalIntegral.integral_of_le ht.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [intervalIntegral.integral_of_le hs.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_mul_const]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1; ext u
    by_cases h1 : u ∈ Set.Ioo (0 : ℝ) s
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show u ∈ Set.Ioo (0 : ℝ) t from ⟨h1.1, h1.2.trans hs.2⟩)]; simp [K, h1.2]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : u ∈ Set.Ioo (0 : ℝ) t
      · rw [Set.indicator_of_mem h2]; simp [K, show ¬ u < s from fun hlt => h1 ⟨h2.1, hlt⟩]
      · rw [Set.indicator_of_notMem h2]
  have hrhs : volConv f (volConv g h) t = ∫ u, ∫ s, K (s, u) ∂μ ∂μ := by
    unfold volConv
    rw [intervalIntegral.integral_of_le ht.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [intervalIntegral.integral_of_le (sub_pos.mpr hu.2).le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    have h1 : (∫ s, K (s, u) ∂μ) = ∫ s in Set.Ioo u t, f u * (g (s - u) * h (t - s)) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      congr 1; ext s
      by_cases h1 : s ∈ Set.Ioo u t
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show s ∈ Set.Ioo (0 : ℝ) t from ⟨hu.1.trans h1.1, h1.2⟩)]; simp [K, h1.1, mul_assoc]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : s ∈ Set.Ioo (0 : ℝ) t
        · rw [Set.indicator_of_mem h2]; simp [K, show ¬ u < s from fun hlt => h1 ⟨hlt, h2.2⟩]
        · rw [Set.indicator_of_notMem h2]
    rw [h1]
    have h1' : ∫ s in Set.Ioo u t, f u * (g (s - u) * h (t - s)) = ∫ s in u..t, f u * (g (s - u) * h (t - s)) := by
      rw [intervalIntegral.integral_of_le hu.2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [h1']
    have hsh := intervalIntegral.integral_comp_add_left
      (fun s : ℝ => f u * (g (s - u) * h (t - s))) u (a := 0) (b := t - u)
    simp only [add_zero, add_sub_cancel] at hsh
    rw [← hsh, intervalIntegral.integral_of_le (sub_pos.mpr hu.2).le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v _ => by
      simp only [add_sub_cancel_left, sub_add_eq_sub_sub]
  rw [hlhs, hrhs, MeasureTheory.integral_integral_swap hK_int]

private lemma rlInt_semigroup {α β t : ℝ} {f : ℝ → ℂ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t)
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    rlInt α (rlInt β f) t = rlInt (α + β) f t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h1 : rlInt α (rlInt β f) t =
      volConv (volConv f (fun r => (Complex.Gamma (β : ℂ))⁻¹ * ((r ^ (β - 1) : ℝ) : ℂ)))
        (fun r => (Complex.Gamma (α : ℂ))⁻¹ * ((r ^ (α - 1) : ℝ) : ℂ)) t := by
    rw [rlInt_eq_volConv hα]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [rlInt_eq_volConv hβ]
  rw [h1, volConv_assoc
    (g := fun r => (Complex.Gamma (β : ℂ))⁻¹ * ((r ^ (β - 1) : ℝ) : ℂ))
    (h := fun r => (Complex.Gamma (α : ℂ))⁻¹ * ((r ^ (α - 1) : ℝ) : ℂ))
    (α := 1) (β := β) (γ := α) one_pos hβ hα ht
    (hf.mono Set.Ioc_subset_Icc_self)
    (fun r hr => (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const r (β - 1) (Or.inl hr.1.ne')))).continuousWithinAt)
    (fun r hr => (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const r (α - 1) (Or.inl hr.1.ne')))).continuousWithinAt)
    (Mf := M) (fun τ hτ => by simpa using hM τ ⟨hτ.1.le, hτ.2⟩)
    (Mg := (Real.Gamma β)⁻¹) (fun τ hτ => by
      rw [norm_mul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hβ).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _)])
    (Mh := (Real.Gamma α)⁻¹) (fun τ hτ => by
      rw [norm_mul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hα).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _)])]
  rw [rlInt_eq_volConv (by linarith : 0 < α + β)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_Ioo_ne_endpoints t] with τ ⟨_, ht0⟩ hmem
  rw [Set.uIoc_of_le ht.le] at hmem
  have hd : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hmem.2 ht0)
  congr 1
  unfold volConv
  have hr : (∫ u in (0 : ℝ)..(t - τ),
        (Complex.Gamma (β : ℂ))⁻¹ * ((u ^ (β - 1) : ℝ) : ℂ) *
          ((Complex.Gamma (α : ℂ))⁻¹ * (((t - τ - u) ^ (α - 1) : ℝ) : ℂ))) =
      (Complex.Gamma (β : ℂ))⁻¹ * rlInt α (fun u => ((u ^ (β - 1) : ℝ) : ℂ)) (t - τ) := by
    rw [rlInt, if_neg hα.ne', ← mul_assoc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  rw [hr, rlInt_rpow hα hβ hd]
  have hGβ : Complex.Gamma (β : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hβ])
  rw [show β + α = α + β by ring]
  field_simp [hGβ]

-- Also semigroup for weakly singular f bounded by M * τ^(γ - 1)
private lemma rlInt_semigroup_singular {α β γ t M : ℝ} {f : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 < t)
    (hf : ContinuousOn f (Set.Ioc 0 t)) (hM : ∀ τ ∈ Set.Ioc 0 t, ‖f τ‖ ≤ M * τ ^ (γ - 1)) :
    rlInt α (rlInt β f) t = rlInt (α + β) f t := by
  have h1 : rlInt α (rlInt β f) t =
      volConv (volConv f (fun r => (Complex.Gamma (β : ℂ))⁻¹ * ((r ^ (β - 1) : ℝ) : ℂ)))
        (fun r => (Complex.Gamma (α : ℂ))⁻¹ * ((r ^ (α - 1) : ℝ) : ℂ)) t := by
    rw [rlInt_eq_volConv hα]
    exact intervalIntegral.integral_congr fun s _ => by rw [rlInt_eq_volConv hβ]
  rw [h1, volConv_assoc
    (g := fun r => (Complex.Gamma (β : ℂ))⁻¹ * ((r ^ (β - 1) : ℝ) : ℂ))
    (h := fun r => (Complex.Gamma (α : ℂ))⁻¹ * ((r ^ (α - 1) : ℝ) : ℂ))
    hγ hβ hα ht hf
    (fun r hr => (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const r (β - 1) (Or.inl hr.1.ne')))).continuousWithinAt)
    (fun r hr => (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const r (α - 1) (Or.inl hr.1.ne')))).continuousWithinAt)
    hM
    (Mg := (Real.Gamma β)⁻¹) (fun τ hτ => by
      rw [norm_mul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hβ).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _)])
    (Mh := (Real.Gamma α)⁻¹) (fun τ hτ => by
      rw [norm_mul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hα).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _)])]
  rw [rlInt_eq_volConv (by linarith : 0 < α + β)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_Ioo_ne_endpoints t] with τ ⟨_, ht0⟩ hmem
  rw [Set.uIoc_of_le ht.le] at hmem
  have hd : 0 < t - τ := sub_pos.mpr (lt_of_le_of_ne hmem.2 ht0)
  congr 1
  unfold volConv
  have hr : (∫ u in (0 : ℝ)..(t - τ),
        (Complex.Gamma (β : ℂ))⁻¹ * ((u ^ (β - 1) : ℝ) : ℂ) *
          ((Complex.Gamma (α : ℂ))⁻¹ * (((t - τ - u) ^ (α - 1) : ℝ) : ℂ))) =
      (Complex.Gamma (β : ℂ))⁻¹ * rlInt α (fun u => ((u ^ (β - 1) : ℝ) : ℂ)) (t - τ) := by
    rw [rlInt, if_neg hα.ne', ← mul_assoc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  rw [hr, rlInt_rpow hα hβ hd]
  have hGβ : Complex.Gamma (β : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hβ])
  rw [show β + α = α + β by ring]
  field_simp [hGβ]

private lemma rlInt_series_pow {α β ν t : ℝ} {a : ℕ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t)
    (ha : Summable (fun n : ℕ => ‖a n‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν))) :
    rlInt α (fun τ => ∑' n : ℕ, a n / Complex.Gamma (↑((n : ℝ) * β + ν)) *
      ((τ ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) t =
    ∑' n : ℕ, a n / Complex.Gamma (↑((n : ℝ) * β + ν + α)) *
      ((t ^ ((n : ℝ) * β + ν + α - 1) : ℝ) : ℂ) := by
  rw [rlInt, if_neg hα.ne', intervalIntegral.integral_of_le ht.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let F : ℕ → ℝ → ℂ := fun n τ =>
    (a n / Complex.Gamma (↑((n : ℝ) * β + ν))) *
      ((((t - τ) ^ (α - 1) : ℝ) : ℂ) * ((τ ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ))
  have hterm : ∀ τ ∈ Set.Ioo (0 : ℝ) t,
      (((t - τ) ^ (α - 1) : ℝ) : ℂ) *
        (∑' n : ℕ, a n / Complex.Gamma (↑((n : ℝ) * β + ν)) *
          ((τ ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) =
      ∑' n : ℕ, F n τ := by
    intro τ hτ
    have hsum_τ : Summable (fun n : ℕ => a n / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((τ ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) := by
      refine Summable.of_norm_bounded (ha.mul_left (τ ^ (ν - 1))) fun n => ?_
      have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
      rw [norm_mul, norm_div, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG.le,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _),
        show (n : ℝ) * β + ν - 1 = (ν - 1) + (n : ℝ) * β by ring, Real.rpow_add hτ.1]
      have hle := Real.rpow_le_rpow hτ.1.le hτ.2.le (mul_nonneg (Nat.cast_nonneg n) hβ.le)
      calc ‖a n‖ / Real.Gamma ((n : ℝ) * β + ν) * (τ ^ (ν - 1) * τ ^ ((n : ℝ) * β))
          = τ ^ (ν - 1) * (‖a n‖ * τ ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν)) := by ring
        _ ≤ τ ^ (ν - 1) * (‖a n‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (norm_nonneg _)) hG.le) (Real.rpow_nonneg hτ.1.le _)
    rw [← hsum_τ.tsum_mul_left]
    exact tsum_congr fun n => by simp only [F]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hterm]
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioo 0 t) := fun n => by
    have hp := (integrable_rpow_prod_Ioo (by positivity : 0 < (n : ℝ) * β + ν) hα ht)
    have hpc : IntegrableOn (fun τ : ℝ =>
        (((t - τ) ^ (α - 1) : ℝ) : ℂ) * ((τ ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) (Set.Ioo 0 t) :=
      IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hp) (fun τ _ => by
        change (((τ ^ ((n : ℝ) * β + ν - 1) * (t - τ) ^ (α - 1) : ℝ) : ℂ)) = _
        rw [Complex.ofReal_mul, mul_comm]) measurableSet_Ioo
    exact hpc.const_mul _
  have hF_sum : Summable (fun n : ℕ => ∫ τ in Set.Ioo (0 : ℝ) t, ‖F n τ‖) := by
    have heq : ∀ n : ℕ, (∫ τ in Set.Ioo (0 : ℝ) t, ‖F n τ‖) =
        (Real.Gamma α * t ^ (ν + α - 1)) *
          (‖a n‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν + α)) := by
      intro n
      have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
      have hGs : 0 < Real.Gamma ((n : ℝ) * β + ν + α) := Real.Gamma_pos_of_pos (by positivity)
      have hnorm : ∀ τ ∈ Set.Ioo (0 : ℝ) t,
          ‖F n τ‖ = (‖a n‖ / Real.Gamma ((n : ℝ) * β + ν)) *
            (τ ^ ((n : ℝ) * β + ν - 1) * (t - τ) ^ (α - 1)) := fun τ hτ => by
        simp only [F, norm_mul, norm_div, Complex.Gamma_ofReal, Complex.norm_real,
          Real.norm_of_nonneg hG.le,
          Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _),
          Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _)]; ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hnorm,
        MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.le,
        real_beta_integral_eq (by positivity) hα ht,
        show (n : ℝ) * β + ν + α - 1 = (ν + α - 1) + (n : ℝ) * β by ring, Real.rpow_add ht]
      field_simp [hG.ne', hGs.ne']
    simp_rw [heq]
    -- Compare 1/Γ(x+α) ≤ C / Γ(x) for x ≥ ν
    obtain ⟨c, hc_pos, hc⟩ := exists_gamma_pos_lower_bound
    have hrat : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        1 / Real.Gamma ((n : ℝ) * β + ν + α) ≤ C / Real.Gamma ((n : ℝ) * β + ν) := by
      -- Even simpler: pick m : ℕ with m * β ≥ 1 and split finite vs tail, or use Gamma positivity + convexity!
      -- On [ν, ∞): for x ≥ 1, Γ(x + α) ≥ Γ(x) once α ≥ 1; for general α > 0, Γ(x + α) = ...
      -- Use Beta integral: Γ(x) * Γ(α) / Γ(x + α) = B(x, α) ≤ B(ν, α) since s^{x-1} ≤ s^{ν-1} on (0,1)!
      refine ⟨Real.Gamma ν / Real.Gamma (ν + α), by
        have := Real.Gamma_pos_of_pos hν; have := Real.Gamma_pos_of_pos (by linarith); positivity, fun n => ?_⟩
      set x := (n : ℝ) * β + ν with hx_def
      have hx : ν ≤ x := by linarith [mul_nonneg (Nat.cast_nonneg n) hβ.le]
      have hx_pos : 0 < x := by linarith
      have hGxa : 0 < Real.Gamma (x + α) := Real.Gamma_pos_of_pos (by linarith)
      have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx_pos
      have hGνα : 0 < Real.Gamma (ν + α) := Real.Gamma_pos_of_pos (by linarith)
      have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hB_le : (∫ s in (0 : ℝ)..1, s ^ (x - 1) * (1 - s) ^ (α - 1)) ≤
          ∫ s in (0 : ℝ)..1, s ^ (ν - 1) * (1 - s) ^ (α - 1) := by
        rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.integral_mono_ae
          (integrable_rpow_prod_Ioo hx_pos hα one_pos)
          (integrable_rpow_prod_Ioo hν hα one_pos)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (by linarith))
              (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
      rw [real_beta_integral_eq hx_pos hα one_pos, real_beta_integral_eq hν hα one_pos,
        Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hB_le
      have hmul_le : Real.Gamma x / Real.Gamma (x + α) ≤ Real.Gamma ν / Real.Gamma (ν + α) := by
        have := mul_le_mul_of_nonneg_right hB_le (inv_nonneg.mpr hGα.le)
        calc Real.Gamma x / Real.Gamma (x + α)
            = Real.Gamma x * Real.Gamma α / Real.Gamma (x + α) * (Real.Gamma α)⁻¹ := by
              field_simp [hGα.ne', hGxa.ne']
          _ ≤ Real.Gamma ν * Real.Gamma α / Real.Gamma (ν + α) * (Real.Gamma α)⁻¹ := this
          _ = Real.Gamma ν / Real.Gamma (ν + α) := by field_simp [hGα.ne', hGνα.ne']
      rw [div_le_div_iff₀ hGxa hGx, one_mul]
      exact (div_le_iff₀ hGxa).mp hmul_le
    obtain ⟨C, _, hC⟩ := hrat
    refine Summable.of_nonneg_of_le (fun n => by
      have := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) * β + ν + α); positivity)
      (fun n => ?_) (ha.mul_left (Real.Gamma α * t ^ (ν + α - 1) * C))
    calc Real.Gamma α * t ^ (ν + α - 1) *
            (‖a n‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν + α))
        = Real.Gamma α * t ^ (ν + α - 1) * (‖a n‖ * t ^ ((n : ℝ) * β)) *
            (1 / Real.Gamma ((n : ℝ) * β + ν + α)) := by ring
      _ ≤ Real.Gamma α * t ^ (ν + α - 1) * (‖a n‖ * t ^ ((n : ℝ) * β)) *
            (C / Real.Gamma ((n : ℝ) * β + ν)) := mul_le_mul_of_nonneg_left (hC n) (by positivity)
      _ = _ := by ring
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hs_out : Summable (fun n : ℕ => ∫ τ in Set.Ioo (0 : ℝ) t, F n τ) :=
    hF_sum.of_norm_bounded fun n => MeasureTheory.norm_integral_le_integral_norm _
  rw [← hs_out.tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [F]
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le]
  have hrl := rlInt_rpow hα (by positivity : 0 < (n : ℝ) * β + ν) ht
  rw [rlInt, if_neg hα.ne'] at hrl
  have hGαc : Complex.Gamma (α : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hα])
  have hGnc : Complex.Gamma (↑((n : ℝ) * β + ν)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hm := congr_arg (fun z : ℂ => Complex.Gamma (α : ℂ) * z) hrl
  rw [← mul_assoc, mul_inv_cancel₀ hGαc, one_mul] at hm
  rw [hm]
  push_cast at hGnc hm ⊢
  field_simp [hGαc, hGnc]

private lemma rlInt_mlFun {α β ν : ℝ} {μ : ℂ} {t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t) :
    rlInt α (mlFun β ν μ) t =
      ∑' n : ℕ, μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν + α)) *
        ((t ^ ((n : ℝ) * β + ν + α - 1) : ℝ) : ℂ) := by
  have heq : ∀ τ ∈ Set.Ioc (0 : ℝ) t,
      mlFun β ν μ τ = ∑' n : ℕ, μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((τ ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := fun τ hτ => by
    simp only [mlFun, mlScalar]
    rw [← (summable_mlScalar_term hβ hν _).tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (τ ^ β) n,
      ← Real.rpow_mul hτ.1.le, mul_comm β]
    have hadd : ((τ ^ (ν - 1) : ℝ) : ℂ) * ((τ ^ ((n : ℝ) * β) : ℝ) : ℂ) =
        ((τ ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hτ.1]; congr 2; ring
    calc ((τ ^ (ν - 1) : ℝ) : ℂ) * (((τ ^ ((n : ℝ) * β) : ℝ) : ℂ) * μ ^ n /
            Complex.Gamma (↑((n : ℝ) * β + ν)))
        = μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν)) *
            (((τ ^ (ν - 1) : ℝ) : ℂ) * ((τ ^ ((n : ℝ) * β) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hadd]
  have hcongr : rlInt α (mlFun β ν μ) t =
      rlInt α (fun τ => ∑' n : ℕ, μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((τ ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) t := by
    rw [rlInt, if_neg hα.ne', rlInt, if_neg hα.ne']
    congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by rw [heq τ hτ]
  rw [hcongr]
  refine rlInt_series_pow hα hβ hν ht ?_
  exact (summable_pow_div_Gamma hβ hν (by positivity : 0 ≤ ‖μ‖ * t ^ β)).congr fun n => by
    rw [norm_pow, mul_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β]

private lemma volConv_continuousOn {f g : ℝ → ℂ} {α T Mf : ℝ}
    (hα : 0 < α) (hT : 0 < T)
    (hf_cont : ContinuousOn f (Set.Ioc 0 T)) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hMf : ∀ t ∈ Set.Ioc 0 T, ‖f t‖ ≤ Mf * t ^ (α - 1)) :
    ContinuousOn (volConv f g) (Set.Icc 0 T) := by
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0 ⟨le_rfl, hT.le⟩)
  have hMf_nn : 0 ≤ Mf :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hMf T ⟨hT, le_rfl⟩)) (Real.rpow_pos_of_pos hT _)
  intro t0 ht0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hgu := isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  set K := Mf * (T ^ α / α) + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.uniformContinuousOn_iff.mp hgu (ε / (2 * K)) (by positivity)
  have hpow_c : ContinuousOn (fun x : ℝ => Mf * Mg * (x ^ α / α)) (Set.Icc 0 T) :=
    continuousOn_const.mul ((Real.continuous_rpow_const hα.le).continuousOn.div_const α)
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hpow_c) (ε / 2) (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1_pos hδ2_pos, fun t ht hdt => ?_⟩
  have hdt1 : |t - t0| < δ1 := (Real.dist_eq t t0 ▸ hdt).trans_le (min_le_left _ _)
  have hdt2 : |t - t0| < δ2 := (Real.dist_eq t t0 ▸ hdt).trans_le (min_le_right _ _)
  have hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a < δ1 → b - a < δ2 →
      ‖volConv f g b - volConv f g a‖ < ε := by
    intro a b ha hab hb h1 h2
    have hfg_int : ∀ x : ℝ, 0 ≤ x → x ≤ T →
        IntervalIntegrable (fun τ : ℝ => f τ * g (x - τ)) volume 0 x := by
      intro x hx hxT
      have hdom := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x)
        (by linarith : -1 < α - 1)).const_mul (Mf * Mg)
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr ?_
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hdom).mono'
        (((hf_cont.mono (Set.Ioc_subset_Ioc_right hxT)).mul
          (hg_cont.comp (continuous_const.sub continuous_id).continuousOn
            fun τ hτ => ⟨sub_nonneg.mpr hτ.2, (sub_le_self x hτ.1.le).trans hxT⟩)).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [norm_mul]
      calc ‖f τ‖ * ‖g (x - τ)‖
          ≤ (Mf * τ ^ (α - 1)) * Mg :=
            mul_le_mul (hMf τ ⟨hτ.1, hτ.2.trans hxT⟩)
              (hMg (x - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1]⟩)
              (norm_nonneg _) (mul_nonneg hMf_nn (Real.rpow_nonneg hτ.1.le _))
        _ = Mf * Mg * τ ^ (α - 1) := by ring
    have hsplit : volConv f g b - volConv f g a =
        (∫ τ in (0 : ℝ)..a, f τ * (g (b - τ) - g (a - τ))) +
        (∫ τ in a..b, f τ * g (b - τ)) := by
      unfold volConv
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hfg_int b (ha.trans hab) hb).mono_set (by
          rw [Set.uIcc_of_le ha, Set.uIcc_of_le (ha.trans hab)]; exact Set.Icc_subset_Icc_right hab))
        ((hfg_int b (ha.trans hab) hb).mono_set (by
          rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]; exact Set.Icc_subset_Icc_left ha))]
      have hsub := intervalIntegral.integral_sub
        ((hfg_int b (ha.trans hab) hb).mono_set (by
          rw [Set.uIcc_of_le ha, Set.uIcc_of_le (ha.trans hab)]; exact Set.Icc_subset_Icc_right hab))
        (hfg_int a ha (hab.trans hb))
      have : (∫ τ in (0 : ℝ)..a, f τ * (g (b - τ) - g (a - τ))) =
          (∫ τ in (0 : ℝ)..a, f τ * g (b - τ)) - (∫ τ in (0 : ℝ)..a, f τ * g (a - τ)) := by
        simp_rw [mul_sub]; exact hsub
      rw [this]; ring
    rw [hsplit]
    have hbound1 : ‖∫ τ in (0 : ℝ)..a, f τ * (g (b - τ) - g (a - τ))‖ ≤ ε / 2 := by
      calc ‖∫ τ in (0 : ℝ)..a, f τ * (g (b - τ) - g (a - τ))‖
          ≤ ∫ τ in (0 : ℝ)..a, (Mf * (ε / (2 * K))) * τ ^ (α - 1) := by
            refine intervalIntegral.norm_integral_le_of_norm_le ha ?_
              ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul _)
            filter_upwards with τ hτ
            rw [norm_mul]
            have hgd : ‖g (b - τ) - g (a - τ)‖ ≤ ε / (2 * K) := by
              have hdg := hδ1 (b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
                (a - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
                (by rw [Real.dist_eq]; simpa [abs_of_nonneg (by linarith : 0 ≤ b - a)] using h1)
              rw [dist_eq_norm] at hdg; exact hdg.le
            calc ‖f τ‖ * ‖g (b - τ) - g (a - τ)‖
                ≤ (Mf * τ ^ (α - 1)) * (ε / (2 * K)) :=
                  mul_le_mul (hMf τ ⟨hτ.1, hτ.2.trans (hab.trans hb)⟩) hgd
                    (norm_nonneg _) (mul_nonneg hMf_nn (Real.rpow_nonneg hτ.1.le _))
              _ = (Mf * (ε / (2 * K))) * τ ^ (α - 1) := by ring
        _ = (Mf * (a ^ α / α)) * (ε / (2 * K)) := by
            rw [intervalIntegral.integral_const_mul,
              _root_.integral_rpow (Or.inl (by linarith : -1 < α - 1))]
            simp only [sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]; ring
        _ ≤ K * (ε / (2 * K)) := by
            gcongr
            have haT : a ^ α ≤ T ^ α := Real.rpow_le_rpow ha (hab.trans hb) hα.le
            linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right haT hα.le) hMf_nn]
        _ = ε / 2 := by field_simp [hK_pos.ne']
    have hbound2 : ‖∫ τ in a..b, f τ * g (b - τ)‖ < ε / 2 := by
      have hle : ‖∫ τ in a..b, f τ * g (b - τ)‖ ≤ Mf * (∫ τ in a..b, τ ^ (α - 1)) * Mg := by
        calc ‖∫ τ in a..b, f τ * g (b - τ)‖
            ≤ ∫ τ in a..b, (Mf * Mg) * τ ^ (α - 1) := by
              refine intervalIntegral.norm_integral_le_of_norm_le hab ?_
                ((intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b) (by linarith : -1 < α - 1)).const_mul _)
              filter_upwards with τ hτ
              rw [norm_mul]
              calc ‖f τ‖ * ‖g (b - τ)‖
                  ≤ (Mf * τ ^ (α - 1)) * Mg :=
                    mul_le_mul (hMf τ ⟨ha.trans_lt hτ.1, hτ.2.trans hb⟩)
                      (hMg (b - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1]⟩)
                      (norm_nonneg _) (mul_nonneg hMf_nn (Real.rpow_nonneg (ha.trans_lt hτ.1).le _))
                _ = (Mf * Mg) * τ ^ (α - 1) := by ring
          _ = Mf * (∫ τ in a..b, τ ^ (α - 1)) * Mg := by
              rw [intervalIntegral.integral_const_mul]; ring
      have hint : (∫ τ in a..b, τ ^ (α - 1)) = (b ^ α - a ^ α) / α := by
        have := _root_.integral_rpow (a := a) (b := b) (r := α - 1) (Or.inl (by linarith))
        simpa [sub_add_cancel] using this
      have hd := hδ2 a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩
        (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
      rw [Real.dist_eq] at hd
      have hnn : 0 ≤ Mf * ((b ^ α - a ^ α) / α) * Mg :=
        mul_nonneg (mul_nonneg hMf_nn (div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hα.le)) hα.le)) hMg_nn
      rw [hint] at hle
      refine hle.trans_lt ?_
      have heq : Mf * ((b ^ α - a ^ α) / α) * Mg =
          |Mf * Mg * (a ^ α / α) - Mf * Mg * (b ^ α / α)| := by
        rw [show Mf * Mg * (a ^ α / α) - Mf * Mg * (b ^ α / α) =
          -(Mf * ((b ^ α - a ^ α) / α) * Mg) by ring, abs_neg, abs_of_nonneg hnn]
      rw [heq]; exact hd
    calc ‖(∫ τ in (0 : ℝ)..a, f τ * (g (b - τ) - g (a - τ))) + (∫ τ in a..b, f τ * g (b - τ))‖
        ≤ _ + _ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hbound1 hbound2
      _ = ε := add_halves ε
  rw [dist_eq_norm]
  rcases le_total t0 t with h | h
  · exact hstep t0 t ht0.1 h ht.2 (by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hdt1)
      (by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hdt2)
  · rw [norm_sub_rev]
    exact hstep t t0 ht.1 h ht0.2 (by rwa [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hdt1)
      (by rwa [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hdt2)

-- =====================================================================
-- Section 3: Matrix similarity, Neumann inverse & Laplace transform
-- =====================================================================

private lemma matrix_pow_row_sum_le {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) {M : ℝ}
    (hM_nn : 0 ≤ M) (hM : ∀ i : Fin m, ∑ j : Fin m, ‖Z i j‖ ≤ M) :
    ∀ n : ℕ, ∀ i : Fin m, ∑ j : Fin m, ‖(Z ^ n) i j‖ ≤ M ^ n := by
  intro n
  induction n with
  | zero =>
    intro i; simp only [pow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  | succ n ih =>
    intro i; rw [pow_succ']
    calc ∑ j : Fin m, ‖(Z * Z ^ n) i j‖
        = ∑ j : Fin m, ‖∑ k : Fin m, Z i k * (Z ^ n) k j‖ := rfl
      _ ≤ ∑ j : Fin m, ∑ k : Fin m, ‖Z i k‖ * ‖(Z ^ n) k j‖ :=
          Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      _ = ∑ k : Fin m, ‖Z i k‖ * ∑ j : Fin m, ‖(Z ^ n) k j‖ := by
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ ≤ ∑ k : Fin m, ‖Z i k‖ * M ^ n :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k) (norm_nonneg _)
      _ = (∑ k : Fin m, ‖Z i k‖) * M ^ n := (Finset.sum_mul _ _ _).symm
      _ ≤ M * M ^ n := mul_le_mul_of_nonneg_right (hM i) (pow_nonneg hM_nn n)
      _ = M ^ (n + 1) := (pow_succ' M n).symm

private lemma matrix_max_row_sum {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ i : Fin m, ∑ j : Fin m, ‖Z i j‖ ≤ M) ∧
      (∀ B : ℝ, 0 < B → (∀ i : Fin m, ∑ j : Fin m, ‖Z i j‖ < B) → M < B) := by
  by_cases hm : m = 0
  · subst hm; exact ⟨0, le_rfl, fun i => Fin.elim0 i, fun B hB _ => hB⟩
  · let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    let M := Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ (fun i : Fin m => ∑ j : Fin m, ‖Z i j‖)
    refine ⟨M, (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
        (Finset.le_sup' (fun i : Fin m => ∑ j : Fin m, ‖Z i j‖) (Finset.mem_univ i0)),
      fun i => Finset.le_sup' (fun i : Fin m => ∑ j : Fin m, ‖Z i j‖) (Finset.mem_univ i),
      fun B _ hB => (Finset.sup'_lt_iff ⟨i0, Finset.mem_univ i0⟩).mpr fun i _ => hB i⟩

private lemma summable_mittagLeffler_entry {m : ℕ} {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    Summable (fun n : ℕ => ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • Z ^ n) i j) := by
  obtain ⟨M, hM_nn, hM, _⟩ := matrix_max_row_sum Z
  refine Summable.of_norm_bounded (summable_pow_div_Gamma hβ hν hM_nn) fun n => ?_
  have hGpos : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
  have hentry : ‖(Z ^ n) i j‖ ≤ M ^ n :=
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (matrix_pow_row_sum_le Z hM_nn hM n i)
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.Gamma_ofReal,
    Complex.norm_real, Real.norm_of_nonneg hGpos.le, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hentry (inv_nonneg.mpr hGpos.le)

private lemma mittagLeffler_entry_eq_tsum {m : ℕ} {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    mittagLeffler β ν Z i j =
      ∑' n : ℕ, (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * (Z ^ n) i j := by
  let g : ℕ → Fin m → Fin m → ℂ := fun n r c => ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • Z ^ n) r c
  have hs : Summable g := Pi.summable.mpr fun r => Pi.summable.mpr fun c =>
    summable_mittagLeffler_entry hβ hν Z r c
  have hs_i : Summable (fun n => g n i) := Pi.summable.mpr fun c =>
    summable_mittagLeffler_entry hβ hν Z i c
  unfold mittagLeffler
  have h1 : (∑' n : ℕ, g n) i = ∑' n : ℕ, g n i :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => Fin m → ℂ) i).map_tsum hs
  have h2 : (∑' n : ℕ, g n i) j = ∑' n : ℕ, g n i j :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).map_tsum hs_i
  exact (congr_fun h1 j).trans h2

private lemma mittagLeffler_similarity {m : ℕ} (β ν : ℝ)
    (M : (Matrix (Fin m) (Fin m) ℂ)ˣ) (J Z : Matrix (Fin m) (Fin m) ℂ)
    (hZ : Z = (M : Matrix (Fin m) (Fin m) ℂ) * J * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)) :
    mittagLeffler β ν Z =
      (M : Matrix (Fin m) (Fin m) ℂ) * mittagLeffler β ν J *
        (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) := by
  have hpow : ∀ n : ℕ, Z ^ n =
      (M : Matrix (Fin m) (Fin m) ℂ) * J ^ n * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, hZ, pow_succ]
      simp only [mul_assoc, ← mul_assoc (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) (M : Matrix (Fin m) (Fin m) ℂ),
        Units.inv_mul, one_mul]
  let L : Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    ((LinearMap.mulRight ℂ (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)).comp
      (LinearMap.mulLeft ℂ (M : Matrix (Fin m) (Fin m) ℂ))).toContinuousLinearMap
  unfold mittagLeffler
  have hterm : ∀ n : ℕ, (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • Z ^ n =
      L ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • J ^ n) := fun n => by
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hpow n, mul_smul_comm, smul_mul_assoc]
  simp_rw [hterm]
  by_cases hs : Summable (fun n : ℕ => (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • J ^ n)
  · exact (L.map_tsum hs).symm
  · have hns : ¬ Summable (fun n : ℕ => L ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • J ^ n)) := by
      intro hL; apply hs
      let Linv : Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
        ((LinearMap.mulRight ℂ (M : Matrix (Fin m) (Fin m) ℂ)).comp
          (LinearMap.mulLeft ℂ (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ))).toContinuousLinearMap
      exact (Linv.summable hL).congr fun n => by simp [L, Linv, mul_assoc]
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns]; simp

private lemma thm_gen_laplace {m : ℕ} {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (Z : Matrix (Fin m) (Fin m) ℂ) {s : ℝ} (hs : 0 < s)
    (hZ : ∀ i : Fin m, ∑ j : Fin m, ‖Z i j‖ < s ^ β) :
    IsUnit (((s ^ β : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - Z) ∧
    (∀ i j : Fin m,
      IntegrableOn (fun t : ℝ => Complex.exp (-((s * t : ℝ) : ℂ)) * matKernel β ν Z t i j)
        (Set.Ioi 0)) ∧
    (∀ i j : Fin m,
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((s * t : ℝ) : ℂ)) * matKernel β ν Z t i j) =
        (((s ^ (β - ν) : ℝ) : ℂ) •
          (((s ^ β : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - Z)⁻¹) i j) := by
  obtain ⟨M, hM_nn, hM, hM_lt⟩ := matrix_max_row_sum Z
  have hM_lt_s : M < s ^ β := hM_lt (s ^ β) (Real.rpow_pos_of_pos hs β) hZ
  have hgeom : Summable (fun n : ℕ => (M / s ^ β) ^ n) :=
    summable_geometric_of_lt_one (div_nonneg hM_nn (Real.rpow_pos_of_pos hs β).le)
      ((div_lt_one (Real.rpow_pos_of_pos hs β)).mpr hM_lt_s)
  set a : ℂ := ((s ^ β : ℝ) : ℂ)
  have ha_ne : a ≠ 0 := by simp [a, (Real.rpow_pos_of_pos hs β).ne']
  let fT : ℕ → Matrix (Fin m) (Fin m) ℂ := fun n => a⁻¹ ^ (n + 1) • Z ^ n
  have hfT_entry : ∀ i j : Fin m, Summable (fun n : ℕ => fT n i j) := fun i j => by
    refine Summable.of_norm_bounded (hgeom.mul_left (s ^ β)⁻¹) fun n => ?_
    have hentry : ‖(Z ^ n) i j‖ ≤ M ^ n :=
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (matrix_pow_row_sum_le Z hM_nn hM n i)
    simp only [fT, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_inv, a,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hs β).le, div_pow, pow_succ']
    calc (s ^ β)⁻¹ * ((s ^ β)⁻¹) ^ n * ‖(Z ^ n) i j‖
        ≤ (s ^ β)⁻¹ * ((s ^ β)⁻¹) ^ n * M ^ n := by gcongr
      _ = (s ^ β)⁻¹ * (M ^ n / (s ^ β) ^ n) := by rw [inv_pow]; ring
  have hfT_sum : Summable (fT : ℕ → Fin m → Fin m → ℂ) :=
    Pi.summable.mpr fun i => Pi.summable.mpr fun j => hfT_entry i j
  let T : Matrix (Fin m) (Fin m) ℂ := ∑' n : ℕ, fT n
  have hg_sum : Summable (fun n : ℕ => a⁻¹ ^ n • Z ^ n) :=
    (hfT_sum.const_smul a).congr fun n => by
      simp only [fT, pow_succ', ← smul_assoc, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
  have htel : (∑' n : ℕ, (a⁻¹ ^ n • Z ^ n - a⁻¹ ^ (n + 1) • Z ^ (n + 1))) = 1 := by
    have hsucc : Summable (fun n : ℕ => a⁻¹ ^ (n + 1) • Z ^ (n + 1)) :=
      hg_sum.comp_injective Nat.succ_injective
    rw [hg_sum.tsum_sub hsucc, hg_sum.tsum_eq_zero_add]
    simp
  have hmul_left : (a • (1 : Matrix (Fin m) (Fin m) ℂ) - Z) * T = 1 := by
    let L : Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
      (LinearMap.mulLeft ℂ (a • (1 : Matrix (Fin m) (Fin m) ℂ) - Z)).toContinuousLinearMap
    change L (∑' n : ℕ, fT n) = 1
    rw [L.map_tsum hfT_sum]
    refine (tsum_congr fun n => ?_).trans htel
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply, fT,
      sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_sub, ← smul_assoc, smul_eq_mul, pow_succ']
    rw [show a⁻¹ * a⁻¹ ^ n * a = a⁻¹ ^ n by field_simp [ha_ne]]
  have hmul_right : T * (a • (1 : Matrix (Fin m) (Fin m) ℂ) - Z) = 1 := by
    let R : Matrix (Fin m) (Fin m) ℂ →L[ℂ] Matrix (Fin m) (Fin m) ℂ :=
      (LinearMap.mulRight ℂ (a • (1 : Matrix (Fin m) (Fin m) ℂ) - Z)).toContinuousLinearMap
    change R (∑' n : ℕ, fT n) = 1
    rw [R.map_tsum hfT_sum]
    refine (tsum_congr fun n => ?_).trans htel
    simp only [R, LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply, fT,
      mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, ← smul_assoc, smul_eq_mul, pow_succ]
    rw [mul_comm (a⁻¹ ^ n) a⁻¹, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
  have hunit : IsUnit (a • (1 : Matrix (Fin m) (Fin m) ℂ) - Z) :=
    ⟨⟨a • 1 - Z, T, hmul_left, hmul_right⟩, rfl⟩
  have hinv_eq : (a • (1 : Matrix (Fin m) (Fin m) ℂ) - Z)⁻¹ = T :=
    Matrix.inv_eq_right_inv hmul_left
  have hprep : ∀ i j : Fin m,
      let F : ℕ → ℝ → ℂ := fun n t =>
        ((Z ^ n) i j / Complex.Gamma (↑((n : ℝ) * β + ν))) *
          (Complex.exp (-((s * t : ℝ) : ℂ)) * ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ))
      (∀ t ∈ Set.Ioi (0 : ℝ), Complex.exp (-((s * t : ℝ) : ℂ)) * matKernel β ν Z t i j = ∑' n, F n t) ∧
      (∀ n, IntegrableOn (F n) (Set.Ioi 0)) ∧
      Summable (fun n => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    intro i j
    refine ⟨?_, fun n => (laplace_rpow (by positivity : 0 < (n : ℝ) * β + ν) hs).1.const_mul _, ?_⟩
    · intro t ht
      simp only [matKernel, Matrix.smul_apply, smul_eq_mul]
      rw [mittagLeffler_entry_eq_tsum hβ hν _ i j]
      have hs1 : Summable (fun n : ℕ => (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ *
          ((((t ^ β : ℝ) : ℂ) • Z) ^ n) i j) :=
        summable_mittagLeffler_entry hβ hν (((t ^ β : ℝ) : ℂ) • Z) i j
      rw [← hs1.tsum_mul_left, ← (hs1.mul_left _).tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_pow,
        ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β]
      have hadd : ((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β) : ℝ) : ℂ) =
          ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add ht]; congr 2; ring
      calc Complex.exp (-((s * t : ℝ) : ℂ)) * (((t ^ (ν - 1) : ℝ) : ℂ) *
              ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ *
                (((t ^ ((n : ℝ) * β) : ℝ) : ℂ) * (Z ^ n) i j)))
          = (Z ^ n) i j / Complex.Gamma (↑((n : ℝ) * β + ν)) *
              (Complex.exp (-((s * t : ℝ) : ℂ)) *
                (((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hadd]
    · refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) (hgeom.mul_left (s ^ ν)⁻¹)
      have hGpos : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
      have hentry : ‖(Z ^ n) i j‖ ≤ M ^ n :=
        (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
          (matrix_pow_row_sum_le Z hM_nn hM n i)
      have hnorm : ∀ t ∈ Set.Ioi (0 : ℝ),
          ‖((Z ^ n) i j / Complex.Gamma (↑((n : ℝ) * β + ν))) *
            (Complex.exp (-((s * t : ℝ) : ℂ)) * ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ))‖ =
          (‖(Z ^ n) i j‖ / Real.Gamma ((n : ℝ) * β + ν)) *
            (Real.exp (-(s * t)) * t ^ ((n : ℝ) * β + ν - 1)) := fun t ht => by
        rw [norm_mul, norm_div, Complex.Gamma_ofReal, Complex.norm_real,
          Real.norm_of_nonneg hGpos.le, norm_mul, Complex.norm_exp, Complex.neg_re,
          Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnorm,
        MeasureTheory.integral_const_mul, (laplace_rpow_real (by positivity : 0 < (n : ℝ) * β + ν) hs).2]
      have hspow : s ^ ((n : ℝ) * β + ν) = (s ^ β) ^ n * s ^ ν := by
        rw [Real.rpow_add hs, ← Real.rpow_natCast (s ^ β) n, ← Real.rpow_mul hs.le, mul_comm β]
      rw [hspow, div_pow]
      have hspν : 0 < s ^ ν := Real.rpow_pos_of_pos hs ν
      have hspβ : 0 < (s ^ β) ^ n := pow_pos (Real.rpow_pos_of_pos hs β) n
      calc ‖(Z ^ n) i j‖ / Real.Gamma ((n : ℝ) * β + ν) *
              (Real.Gamma ((n : ℝ) * β + ν) / ((s ^ β) ^ n * s ^ ν))
          = (s ^ ν)⁻¹ * (‖(Z ^ n) i j‖ / (s ^ β) ^ n) := by field_simp [hGpos.ne', hspν.ne', hspβ.ne']
        _ ≤ (s ^ ν)⁻¹ * (M ^ n / (s ^ β) ^ n) := by gcongr
  refine ⟨hunit, ?_, ?_⟩
  · intro i j
    obtain ⟨heq, hint, hsum⟩ := hprep i j
    refine ⟨(AEStronglyMeasurable.tsum fun n => (hint n).aestronglyMeasurable).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (heq t ht).symm), ?_⟩
    rw [HasFiniteIntegral]
    let Fn : ℕ → ℝ → ℂ := fun n t => ((Z ^ n) i j / Complex.Gamma (↑((n : ℝ) * β + ν))) *
      (Complex.exp (-((s * t : ℝ) : ℂ)) * ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ))
    have hlt : ∫⁻ t in Set.Ioi (0 : ℝ), ‖∑' n : ℕ, Fn n t‖ₑ < ⊤ := by
      calc ∫⁻ t in Set.Ioi (0 : ℝ), ‖∑' n : ℕ, Fn n t‖ₑ
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, ‖Fn n t‖ₑ :=
            lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
        _ = ∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖Fn n t‖ₑ :=
            lintegral_tsum fun n => (hint n).aestronglyMeasurable.enorm
        _ = ∑' n : ℕ, ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), ‖Fn n t‖) :=
            tsum_congr fun n => (MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hint n)).symm
        _ = ENNReal.ofReal (∑' n : ℕ, ∫ t in Set.Ioi (0 : ℝ), ‖Fn n t‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hsum).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hlt
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun t ht => congr_arg enorm (heq t ht)
  · intro i j
    obtain ⟨heq, hint, hsum⟩ := hprep i j
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum,
      hinv_eq, Matrix.smul_apply, smul_eq_mul]
    have hTij : T i j = ∑' n : ℕ, fT n i j := by
      have hs_i : Summable (fun n : ℕ => (fT n i : Fin m → ℂ)) :=
        Pi.summable.mpr fun c => hfT_entry i c
      have h1 : (∑' n : ℕ, (fT n : Fin m → Fin m → ℂ)) i = ∑' n : ℕ, (fT n i : Fin m → ℂ) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => Fin m → ℂ) i).map_tsum hfT_sum
      have h2 : (∑' n : ℕ, (fT n i : Fin m → ℂ)) j = ∑' n : ℕ, fT n i j :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).map_tsum hs_i
      exact (congr_fun h1 j).trans h2
    rw [hTij, ← (hfT_entry i j).tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [MeasureTheory.integral_const_mul, (laplace_rpow (by positivity : 0 < (n : ℝ) * β + ν) hs).2]
    have hGn : Complex.Gamma (↑((n : ℝ) * β + ν)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
    have hspow : ((s ^ ((n : ℝ) * β + ν) : ℝ) : ℂ) = ((s ^ β : ℝ) : ℂ) ^ n * ((s ^ ν : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast (s ^ β) n,
        ← Real.rpow_mul hs.le, mul_comm β, ← Real.rpow_add hs]
    have hsbν : ((s ^ (β - ν) : ℝ) : ℂ) = ((s ^ β : ℝ) : ℂ) / ((s ^ ν : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, ← Real.rpow_sub hs]
    have hsν_ne : ((s ^ ν : ℝ) : ℂ) ≠ 0 := by simp [(Real.rpow_pos_of_pos hs ν).ne']
    simp only [fT, Matrix.smul_apply, smul_eq_mul, a, hspow, hsbν, pow_succ']
    field_simp [hGn, ha_ne, hsν_ne]
    rw [one_div, inv_pow]; field_simp [ha_ne]
    exact (mul_div_mul_right _ _ ha_ne).symm



-- =====================================================================
-- Section 4: Lemma 1 (a)/(b) & Lemma 2 (i)/(ii)
-- =====================================================================

private lemma mlOp_add_fun {β t : ℝ} {μ : ℂ} {f g : ℝ → ℂ}
    (hβ : 0 < β) (ht : 0 < t)
    (hf : IntervalIntegrable (fun τ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * f τ) volume 0 t)
    (hg : IntervalIntegrable (fun τ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * g τ) volume 0 t) :
    mlOp β μ (fun τ => f τ + g τ) t = mlOp β μ f t + mlOp β μ g t := by
  simp only [mlOp, rlInt, if_neg hβ.ne', mul_add]
  rw [intervalIntegral.integral_add hf hg]; ring

private lemma mlOp_congr_Ioc {β t : ℝ} {μ : ℂ} {f g : ℝ → ℂ}
    (hβ : 0 < β) (ht : 0 < t) (hfg : ∀ τ ∈ Set.Ioc 0 t, f τ = g τ) :
    mlOp β μ f t = mlOp β μ g t := by
  simp only [mlOp, rlInt, if_neg hβ.ne']
  rw [hfg t ⟨ht, le_rfl⟩]
  congr 3
  rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by rw [hfg τ hτ]

private lemma mlOpDiff_congr_Ioc {β₁ β₂ t : ℝ} {μ : ℂ} {f g : ℝ → ℂ}
    (hβ₁ : 0 < β₁) (hβ₂ : β₁ < β₂) (ht : 0 < t) (hfg : ∀ τ ∈ Set.Ioc 0 t, f τ = g τ) :
    mlOpDiff β₁ β₂ μ f t = mlOpDiff β₁ β₂ μ g t := by
  simp only [mlOpDiff, rlInt, if_neg (show β₂ - β₁ ≠ 0 by linarith), if_neg (show β₂ ≠ 0 by linarith)]
  congr 1
  · congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by rw [hfg τ hτ]
  · congr 2
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by rw [hfg τ hτ]

private noncomputable def mlDerivFun (β ν : ℝ) (μ : ℂ) (k : ℕ) (r : ℝ) : ℂ :=
  ((r ^ ((k : ℝ) * β + ν - 1) / (k.factorial : ℝ) : ℝ) : ℂ) *
    iteratedDeriv k (mlScalar β ν) (((r ^ β : ℝ) : ℂ) * μ)

private lemma mlDerivFun_eq_tsum {β ν r : ℝ} {μ : ℂ} {k : ℕ}
    (hβ : 0 < β) (hν : 0 < ν) (hr : 0 < r) :
    mlDerivFun β ν μ k r =
      ∑' n : ℕ, (((n + k).choose k : ℂ) * μ ^ n) /
        Complex.Gamma (↑((n : ℝ) * β + ((k : ℝ) * β + ν))) *
        ((r ^ ((n : ℝ) * β + ((k : ℝ) * β + ν) - 1) : ℝ) : ℂ) := by
  unfold mlDerivFun
  rw [mlScalar_iteratedDeriv hβ hν k]
  have hs : Summable (fun n : ℕ => (((n + k).factorial / n.factorial : ℕ) : ℂ) *
      (((r ^ β : ℝ) : ℂ) * μ) ^ n / Complex.Gamma (↑(((n + k : ℕ) : ℝ) * β + ν))) :=
    (summable_desc_pow_div_Gamma hβ hν (show 0 ≤ r ^ β * ‖μ‖ by positivity) k).of_norm_bounded (fun n => by
      have hpos : 0 < Real.Gamma (((n + k : ℕ) : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
      rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hpos.le])
  rw [← hs.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hfac : (((n + k).factorial / n.factorial : ℕ) : ℂ) = (k.factorial : ℂ) * ((n + k).choose k : ℂ) := by
    exact_mod_cast (choose_mul_fac_eq_div n k)
  have hpow : (((r ^ β : ℝ) : ℂ) * μ) ^ n = ((r ^ ((n : ℝ) * β) : ℝ) : ℂ) * μ ^ n := by
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (r ^ β) n,
      ← Real.rpow_mul hr.le, mul_comm β]
  have hrpow : ((r ^ ((k : ℝ) * β + ν - 1) : ℝ) : ℂ) * ((r ^ ((n : ℝ) * β) : ℝ) : ℂ) =
      ((r ^ ((n : ℝ) * β + ((k : ℝ) * β + ν) - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hr]; congr 2; ring
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hidx : ((n + k : ℕ) : ℝ) * β + ν = (n : ℝ) * β + ((k : ℝ) * β + ν) := by push_cast; ring
  rw [hfac, hpow, hidx, Complex.ofReal_div, Complex.ofReal_natCast]
  calc ((r ^ ((k : ℝ) * β + ν - 1) : ℝ) : ℂ) / (k.factorial : ℂ) *
          (((k.factorial : ℂ) * ((n + k).choose k : ℂ)) * (((r ^ ((n : ℝ) * β) : ℝ) : ℂ) * μ ^ n) /
            Complex.Gamma (↑((n : ℝ) * β + ((k : ℝ) * β + ν))))
      = (((n + k).choose k : ℂ) * μ ^ n) / Complex.Gamma (↑((n : ℝ) * β + ((k : ℝ) * β + ν))) *
          (((r ^ ((k : ℝ) * β + ν - 1) : ℝ) : ℂ) * ((r ^ ((n : ℝ) * β) : ℝ) : ℂ)) := by
          field_simp [hk_ne]
    _ = _ := by rw [hrpow]

private lemma rlInt_mlDerivFun {α β ν t : ℝ} {μ : ℂ} {k : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t) :
    rlInt α (mlDerivFun β ν μ k) t =
      ∑' n : ℕ, (((n + k).choose k : ℂ) * μ ^ n) /
        Complex.Gamma (↑((n : ℝ) * β + ((k : ℝ) * β + ν + α))) *
        ((t ^ ((n : ℝ) * β + ((k : ℝ) * β + ν + α) - 1) : ℝ) : ℂ) := by
  have hcongr : rlInt α (mlDerivFun β ν μ k) t =
      rlInt α (fun r => ∑' n : ℕ, (((n + k).choose k : ℂ) * μ ^ n) /
        Complex.Gamma (↑((n : ℝ) * β + ((k : ℝ) * β + ν))) *
        ((r ^ ((n : ℝ) * β + ((k : ℝ) * β + ν) - 1) : ℝ) : ℂ)) t := by
    rw [rlInt, if_neg hα.ne', rlInt, if_neg hα.ne']
    congr 1; rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
      rw [mlDerivFun_eq_tsum hβ hν hτ.1]
  rw [hcongr]
  have ha : Summable (fun n : ℕ => ‖((n + k).choose k : ℂ) * μ ^ n‖ * t ^ ((n : ℝ) * β) /
      Real.Gamma ((n : ℝ) * β + ((k : ℝ) * β + ν))) := by
    refine (summable_choose_pow_div_Gamma hβ hν (show 0 ≤ ‖μ‖ * t ^ β by positivity) k).congr fun n => ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow, mul_pow, ← Real.rpow_natCast (t ^ β) n,
      ← Real.rpow_mul ht.le, mul_comm β, show ((n + k : ℕ) : ℝ) * β + ν = (n : ℝ) * β + ((k : ℝ) * β + ν) by push_cast; ring]
    ring
  refine (rlInt_series_pow hα hβ (by positivity : 0 < (k : ℝ) * β + ν) ht ha).trans (tsum_congr fun n => ?_)
  rw [show (n : ℝ) * β + ((k : ℝ) * β + ν) + α = (n : ℝ) * β + ((k : ℝ) * β + ν + α) by ring]

private lemma mlOp_mlDerivFun_succ {β ν t : ℝ} {μ : ℂ} {k : ℕ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t) :
    mlOp β μ (mlDerivFun β ν μ (k + 1)) t = rlInt β (mlDerivFun β ν μ k) t := by
  unfold mlOp
  rw [mlDerivFun_eq_tsum hβ hν ht, rlInt_mlDerivFun hβ hβ hν ht, rlInt_mlDerivFun hβ hβ hν ht]
  have hs1 : Summable (fun n : ℕ => (((n + (k + 1)).choose (k + 1) : ℂ) * μ ^ n) /
      Complex.Gamma (↑((n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν))) *
      ((t ^ ((n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν) - 1) : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded
      ((summable_choose_pow_div_Gamma hβ hν (show 0 ≤ ‖μ‖ * t ^ β by positivity) (k + 1)).mul_left
        (t ^ (((k + 1 : ℕ) : ℝ) * β + ν - 1))) fun n => ?_
    have hG : 0 < Real.Gamma ((n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν)) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.Gamma_ofReal,
      Complex.norm_real, Real.norm_of_nonneg hG.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      show (n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν) - 1 = (((k + 1 : ℕ) : ℝ) * β + ν - 1) + (n : ℝ) * β by ring,
      Real.rpow_add ht, mul_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β,
      show ((n + (k + 1) : ℕ) : ℝ) * β + ν = (n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν) by push_cast; ring]
    ring_nf; rfl
  have hs2 : Summable (fun n : ℕ => μ * ((((n + (k + 1)).choose (k + 1) : ℂ) * μ ^ n) /
      Complex.Gamma (↑((n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β))) *
      ((t ^ ((n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β) - 1) : ℝ) : ℂ))) := by
    have h1 : Summable (fun n : ℕ => (((n + (k + 1)).choose (k + 1) : ℂ) * μ ^ (n + 1)) /
        Complex.Gamma (↑(((n + 1 : ℕ) : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν))) *
        ((t ^ (((n + 1 : ℕ) : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν) - 1) : ℝ) : ℂ)) := by
      refine Summable.of_norm_bounded
        (((summable_choose_pow_div_Gamma hβ hν (show 0 ≤ ‖μ‖ * t ^ β by positivity) (k + 1)).comp_injective
          Nat.succ_injective).mul_left (t ^ (((k + 1 : ℕ) : ℝ) * β + ν - 1))) fun n => ?_
      -- Bound C(n+k+1, k+1) ≤ C(n+1+k+1, k+1)
      have hch : ((n + (k + 1)).choose (k + 1) : ℝ) ≤ ((n + 1 + (k + 1)).choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose (k + 1) (by omega)
      have hG : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν)) := Real.Gamma_pos_of_pos (by positivity)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.Gamma_ofReal,
        Complex.norm_real, Real.norm_of_nonneg hG.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        show ((n + 1 : ℕ) : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν) - 1 = (((k + 1 : ℕ) : ℝ) * β + ν - 1) + ((n + 1 : ℕ) : ℝ) * β by ring,
        Real.rpow_add ht]
      have hidx : ((n + 1 + (k + 1) : ℕ) : ℝ) * β + ν = ((n + 1 : ℕ) : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν) := by push_cast; ring
      change ((n + (k + 1)).choose (k + 1) : ℝ) * ‖μ‖ ^ (n + 1) /
          Real.Gamma (((n + 1 : ℕ) : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν)) *
          (t ^ (((k + 1 : ℕ) : ℝ) * β + ν - 1) * t ^ (((n + 1 : ℕ) : ℝ) * β)) ≤
        t ^ (((k + 1 : ℕ) : ℝ) * β + ν - 1) *
          (((n + 1 + (k + 1)).choose (k + 1) : ℝ) * (‖μ‖ * t ^ β) ^ (n + 1) /
            Real.Gamma (((n + 1 + (k + 1) : ℕ) : ℝ) * β + ν))
      rw [hidx, mul_pow, ← Real.rpow_natCast (t ^ β) (n + 1), ← Real.rpow_mul ht.le, mul_comm β]
      have hpos_r : 0 ≤ t ^ (((k + 1 : ℕ) : ℝ) * β + ν - 1) := Real.rpow_nonneg ht.le _
      have hpos_p : 0 ≤ ‖μ‖ ^ (n + 1) * t ^ (((n + 1 : ℕ) : ℝ) * β) := by positivity
      calc ((n + (k + 1)).choose (k + 1) : ℝ) * ‖μ‖ ^ (n + 1) / Real.Gamma _ *
              (t ^ (((k + 1 : ℕ) : ℝ) * β + ν - 1) * t ^ (((n + 1 : ℕ) : ℝ) * β))
          = t ^ (((k + 1 : ℕ) : ℝ) * β + ν - 1) * (((n + (k + 1)).choose (k + 1) : ℝ) *
              (‖μ‖ ^ (n + 1) * t ^ (((n + 1 : ℕ) : ℝ) * β)) / Real.Gamma _) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hch hpos_p) hG.le) hpos_r
    refine h1.congr fun n => ?_
    rw [show (n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β) = ((n + 1 : ℕ) : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν) by push_cast; ring,
      pow_succ']; ring
  have hs2' : Summable (fun n : ℕ => (((n + (k + 1)).choose (k + 1) : ℂ) * μ ^ n) /
      Complex.Gamma (↑((n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β))) *
      ((t ^ ((n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β) - 1) : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded
      ((summable_choose_pow_div_Gamma hβ (show 0 < ν + β by linarith)
        (show 0 ≤ ‖μ‖ * t ^ β by positivity) (k + 1)).mul_left
        (t ^ (((k + 1 : ℕ) : ℝ) * β + ν + β - 1))) fun n => ?_
    have hG : 0 < Real.Gamma ((n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β)) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.Gamma_ofReal,
      Complex.norm_real, Real.norm_of_nonneg hG.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      show (n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β) - 1 = (((k + 1 : ℕ) : ℝ) * β + ν + β - 1) + (n : ℝ) * β by ring,
      Real.rpow_add ht, mul_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β,
      show ((n + (k + 1) : ℕ) : ℝ) * β + (ν + β) = (n : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β) by push_cast; ring]
    ring_nf; rfl
  have h2_eq := (hs2'.tsum_mul_left μ).symm
  rw [h2_eq, hs1.tsum_eq_zero_add, add_sub_assoc]
  have hsub_eq := (hs1.comp_injective Nat.succ_injective).tsum_sub hs2
  dsimp only [Function.comp_apply] at hsub_eq
  rw [← hsub_eq]
  have hs_rhs : Summable (fun n : ℕ => (((n + k).choose k : ℂ) * μ ^ n) /
      Complex.Gamma (↑((n : ℝ) * β + ((k : ℝ) * β + ν + β))) *
      ((t ^ ((n : ℝ) * β + ((k : ℝ) * β + ν + β) - 1) : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded
      ((summable_choose_pow_div_Gamma hβ (show 0 < ν + β by linarith)
        (show 0 ≤ ‖μ‖ * t ^ β by positivity) k).mul_left (t ^ ((k : ℝ) * β + ν + β - 1))) fun n => ?_
    have hG : 0 < Real.Gamma ((n : ℝ) * β + ((k : ℝ) * β + ν + β)) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.Gamma_ofReal,
      Complex.norm_real, Real.norm_of_nonneg hG.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      show (n : ℝ) * β + ((k : ℝ) * β + ν + β) - 1 = ((k : ℝ) * β + ν + β - 1) + (n : ℝ) * β by ring,
      Real.rpow_add ht, mul_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β,
      show ((n + k : ℕ) : ℝ) * β + (ν + β) = (n : ℝ) * β + ((k : ℝ) * β + ν + β) by push_cast; ring]
    ring_nf; rfl
  rw [hs_rhs.tsum_eq_zero_add]
  congr 1
  · simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, zero_mul, Nat.cast_zero]
    rw [show (((k + 1 : ℕ) : ℝ) * β + ν) = (k : ℝ) * β + ν + β by push_cast; ring]
  · refine tsum_congr fun m => ?_
    have hidx : ((m + 1 : ℕ) : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν) =
        (m : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β) := by push_cast; ring
    have hidx2 : ((m + 1 : ℕ) : ℝ) * β + ((k : ℝ) * β + ν + β) =
        (m : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β) := by push_cast; ring
    have hpas : ((m + 1 + (k + 1)).choose (k + 1) : ℂ) - ((m + (k + 1)).choose (k + 1) : ℂ) =
        ((m + 1 + k).choose k : ℂ) := by
      have hp := Nat.choose_succ_succ (m + 1 + k) k
      simp only [Nat.succ_eq_add_one] at hp
      rw [show m + 1 + k + 1 = m + 1 + (k + 1) by omega, show m + 1 + k = m + (k + 1) by omega] at hp
      have hp_c : ((m + 1 + (k + 1)).choose (k + 1) : ℂ) =
          ((m + (k + 1)).choose k : ℂ) + ((m + (k + 1)).choose (k + 1) : ℂ) := by exact_mod_cast hp
      rw [show m + 1 + k = m + (k + 1) by omega]; linear_combination hp_c
    rw [hidx, hidx2, pow_succ']
    linear_combination (μ * μ ^ m / Complex.Gamma (↑((m : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β))) *
      ((t ^ ((m : ℝ) * β + (((k + 1 : ℕ) : ℝ) * β + ν + β) - 1) : ℝ) : ℂ)) * hpas

private lemma mlDerivFun_continuousOn_bound {β ν T : ℝ} {μ : ℂ} {k : ℕ}
    (hβ : 0 < β) (hν : 0 < ν) :
    ContinuousOn (mlDerivFun β ν μ k) (Set.Ioc 0 T) ∧
    ∃ M : ℝ, ∀ r ∈ Set.Ioc 0 T, ‖mlDerivFun β ν μ k r‖ ≤ M * r ^ ((k : ℝ) * β + ν - 1) := by
  have hcont : ContinuousOn (mlDerivFun β ν μ k) (Set.Ioc 0 T) := fun r hr => by
    have hd : Continuous (iteratedDeriv k (mlScalar β ν)) := by
      have heq : iteratedDeriv k (mlScalar β ν) = fun z =>
          ∑' n : ℕ, (((n + k).factorial / n.factorial : ℕ) : ℂ) * z ^ n /
            Complex.Gamma (↑(((n + k : ℕ) : ℝ) * β + ν)) := funext (mlScalar_iteratedDeriv hβ hν k)
      rw [heq]
      exact (show Differentiable ℂ (fun w : ℂ =>
        ∑' n : ℕ, (((n + k).factorial / n.factorial : ℕ) : ℂ) * w ^ n /
          Complex.Gamma (↑(((n + k : ℕ) : ℝ) * β + ν))) from
        fun z => (mlScalar_hasDerivAt_series hβ hν k z).differentiableAt).continuous
    exact ((Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_rpow_const r _ (Or.inl hr.1.ne')).div_const _)).mul
      (hd.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const r β (Or.inl hr.1.ne'))).mul continuousAt_const))).continuousWithinAt
  refine ⟨hcont, ∑' n : ℕ, ((n + k).choose k : ℝ) * (T ^ β * ‖μ‖) ^ n /
      Real.Gamma (((n + k : ℕ) : ℝ) * β + ν), fun r hr => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le hr.1 hr.2
  rw [mlDerivFun_eq_tsum hβ hν hr.1]
  have hs := summable_choose_pow_div_Gamma hβ hν (show 0 ≤ T ^ β * ‖μ‖ by positivity) k
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hs.mul_left (r ^ ((k : ℝ) * β + ν - 1)))
    have hG : 0 < Real.Gamma ((n : ℝ) * β + ((k : ℝ) * β + ν)) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.Gamma_ofReal,
      Complex.norm_real, Real.norm_of_nonneg hG.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _),
      show (n : ℝ) * β + ((k : ℝ) * β + ν) - 1 = ((k : ℝ) * β + ν - 1) + (n : ℝ) * β by ring,
      Real.rpow_add hr.1,
      show ((n + k : ℕ) : ℝ) * β + ν = (n : ℝ) * β + ((k : ℝ) * β + ν) by push_cast; ring,
      mul_pow, ← Real.rpow_natCast (T ^ β) n, ← Real.rpow_mul (hr.1.le.trans hr.2), mul_comm β]
    have hle := Real.rpow_le_rpow hr.1.le hr.2 (mul_nonneg (Nat.cast_nonneg n) hβ.le)
    calc ((n + k).choose k : ℝ) * ‖μ‖ ^ n / Real.Gamma _ * (r ^ ((k : ℝ) * β + ν - 1) * r ^ ((n : ℝ) * β))
        = r ^ ((k : ℝ) * β + ν - 1) * (((n + k).choose k : ℝ) * (r ^ ((n : ℝ) * β) * ‖μ‖ ^ n) / Real.Gamma _) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)) hG.le)
          (Real.rpow_nonneg hr.1.le _)
  · rw [← hs.tsum_mul_right]
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ (hs.mul_right _)
    · have hG : 0 < Real.Gamma ((n : ℝ) * β + ((k : ℝ) * β + ν)) := Real.Gamma_pos_of_pos (by positivity)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.Gamma_ofReal,
        Complex.norm_real, Real.norm_of_nonneg hG.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _),
        show (n : ℝ) * β + ((k : ℝ) * β + ν) - 1 = ((k : ℝ) * β + ν - 1) + (n : ℝ) * β by ring,
        Real.rpow_add hr.1,
        show ((n + k : ℕ) : ℝ) * β + ν = (n : ℝ) * β + ((k : ℝ) * β + ν) by push_cast; ring,
        mul_pow, ← Real.rpow_natCast (T ^ β) n, ← Real.rpow_mul (hr.1.le.trans hr.2), mul_comm β]
      have hle := Real.rpow_le_rpow hr.1.le hr.2 (mul_nonneg (Nat.cast_nonneg n) hβ.le)
      calc ((n + k).choose k : ℝ) * ‖μ‖ ^ n / Real.Gamma _ * (r ^ ((k : ℝ) * β + ν - 1) * r ^ ((n : ℝ) * β))
          = ((n + k).choose k : ℝ) * (r ^ ((n : ℝ) * β) * ‖μ‖ ^ n) / Real.Gamma _ * r ^ ((k : ℝ) * β + ν - 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)) hG.le)
            (Real.rpow_nonneg hr.1.le _)
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hs.mul_right (r ^ ((k : ℝ) * β + ν - 1)))
      have hG : 0 < Real.Gamma ((n : ℝ) * β + ((k : ℝ) * β + ν)) := Real.Gamma_pos_of_pos (by positivity)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.Gamma_ofReal,
        Complex.norm_real, Real.norm_of_nonneg hG.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _),
        show (n : ℝ) * β + ((k : ℝ) * β + ν) - 1 = ((k : ℝ) * β + ν - 1) + (n : ℝ) * β by ring,
        Real.rpow_add hr.1,
        show ((n + k : ℕ) : ℝ) * β + ν = (n : ℝ) * β + ((k : ℝ) * β + ν) by push_cast; ring,
        mul_pow, ← Real.rpow_natCast (T ^ β) n, ← Real.rpow_mul (hr.1.le.trans hr.2), mul_comm β]
      have hle := Real.rpow_le_rpow hr.1.le hr.2 (mul_nonneg (Nat.cast_nonneg n) hβ.le)
      calc ((n + k).choose k : ℝ) * ‖μ‖ ^ n / Real.Gamma _ * (r ^ ((k : ℝ) * β + ν - 1) * r ^ ((n : ℝ) * β))
          = ((n + k).choose k : ℝ) * (r ^ ((n : ℝ) * β) * ‖μ‖ ^ n) / Real.Gamma _ * r ^ ((k : ℝ) * β + ν - 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)) hG.le)
            (Real.rpow_nonneg hr.1.le _)

private lemma rlInt_singular_bound {α γ T M : ℝ} {f : ℝ → ℂ}
    (hα : 0 < α) (hγ : 0 < γ) (hT : 0 < T)
    (hf : ContinuousOn f (Set.Ioc 0 T)) (hM : ∀ τ ∈ Set.Ioc 0 T, ‖f τ‖ ≤ M * τ ^ (γ - 1)) :
    ContinuousOn (rlInt α f) (Set.Ioc 0 T) ∧
    ∃ M' : ℝ, ∀ t ∈ Set.Ioc 0 T, ‖rlInt α f t‖ ≤ M' * t ^ (α + γ - 1) := by
  have hM_nn : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM T ⟨hT, le_rfl⟩)) (Real.rpow_pos_of_pos hT _)
  have hbd : ∀ t ∈ Set.Ioc 0 T, ‖rlInt α f t‖ ≤
      (M * Real.Gamma γ / Real.Gamma (α + γ)) * t ^ (α + γ - 1) := fun t ht => by
    rw [rlInt, if_neg hα.ne', norm_mul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hα).le]
    have hle : ‖∫ τ in (0 : ℝ)..t, (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ‖ ≤
        ∫ τ in (0 : ℝ)..t, M * (τ ^ (γ - 1) * (t - τ) ^ (α - 1)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1.le ?_ ?_
      · filter_upwards with τ hτ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
        calc (t - τ) ^ (α - 1) * ‖f τ‖
            ≤ (t - τ) ^ (α - 1) * (M * τ ^ (γ - 1)) :=
              mul_le_mul_of_nonneg_left (hM τ ⟨hτ.1, hτ.2.trans ht.2⟩) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
          _ = M * (τ ^ (γ - 1) * (t - τ) ^ (α - 1)) := by ring
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
          (((MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc)).mp
            ((integrable_rpow_prod_Ioo hγ hα ht.1).const_mul M))
    rw [intervalIntegral.integral_const_mul, real_beta_integral_eq hγ hα ht.1] at hle
    calc (Real.Gamma α)⁻¹ * ‖∫ τ in (0 : ℝ)..t, (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ‖
        ≤ (Real.Gamma α)⁻¹ * (M * (Real.Gamma γ * Real.Gamma α / Real.Gamma (γ + α) * t ^ (γ + α - 1))) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα).le)
      _ = (M * Real.Gamma γ / Real.Gamma (α + γ)) * t ^ (α + γ - 1) := by
          rw [show γ + α = α + γ by ring]; field_simp [(Real.Gamma_pos_of_pos hα).ne']
  have hcont : ContinuousOn (rlInt α f) (Set.Ioc 0 T) := fun t0 ht0 => by
    -- On [t0/2, T], split ∫_0^t = ∫_0^{t0/4} (continuous kernel!) + ∫_{t0/4}^t (volConv_continuousOn on bounded f!)
    set δ := t0 / 2 with hδ_def
    have hδ_pos : 0 < δ := by linarith [ht0.1]
    let g1 : ℝ → ℂ := fun t => ∫ τ in (0 : ℝ)..δ, (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ
    let f_shift : ℝ → ℂ := fun u => f (δ + u)
    have hf_shift_c : ContinuousOn f_shift (Set.Icc 0 (T - δ)) :=
      hf.comp (continuous_const.add continuous_id).continuousOn fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hg2_c : ContinuousOn (fun t : ℝ =>
        volConv (fun r => ((r ^ (α - 1) : ℝ) : ℂ)) f_shift (t - δ)) (Set.Icc δ T) :=
      (volConv_continuousOn hα (by linarith [ht0.2] : 0 < T - δ)
        (fun r hr => (Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_rpow_const r (α - 1) (Or.inl hr.1.ne'))).continuousWithinAt)
        hf_shift_c (Mf := 1) (fun r hr => by
          dsimp only [Function.comp_apply]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _), one_mul])).comp
        (continuous_id.sub continuous_const).continuousOn fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont_sub : ContinuousOn (rlInt α f) (Set.Icc (3 * t0 / 4) T) := by
      have hg1_c : ContinuousOn g1 (Set.Icc (3 * t0 / 4) T) := by
        have hg1_eq : g1 = fun t => ∫ τ in Set.Ioc (0 : ℝ) δ, (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ :=
          funext fun t => intervalIntegral.integral_of_le hδ_pos.le
        rw [hg1_eq]
        refine MeasureTheory.continuousOn_of_dominated
          (bound := fun τ : ℝ => (min (t0 / 4) 1) ^ (α - 1) * (M * τ ^ (γ - 1)) +
            (max T 1) ^ (α - 1) * (M * τ ^ (γ - 1))) ?_ ?_ ?_ ?_
        · intro t ht
          have hker_c : ContinuousOn (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ)) (Set.Ioc 0 δ) :=
            fun τ hτ => (Complex.continuous_ofReal.continuousAt.comp
              ((Real.continuousAt_rpow_const (t - τ) (α - 1) (Or.inl (by linarith [ht.1, hτ.2]))).comp
                (continuousAt_const.sub continuousAt_id))).continuousWithinAt
          exact (hker_c.mul (hf.mono (Set.Ioc_subset_Ioc_right (by linarith [ht0.2])))).aestronglyMeasurable measurableSet_Ioc
        · intro t ht
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          have hd_lo : t0 / 4 ≤ t - τ := by linarith [ht.1, hτ.2]
          have hd_hi : t - τ ≤ T := by linarith [ht.2, hτ.1]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
          have hpow_bd : (t - τ) ^ (α - 1) ≤ (min (t0 / 4) 1) ^ (α - 1) + (max T 1) ^ (α - 1) := by
            by_cases hα1 : α - 1 ≤ 0
            · have := Real.rpow_le_rpow_of_nonpos (lt_min (by linarith [ht0.1]) one_pos)
                ((min_le_left _ _).trans hd_lo) hα1
              linarith [Real.rpow_nonneg (le_trans zero_le_one (le_max_right T 1)) (α - 1)]
            · push Not at hα1
              have := Real.rpow_le_rpow (by linarith) (hd_hi.trans (le_max_left T 1)) hα1.le
              linarith [Real.rpow_nonneg (le_min (by linarith [ht0.1]) zero_le_one : 0 ≤ min (t0 / 4) 1) (α - 1)]
          calc (t - τ) ^ (α - 1) * ‖f τ‖
              ≤ ((min (t0 / 4) 1) ^ (α - 1) + (max T 1) ^ (α - 1)) * (M * τ ^ (γ - 1)) :=
                mul_le_mul hpow_bd (hM τ ⟨hτ.1, hτ.2.trans (by linarith [ht0.2])⟩)
                  (norm_nonneg _) (add_nonneg (Real.rpow_nonneg (le_min (by linarith [ht0.1]) zero_le_one) _) (Real.rpow_nonneg (le_trans zero_le_one (le_max_right T 1)) _))
            _ = _ := by ring
        · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
            ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (by linarith : -1 < γ - 1)).const_mul
              (((min (t0 / 4) 1) ^ (α - 1) + (max T 1) ^ (α - 1)) * M))).congr_fun
            (fun τ _ => by ring) measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          intro t ht
          exact ((Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuousAt_rpow_const (t - τ) (α - 1) (Or.inl (by linarith [ht.1, hτ.2] : t - τ ≠ 0))).comp
              (f := fun s : ℝ => s - τ) (continuousAt_id.sub continuousAt_const))).mul continuousAt_const).continuousWithinAt
      have heq_on : ∀ t ∈ Set.Icc (3 * t0 / 4) T,
          rlInt α f t = (Complex.Gamma (α : ℂ))⁻¹ * (g1 t + volConv (fun r => ((r ^ (α - 1) : ℝ) : ℂ)) f_shift (t - δ)) := by
        intro t ht
        rw [rlInt, if_neg hα.ne']; congr 1
        have h1 : IntervalIntegrable (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ) volume 0 δ := by
          have hdom := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (by linarith : -1 < γ - 1)).const_mul
            (((min (t0 / 4) 1) ^ (α - 1) + (max T 1) ^ (α - 1)) * M)
          refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr ?_
          refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp hdom).mono' ?_ ?_
          · have hker_c : ContinuousOn (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ)) (Set.Ioc 0 δ) :=
              fun τ hτ => (Complex.continuous_ofReal.continuousAt.comp
                ((Real.continuousAt_rpow_const (t - τ) (α - 1) (Or.inl (by linarith [ht.1, hτ.2]))).comp
                  (continuousAt_const.sub continuousAt_id))).continuousWithinAt
            exact (hker_c.mul (hf.mono (Set.Ioc_subset_Ioc_right (by linarith [ht0.2])))).aestronglyMeasurable measurableSet_Ioc
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
            have hd_lo : t0 / 4 ≤ t - τ := by linarith [ht.1, hτ.2]
            have hd_hi : t - τ ≤ T := by linarith [ht.2, hτ.1]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
            have hpow_bd : (t - τ) ^ (α - 1) ≤ (min (t0 / 4) 1) ^ (α - 1) + (max T 1) ^ (α - 1) := by
              by_cases hα1 : α - 1 ≤ 0
              · have := Real.rpow_le_rpow_of_nonpos (lt_min (by linarith [ht0.1]) one_pos)
                  ((min_le_left _ _).trans hd_lo) hα1
                linarith [Real.rpow_nonneg (le_trans zero_le_one (le_max_right T 1)) (α - 1)]
              · push Not at hα1
                have := Real.rpow_le_rpow (by linarith) (hd_hi.trans (le_max_left T 1)) hα1.le
                linarith [Real.rpow_nonneg (le_min (by linarith [ht0.1]) zero_le_one : 0 ≤ min (t0 / 4) 1) (α - 1)]
            calc (t - τ) ^ (α - 1) * ‖f τ‖
                ≤ ((min (t0 / 4) 1) ^ (α - 1) + (max T 1) ^ (α - 1)) * (M * τ ^ (γ - 1)) :=
                  mul_le_mul hpow_bd (hM τ ⟨hτ.1, hτ.2.trans (by linarith [ht0.2])⟩) (norm_nonneg _) (add_nonneg (Real.rpow_nonneg (le_min (by linarith [ht0.1]) zero_le_one) _) (Real.rpow_nonneg (le_trans zero_le_one (le_max_right T 1)) _))
              _ = _ := by ring
        have h2 : IntervalIntegrable (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ) volume δ t := by
          obtain ⟨Mf2, hMf2⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (hf.mono (Set.Icc_subset_Ioc_left hδ_pos))
          have hdom := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - δ)
            (by linarith : -1 < α - 1)).comp_sub_left t |>.const_mul Mf2
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.1]),
            ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
          have hker_int : IntegrableOn (fun τ : ℝ => Mf2 * (t - τ) ^ (α - 1)) (Set.Ioo δ t) := by
            have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.1] : 0 ≤ t - δ)).mp
              (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - δ) (by linarith : -1 < α - 1))).integrable_indicator measurableSet_Ioc
            have hsc := this.comp_sub_left t
            exact IntegrableOn.congr_fun ((hsc.integrableOn (s := Set.Ioo δ t)).const_mul Mf2) (fun τ hτ => by
              rw [Set.indicator_of_mem (show t - τ ∈ Set.Ioc 0 (t - δ) from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)]) measurableSet_Ioo
          refine hker_int.mono' ?_ ?_
          · have hker_c : ContinuousOn (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ)) (Set.Ioo δ t) :=
              fun τ hτ => (Complex.continuous_ofReal.continuousAt.comp
                ((Real.continuousAt_rpow_const (t - τ) (α - 1) (Or.inl (sub_pos.mpr hτ.2).ne')).comp
                  (continuousAt_const.sub continuousAt_id))).continuousWithinAt
            exact (hker_c.mul (hf.mono (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc hδ_pos.le ht.2)))).aestronglyMeasurable measurableSet_Ioo
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _), mul_comm Mf2]
            exact mul_le_mul_of_nonneg_left (hMf2 τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        congr 1
        rw [volConv_comm, volConv]
        have hsh := intervalIntegral.integral_comp_add_left
          (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ) δ (a := 0) (b := t - δ)
        simp only [add_zero, add_sub_cancel] at hsh
        rw [← hsh]
        exact intervalIntegral.integral_congr fun u _ => by simp only [f_shift]; ring_nf
      exact (continuousOn_const.mul (hg1_c.add (hg2_c.mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩)))).congr heq_on
    by_cases htT : t0 = T
    · subst htT
      have hnh : Set.Icc (3 * t0 / 4) t0 ∈ 𝓝[Set.Ioc 0 t0] t0 :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Ioi (3 * t0 / 4), Ioi_mem_nhds (by linarith),
          fun x ⟨hx1, hx2⟩ => ⟨hx1.le, hx2.2⟩⟩
      exact (hcont_sub t0 ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin hnh
    · have ht_lt : t0 < T := lt_of_le_of_ne ht0.2 htT
      exact (hcont_sub.continuousAt (Icc_mem_nhds (by linarith) ht_lt)).continuousWithinAt
  exact ⟨hcont, _, hbd⟩

private lemma mlOp_comm_rlInt {α β γ t M : ℝ} {μ : ℂ} {f : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (ht : 0 < t)
    (hf : ContinuousOn f (Set.Ioc 0 t)) (hM : ∀ τ ∈ Set.Ioc 0 t, ‖f τ‖ ≤ M * τ ^ (γ - 1)) :
    mlOp β μ (rlInt α f) t = rlInt α (mlOp β μ f) t := by
  unfold mlOp
  have hcomm : rlInt β (rlInt α f) t = rlInt α (rlInt β f) t := by
    rw [rlInt_semigroup_singular hβ hα hγ ht hf hM,
      rlInt_semigroup_singular hα hβ hγ ht hf hM]
    congr 1; ring
  rw [hcomm]
  have ⟨hrc, M', hM'⟩ := rlInt_singular_bound hβ hγ ht hf hM
  have hf_int : IntervalIntegrable (fun τ => (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le, ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
    refine ((integrable_rpow_prod_Ioo hγ hα ht).const_mul M).mono'
      ((show ContinuousOn (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ) (Set.Ioo 0 t) from
        fun τ hτ => ((Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_rpow_const (t - τ) (α - 1) (Or.inl (sub_pos.mpr hτ.2).ne')).comp
            (continuousAt_const.sub continuousAt_id))).mul
          (hf.continuousAt (Ioc_mem_nhds hτ.1 hτ.2))).continuousWithinAt).aestronglyMeasurable measurableSet_Ioo)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ; have hτ : τ ∈ Set.Ioc 0 t := ⟨hτ.1, hτ.2.le⟩
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
          calc (t - τ) ^ (α - 1) * ‖f τ‖
              ≤ (t - τ) ^ (α - 1) * (M * τ ^ (γ - 1)) :=
                mul_le_mul_of_nonneg_left (hM τ hτ) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
            _ = M * (τ ^ (γ - 1) * (t - τ) ^ (α - 1)) := by ring)
  have hrf_int : IntervalIntegrable (fun τ => (((t - τ) ^ (α - 1) : ℝ) : ℂ) * (μ * rlInt β f τ)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le, ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
    refine ((integrable_rpow_prod_Ioo (by linarith : 0 < β + γ) hα ht).const_mul (‖μ‖ * M')).mono'
      ((show ContinuousOn (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ) * (μ * rlInt β f τ)) (Set.Ioo 0 t) from
        fun τ hτ => ((Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_rpow_const (t - τ) (α - 1) (Or.inl (sub_pos.mpr hτ.2).ne')).comp
            (continuousAt_const.sub continuousAt_id))).mul
          (continuousAt_const.mul (hrc.continuousAt (Ioc_mem_nhds hτ.1 hτ.2)))).continuousWithinAt).aestronglyMeasurable measurableSet_Ioo)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ; have hτ : τ ∈ Set.Ioc 0 t := ⟨hτ.1, hτ.2.le⟩
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)]
          calc (t - τ) ^ (α - 1) * (‖μ‖ * ‖rlInt β f τ‖)
              ≤ (t - τ) ^ (α - 1) * (‖μ‖ * (M' * τ ^ (β + γ - 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM' τ hτ) (norm_nonneg μ))
                  (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)
            _ = ‖μ‖ * M' * (τ ^ (β + γ - 1) * (t - τ) ^ (α - 1)) := by ring)
  conv_rhs => rw [rlInt, if_neg hα.ne']
  rw [show (∫ τ in (0 : ℝ)..t, (((t - τ) ^ (α - 1) : ℝ) : ℂ) * (f τ - μ * rlInt β f τ)) =
      (∫ τ in (0 : ℝ)..t, (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ) -
      (∫ τ in (0 : ℝ)..t, (((t - τ) ^ (α - 1) : ℝ) : ℂ) * (μ * rlInt β f τ)) by
    simp_rw [mul_sub]; exact intervalIntegral.integral_sub hf_int hrf_int, mul_sub]
  conv_lhs => rw [rlInt, if_neg hα.ne']
  refine congr_arg ((Complex.Gamma (α : ℂ))⁻¹ * (∫ τ in (0 : ℝ)..t, (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ) - ·) ?_
  rw [rlInt, if_neg hα.ne', ← mul_assoc, mul_comm μ, mul_assoc, ← intervalIntegral.integral_const_mul]
  refine congr_arg ((Complex.Gamma (α : ℂ))⁻¹ * ·) (intervalIntegral.integral_congr fun _ _ => by ring)

private lemma lemma_1_a {β ν t : ℝ} {μ : ℂ} (hβ : 0 < β) (hν : 0 < ν) :
    ∀ k : ℕ, 0 < t → (mlOp β μ)^[k] (mlDerivFun β ν μ k) t = rlInt ((k : ℝ) * β) (mlFun β ν μ) t := by
  intro k
  induction k generalizing t with
  | zero =>
    intro ht
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, rlInt, if_true,
      mlDerivFun, zero_add, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, mlFun]
  | succ k ih =>
    intro ht
    rw [Function.iterate_succ_apply]
    have hstep : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        mlOp β μ (mlDerivFun β ν μ (k + 1)) s = rlInt β (mlDerivFun β ν μ k) s :=
      fun s hs => mlOp_mlDerivFun_succ hβ hν hs.1
    -- Prove inductively that (mlOp β μ)^[k] (rlInt α f) t = rlInt α ((mlOp β μ)^[k] f) t
    have hcomm_iter : ∀ j : ℕ, ∀ α γ : ℝ, 0 < α → 0 < γ → ∀ f : ℝ → ℂ, ∀ M : ℝ, ∀ s : ℝ, 0 < s →
        ContinuousOn f (Set.Ioc 0 s) → (∀ τ ∈ Set.Ioc 0 s, ‖f τ‖ ≤ M * τ ^ (γ - 1)) →
        (mlOp β μ)^[j] (rlInt α f) s = rlInt α ((mlOp β μ)^[j] f) s := by
      intro j
      induction j with
      | zero => intro _ _ _ _ _ _ _ _ _ _; rfl
      | succ j ihj =>
        intro α γ hα hγ f M s hs hf hM
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        have heq : ∀ r ∈ Set.Ioc (0 : ℝ) s, mlOp β μ (rlInt α f) r = rlInt α (mlOp β μ f) r :=
          fun r hr => mlOp_comm_rlInt hα hβ hγ hr.1 (hf.mono (Set.Ioc_subset_Ioc_right hr.2))
            (fun τ hτ => hM τ ⟨hτ.1, hτ.2.trans hr.2⟩)
        have hcongr_iter : ∀ q : ℕ, ∀ g₁ g₂ : ℝ → ℂ, ∀ r : ℝ, 0 < r →
            (∀ τ ∈ Set.Ioc 0 r, g₁ τ = g₂ τ) →
            (mlOp β μ)^[q] g₁ r = (mlOp β μ)^[q] g₂ r := by
          intro q
          induction q with
          | zero => intro g₁ g₂ r hr hg; exact hg r ⟨hr, le_rfl⟩
          | succ q ihq =>
            intro g₁ g₂ r hr hg
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            exact ihq _ _ r hr fun τ hτ => mlOp_congr_Ioc hβ hτ.1 fun u hu => hg u ⟨hu.1, hu.2.trans hτ.2⟩
        rw [hcongr_iter j _ _ s hs heq]
        have ⟨hrc, M', hM'⟩ := rlInt_singular_bound hβ hγ hs hf hM
        have hM_nn : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM s ⟨hs, le_rfl⟩)) (Real.rpow_pos_of_pos hs _)
        refine ihj α γ hα hγ (mlOp β μ f) (M + ‖μ‖ * M' * s ^ β) s hs
          (hf.sub (continuousOn_const.mul hrc)) (fun τ hτ => ?_)
        calc ‖f τ - μ * rlInt β f τ‖
            ≤ ‖f τ‖ + ‖μ‖ * ‖rlInt β f τ‖ := by simpa [norm_mul] using norm_sub_le (f τ) (μ * rlInt β f τ)
          _ ≤ M * τ ^ (γ - 1) + ‖μ‖ * (M' * τ ^ (β + γ - 1)) :=
              add_le_add (hM τ hτ) (mul_le_mul_of_nonneg_left (hM' τ hτ) (norm_nonneg μ))
          _ ≤ M * τ ^ (γ - 1) + ‖μ‖ * (M' * (s ^ β * τ ^ (γ - 1))) := by
              rw [show β + γ - 1 = β + (γ - 1) by ring, Real.rpow_add hτ.1]
              have hM'_nn : 0 ≤ M' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM' τ hτ)) (Real.rpow_pos_of_pos hτ.1 _)
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2 hβ.le) (Real.rpow_nonneg hτ.1.le _)) hM'_nn) (norm_nonneg μ))
          _ = (M + ‖μ‖ * M' * s ^ β) * τ ^ (γ - 1) := by ring
    have hcongr_iter : ∀ q : ℕ, ∀ g₁ g₂ : ℝ → ℂ, ∀ r : ℝ, 0 < r →
        (∀ τ ∈ Set.Ioc 0 r, g₁ τ = g₂ τ) →
        (mlOp β μ)^[q] g₁ r = (mlOp β μ)^[q] g₂ r := by
      intro q; induction q with
      | zero => intro g₁ g₂ r hr hg; exact hg r ⟨hr, le_rfl⟩
      | succ q ihq =>
        intro g₁ g₂ r hr hg
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ihq _ _ r hr fun τ hτ => mlOp_congr_Ioc hβ hτ.1 fun u hu => hg u ⟨hu.1, hu.2.trans hτ.2⟩
    rw [hcongr_iter k _ _ t ht hstep]
    obtain ⟨hc, M, hM⟩ := mlDerivFun_continuousOn_bound (β := β) (ν := ν) (T := t) (μ := μ) (k := k) hβ hν
    rw [hcomm_iter k β ((k : ℝ) * β + ν) hβ (by positivity) _ M t ht hc hM]
    have hih_eq : rlInt β ((mlOp β μ)^[k] (mlDerivFun β ν μ k)) t =
        rlInt β (rlInt ((k : ℝ) * β) (mlFun β ν μ)) t := by
      rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne']; congr 1
      rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [ih hs.1]
    rw [hih_eq]
    by_cases hk : k = 0
    · subst hk; simp [rlInt]
    · have hkβ : 0 < (k : ℝ) * β := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hβ
      rw [rlInt_semigroup_singular hβ hkβ hν ht (mlFun_continuousOn hβ hν)
        (fun τ hτ => mlFun_norm_le hβ hν hτ)]
      congr 1; push_cast; ring

private lemma lemma_1_b {β₁ β₂ ν t : ℝ} {μ : ℂ} (hβ₁ : 0 < β₁) (hβ₂ : β₁ < β₂) (hν : 0 < ν) :
    ∀ k : ℕ, 0 < t →
      (mlOpDiff β₁ β₂ μ)^[k] (mlDerivFun β₁ ν μ k) t = rlInt ((k : ℝ) * β₂) (mlFun β₁ ν μ) t := by
  intro k
  have hd : 0 < β₂ - β₁ := sub_pos.mpr hβ₂
  have hdiff_eq : ∀ f : ℝ → ℂ, ∀ γ M s : ℝ, 0 < γ → 0 < s →
      ContinuousOn f (Set.Ioc 0 s) → (∀ τ ∈ Set.Ioc 0 s, ‖f τ‖ ≤ M * τ ^ (γ - 1)) →
      mlOpDiff β₁ β₂ μ f s = rlInt (β₂ - β₁) (mlOp β₁ μ f) s := fun f γ M s hγ hs hf hM => by
    unfold mlOpDiff mlOp
    have hsg := rlInt_semigroup_singular hd hβ₁ hγ hs hf hM
    rw [show β₂ - β₁ + β₁ = β₂ by ring] at hsg
    rw [← hsg]
    have ⟨hrc, M', hM'⟩ := rlInt_singular_bound hβ₁ hγ hs hf hM
    have hf_int : IntervalIntegrable (fun τ => (((s - τ) ^ (β₂ - β₁ - 1) : ℝ) : ℂ) * f τ) volume 0 s :=
      by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le,
          ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
        refine ((integrable_rpow_prod_Ioo hγ hd hs).const_mul M).mono' ?_ ?_
        · exact ((show ContinuousOn (fun τ : ℝ => (((s - τ) ^ (β₂ - β₁ - 1) : ℝ) : ℂ) * f τ) (Set.Ioo 0 s) from
            fun τ hτ => ((Complex.continuous_ofReal.continuousAt.comp
              ((Real.continuousAt_rpow_const (s - τ) (β₂ - β₁ - 1) (Or.inl (sub_pos.mpr hτ.2).ne')).comp
                (continuousAt_const.sub continuousAt_id))).mul
              (hf.continuousAt (Ioc_mem_nhds hτ.1 hτ.2))).continuousWithinAt).aestronglyMeasurable measurableSet_Ioo)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)]
          calc (s - τ) ^ (β₂ - β₁ - 1) * ‖f τ‖ ≤ (s - τ) ^ (β₂ - β₁ - 1) * (M * τ ^ (γ - 1)) :=
                mul_le_mul_of_nonneg_left (hM τ ⟨hτ.1, hτ.2.le⟩) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
            _ = M * (τ ^ (γ - 1) * (s - τ) ^ (β₂ - β₁ - 1)) := by ring
    have hrf_int : IntervalIntegrable (fun τ => (((s - τ) ^ (β₂ - β₁ - 1) : ℝ) : ℂ) * (μ * rlInt β₁ f τ)) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo (by linarith : 0 < β₁ + γ) hd hs).const_mul (‖μ‖ * M')).mono' ?_ ?_
      · exact ((show ContinuousOn (fun τ : ℝ => (((s - τ) ^ (β₂ - β₁ - 1) : ℝ) : ℂ) * (μ * rlInt β₁ f τ)) (Set.Ioo 0 s) from
          fun τ hτ => ((Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuousAt_rpow_const (s - τ) (β₂ - β₁ - 1) (Or.inl (sub_pos.mpr hτ.2).ne')).comp
              (continuousAt_const.sub continuousAt_id))).mul
            (continuousAt_const.mul (hrc.continuousAt (Ioc_mem_nhds hτ.1 hτ.2)))).continuousWithinAt).aestronglyMeasurable measurableSet_Ioo)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)]
        calc (s - τ) ^ (β₂ - β₁ - 1) * (‖μ‖ * ‖rlInt β₁ f τ‖)
            ≤ (s - τ) ^ (β₂ - β₁ - 1) * (‖μ‖ * (M' * τ ^ (β₁ + γ - 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM' τ ⟨hτ.1, hτ.2.le⟩) (norm_nonneg μ))
                (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
          _ = ‖μ‖ * M' * (τ ^ (β₁ + γ - 1) * (s - τ) ^ (β₂ - β₁ - 1)) := by ring
    conv_rhs => rw [rlInt, if_neg hd.ne']
    rw [show (∫ τ in (0 : ℝ)..s, (((s - τ) ^ (β₂ - β₁ - 1) : ℝ) : ℂ) * (f τ - μ * rlInt β₁ f τ)) =
        (∫ τ in (0 : ℝ)..s, (((s - τ) ^ (β₂ - β₁ - 1) : ℝ) : ℂ) * f τ) -
        (∫ τ in (0 : ℝ)..s, (((s - τ) ^ (β₂ - β₁ - 1) : ℝ) : ℂ) * (μ * rlInt β₁ f τ)) by
      simp_rw [mul_sub]; exact intervalIntegral.integral_sub hf_int hrf_int, mul_sub]
    conv_lhs => rw [rlInt, if_neg hd.ne']
    refine congr_arg ((Complex.Gamma ((β₂ - β₁ : ℝ) : ℂ))⁻¹ * (∫ τ in (0 : ℝ)..s, (((s - τ) ^ (β₂ - β₁ - 1) : ℝ) : ℂ) * f τ) - ·) ?_
    rw [rlInt, if_neg hd.ne', ← mul_assoc, mul_comm μ, mul_assoc, ← intervalIntegral.integral_const_mul]
    refine congr_arg ((Complex.Gamma ((β₂ - β₁ : ℝ) : ℂ))⁻¹ * ·) (intervalIntegral.integral_congr fun _ _ => by ring)
  -- By induction on j: (mlOpDiff β₁ β₂ μ)^[j] f s = rlInt (j*(β₂-β₁)) ((mlOp β₁ μ)^[j] f) s!
  have hiter_eq : ∀ j : ℕ, ∀ γ M s : ℝ, ∀ f : ℝ → ℂ, 0 < γ → 0 < s →
      ContinuousOn f (Set.Ioc 0 s) → (∀ τ ∈ Set.Ioc 0 s, ‖f τ‖ ≤ M * τ ^ (γ - 1)) →
      (mlOpDiff β₁ β₂ μ)^[j] f s = rlInt ((j : ℝ) * (β₂ - β₁)) ((mlOp β₁ μ)^[j] f) s := by
    intro j
    induction j with
    | zero => intro _ _ _ _ _ _ _ _; simp [rlInt]
    | succ j ihj =>
      intro γ M s f hγ hs hf hM
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hcongr : ∀ q : ℕ, ∀ g₁ g₂ : ℝ → ℂ, ∀ r : ℝ, 0 < r →
          (∀ τ ∈ Set.Ioc 0 r, g₁ τ = g₂ τ) →
          (mlOpDiff β₁ β₂ μ)^[q] g₁ r = (mlOpDiff β₁ β₂ μ)^[q] g₂ r := by
        intro q; induction q with
        | zero => intro g₁ g₂ r hr hg; exact hg r ⟨hr, le_rfl⟩
        | succ q ihq =>
          intro g₁ g₂ r hr hg
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          exact ihq _ _ r hr fun τ hτ => mlOpDiff_congr_Ioc hβ₁ hβ₂ hτ.1 fun u hu => hg u ⟨hu.1, hu.2.trans hτ.2⟩
      rw [hcongr j _ _ s hs fun r hr => hdiff_eq f γ M r hγ hr.1
        (hf.mono (Set.Ioc_subset_Ioc_right hr.2)) (fun τ hτ => hM τ ⟨hτ.1, hτ.2.trans hr.2⟩)]
      -- Pull rlInt (β₂-β₁) outside (mlOpDiff)^[j]
      have ⟨hrc, M', hM'⟩ := rlInt_singular_bound hβ₁ hγ hs hf hM
      have hM_nn : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM s ⟨hs, le_rfl⟩)) (Real.rpow_pos_of_pos hs _)
      let g := mlOp β₁ μ f
      have hg_c : ContinuousOn g (Set.Ioc 0 s) := hf.sub (continuousOn_const.mul hrc)
      have hg_b : ∀ τ ∈ Set.Ioc 0 s, ‖g τ‖ ≤ (M + ‖μ‖ * M' * s ^ β₁) * τ ^ (γ - 1) := fun τ hτ => by
        calc ‖f τ - μ * rlInt β₁ f τ‖
            ≤ ‖f τ‖ + ‖μ‖ * ‖rlInt β₁ f τ‖ := by simpa [norm_mul] using norm_sub_le (f τ) (μ * rlInt β₁ f τ)
          _ ≤ M * τ ^ (γ - 1) + ‖μ‖ * (M' * τ ^ (β₁ + γ - 1)) :=
              add_le_add (hM τ hτ) (mul_le_mul_of_nonneg_left (hM' τ hτ) (norm_nonneg μ))
          _ ≤ M * τ ^ (γ - 1) + ‖μ‖ * (M' * (s ^ β₁ * τ ^ (γ - 1))) := by
              rw [show β₁ + γ - 1 = β₁ + (γ - 1) by ring, Real.rpow_add hτ.1]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2 hβ₁.le) (Real.rpow_nonneg hτ.1.le _)) (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM' τ hτ)) (Real.rpow_pos_of_pos hτ.1 _))) (norm_nonneg μ))
          _ = (M + ‖μ‖ * M' * s ^ β₁) * τ ^ (γ - 1) := by ring
      have hcomm_d : ∀ q : ℕ, ∀ α γ' M' r : ℝ, ∀ p : ℝ → ℂ, 0 < α → 0 < γ' → 0 < r →
          ContinuousOn p (Set.Ioc 0 r) → (∀ τ ∈ Set.Ioc 0 r, ‖p τ‖ ≤ M' * τ ^ (γ' - 1)) →
          (mlOpDiff β₁ β₂ μ)^[q] (rlInt α p) r = rlInt α ((mlOpDiff β₁ β₂ μ)^[q] p) r := by
        intro q; induction q with
        | zero => intro _ _ _ _ _ _ _ _ _ _; rfl
        | succ q ihq =>
          intro α γ' M' r p hα hγ' hr hp hMp
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          have hstep_d : ∀ w ∈ Set.Ioc (0 : ℝ) r,
              mlOpDiff β₁ β₂ μ (rlInt α p) w = rlInt α (mlOpDiff β₁ β₂ μ p) w := fun w hw => by
            rw [hdiff_eq _ _ _ w (by linarith) hw.1 (rlInt_singular_bound hα hγ' hw.1 (hp.mono (Set.Ioc_subset_Ioc_right hw.2)) (fun τ hτ => hMp τ ⟨hτ.1, hτ.2.trans hw.2⟩)).1
              (rlInt_singular_bound hα hγ' hw.1 (hp.mono (Set.Ioc_subset_Ioc_right hw.2)) (fun τ hτ => hMp τ ⟨hτ.1, hτ.2.trans hw.2⟩)).2.choose_spec]
            have hcomm_w : rlInt (β₂ - β₁) (mlOp β₁ μ (rlInt α p)) w =
                rlInt (β₂ - β₁) (rlInt α (mlOp β₁ μ p)) w := by
              rw [rlInt, if_neg hd.ne', rlInt, if_neg hd.ne']; congr 1
              rw [intervalIntegral.integral_of_le hw.1.le, intervalIntegral.integral_of_le hw.1.le]
              exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
                rw [mlOp_comm_rlInt hα hβ₁ hγ' hτ.1 (hp.mono (Set.Ioc_subset_Ioc_right (hτ.2.trans hw.2)))
                  (fun u hu => hMp u ⟨hu.1, hu.2.trans (hτ.2.trans hw.2)⟩)]
            rw [hcomm_w]
            have ⟨hp1, M1, hM1⟩ := rlInt_singular_bound hβ₁ hγ' hw.1 (hp.mono (Set.Ioc_subset_Ioc_right hw.2)) (fun τ hτ => hMp τ ⟨hτ.1, hτ.2.trans hw.2⟩)
            have hM'_nn : 0 ≤ M' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hMp w ⟨hw.1, hw.2⟩)) (Real.rpow_pos_of_pos hw.1 _)
            have hp_op_b : ∀ τ ∈ Set.Ioc 0 w, ‖mlOp β₁ μ p τ‖ ≤ (M' + ‖μ‖ * M1 * w ^ β₁) * τ ^ (γ' - 1) := fun τ hτ => by
              calc ‖p τ - μ * rlInt β₁ p τ‖ ≤ ‖p τ‖ + ‖μ‖ * ‖rlInt β₁ p τ‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul])
                _ ≤ M' * τ ^ (γ' - 1) + ‖μ‖ * (M1 * τ ^ (β₁ + γ' - 1)) :=
                    add_le_add (hMp τ ⟨hτ.1, hτ.2.trans hw.2⟩) (mul_le_mul_of_nonneg_left (hM1 τ hτ) (norm_nonneg μ))
                _ ≤ M' * τ ^ (γ' - 1) + ‖μ‖ * (M1 * (w ^ β₁ * τ ^ (γ' - 1))) := by
                    rw [show β₁ + γ' - 1 = β₁ + (γ' - 1) by ring, Real.rpow_add hτ.1]
                    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2 hβ₁.le) (Real.rpow_nonneg hτ.1.le _)) (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM1 τ hτ)) (Real.rpow_pos_of_pos hτ.1 _))) (norm_nonneg μ))
                _ = _ := by ring
            change rlInt (β₂ - β₁) (rlInt α (fun τ => p τ - μ * rlInt β₁ p τ)) w = _
            rw [rlInt_semigroup_singular (f := fun τ => p τ - μ * rlInt β₁ p τ) hd hα hγ' hw.1 ((hp.mono (Set.Ioc_subset_Ioc_right hw.2)).sub (continuousOn_const.mul hp1)) hp_op_b,
              show β₂ - β₁ + α = α + (β₂ - β₁) by ring,
              ← rlInt_semigroup_singular (f := fun τ => p τ - μ * rlInt β₁ p τ) hα hd hγ' hw.1 ((hp.mono (Set.Ioc_subset_Ioc_right hw.2)).sub (continuousOn_const.mul hp1)) hp_op_b]
            rw [rlInt, if_neg hα.ne', rlInt, if_neg hα.ne']; congr 1
            rw [intervalIntegral.integral_of_le hw.1.le, intervalIntegral.integral_of_le hw.1.le]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ =>
              congr_arg ((((w - τ) ^ (α - 1) : ℝ) : ℂ) * ·) (hdiff_eq p γ' M' τ hγ' hτ.1 (hp.mono (Set.Ioc_subset_Ioc_right (hτ.2.trans hw.2)))
                (fun u hu => hMp u ⟨hu.1, hu.2.trans (hτ.2.trans hw.2)⟩)).symm
          rw [hcongr q _ _ r hr hstep_d]
          have ⟨h1, M1, hM1⟩ := rlInt_singular_bound hd hγ' hr hp hMp
          have ⟨h2, M2, hM2⟩ := rlInt_singular_bound (show 0 < β₂ by linarith) hγ' hr hp hMp
          refine ihq α (β₂ - β₁ + γ') (M1 + ‖μ‖ * M2 * r ^ β₁) r _ hα (by linarith) hr
            (h1.sub (continuousOn_const.mul h2)) (fun τ hτ => ?_)
          calc ‖rlInt (β₂ - β₁) p τ - μ * rlInt β₂ p τ‖
              ≤ ‖rlInt (β₂ - β₁) p τ‖ + ‖μ‖ * ‖rlInt β₂ p τ‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul])
            _ ≤ M1 * τ ^ (β₂ - β₁ + γ' - 1) + ‖μ‖ * (M2 * τ ^ (β₂ + γ' - 1)) :=
                add_le_add (hM1 τ hτ) (mul_le_mul_of_nonneg_left (hM2 τ hτ) (norm_nonneg μ))
            _ ≤ M1 * τ ^ (β₂ - β₁ + γ' - 1) + ‖μ‖ * (M2 * (r ^ β₁ * τ ^ (β₂ - β₁ + γ' - 1))) := by
                rw [show β₂ + γ' - 1 = β₁ + (β₂ - β₁ + γ' - 1) by ring, Real.rpow_add hτ.1]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2 hβ₁.le) (Real.rpow_nonneg hτ.1.le _)) (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM2 τ hτ)) (Real.rpow_pos_of_pos hτ.1 _))) (norm_nonneg μ))
            _ = _ := by ring
      rw [hcomm_d j (β₂ - β₁) γ _ s g hd hγ hs hg_c hg_b]
      have heq_ih : rlInt (β₂ - β₁) ((mlOpDiff β₁ β₂ μ)^[j] g) s =
          rlInt (β₂ - β₁) (rlInt ((j : ℝ) * (β₂ - β₁)) ((mlOp β₁ μ)^[j] g)) s := by
        rw [rlInt, if_neg hd.ne', rlInt, if_neg hd.ne']; congr 1
        rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => by
          rw [ihj γ _ r g hγ hr.1 (hg_c.mono (Set.Ioc_subset_Ioc_right hr.2))
            (fun τ hτ => hg_b τ ⟨hτ.1, hτ.2.trans hr.2⟩)]
      rw [heq_ih]
      by_cases hj : j = 0
      · subst hj; dsimp only [Function.iterate_zero_apply, g, mlOp]; simp [rlInt, hd.ne', hβ₁.ne']
      · have hjβ : 0 < (j : ℝ) * (β₂ - β₁) := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) hd
        -- Need continuity & bound for (mlOp β₁ μ)^[j] g
        have hiter_bd : ∀ q : ℕ, ∀ γ' M' : ℝ, ∀ p : ℝ → ℂ, 0 < γ' →
            ContinuousOn p (Set.Ioc 0 s) → (∀ τ ∈ Set.Ioc 0 s, ‖p τ‖ ≤ M' * τ ^ (γ' - 1)) →
            ContinuousOn ((mlOp β₁ μ)^[q] p) (Set.Ioc 0 s) ∧
            ∃ M'' : ℝ, ∀ τ ∈ Set.Ioc 0 s, ‖(mlOp β₁ μ)^[q] p τ‖ ≤ M'' * τ ^ (γ' - 1) := by
          intro q; induction q with
          | zero => intro γ' M' p _ hp hMp; exact ⟨hp, M', hMp⟩
          | succ q ihq =>
            intro γ' M' p hγ' hp hMp
            have ⟨hp1, M1, hM1⟩ := rlInt_singular_bound hβ₁ hγ' hs hp hMp
            refine ihq γ' (M' + ‖μ‖ * M1 * s ^ β₁) (mlOp β₁ μ p) hγ' (hp.sub (continuousOn_const.mul hp1))
              (fun τ hτ => by
                calc ‖p τ - μ * rlInt β₁ p τ‖ ≤ ‖p τ‖ + ‖μ‖ * ‖rlInt β₁ p τ‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul])
                  _ ≤ M' * τ ^ (γ' - 1) + ‖μ‖ * (M1 * τ ^ (β₁ + γ' - 1)) :=
                      add_le_add (hMp τ hτ) (mul_le_mul_of_nonneg_left (hM1 τ hτ) (norm_nonneg μ))
                  _ ≤ M' * τ ^ (γ' - 1) + ‖μ‖ * (M1 * (s ^ β₁ * τ ^ (γ' - 1))) := by
                      rw [show β₁ + γ' - 1 = β₁ + (γ' - 1) by ring, Real.rpow_add hτ.1]
                      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2 hβ₁.le) (Real.rpow_nonneg hτ.1.le _)) (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM1 τ hτ)) (Real.rpow_pos_of_pos hτ.1 _))) (norm_nonneg μ))
                  _ = _ := by ring)
        obtain ⟨hgc, M'', hM''⟩ := hiter_bd j γ _ g hγ hg_c hg_b
        rw [rlInt_semigroup_singular hd hjβ hγ hs hgc hM'']
        congr 1; push_cast; ring
  intro ht
  obtain ⟨hc, M, hM⟩ := mlDerivFun_continuousOn_bound (β := β₁) (ν := ν) (T := t) (μ := μ) (k := k) hβ₁ hν
  rw [hiter_eq k ((k : ℝ) * β₁ + ν) M t _ (by positivity) ht hc hM]
  have hcongr_rl : rlInt ((k : ℝ) * (β₂ - β₁)) ((mlOp β₁ μ)^[k] (mlDerivFun β₁ ν μ k)) t =
      rlInt ((k : ℝ) * (β₂ - β₁)) (rlInt ((k : ℝ) * β₁) (mlFun β₁ ν μ)) t := by
    by_cases hk : k = 0
    · subst hk; simp [rlInt, mlDerivFun, mlFun]
    · have hk_pos : 0 < (k : ℝ) * (β₂ - β₁) := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hd
      rw [rlInt, if_neg hk_pos.ne', rlInt, if_neg hk_pos.ne']; congr 1
      rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [lemma_1_a hβ₁ hν k hs.1]
  rw [hcongr_rl]
  by_cases hk : k = 0
  · subst hk; simp [rlInt]
  · have h1 : 0 < (k : ℝ) * (β₂ - β₁) := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hd
    have h2 : 0 < (k : ℝ) * β₁ := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) hβ₁
    rw [rlInt_semigroup_singular h1 h2 hν ht (mlFun_continuousOn hβ₁ hν) (fun τ hτ => mlFun_norm_le hβ₁ hν hτ)]
    congr 1; ring

private lemma mlFun_volterra {β ν t : ℝ} {μ : ℂ} (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t) :
    mlOp β μ (mlFun β ν μ) t = ((t ^ (ν - 1) / Real.Gamma ν : ℝ) : ℂ) := by
  unfold mlOp
  rw [rlInt_mlFun hβ hβ hν ht]
  have hf_eq : mlFun β ν μ t = ∑' n : ℕ, μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν)) *
      ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
    simp only [mlFun, mlScalar]
    rw [← (summable_mlScalar_term hβ hν _).tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β]
    have hadd : ((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β) : ℝ) : ℂ) =
        ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht]; congr 2; ring
    calc ((t ^ (ν - 1) : ℝ) : ℂ) * (((t ^ ((n : ℝ) * β) : ℝ) : ℂ) * μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν)))
        = μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν)) * (((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hadd]
  have hs1 : Summable (fun n : ℕ => μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν)) *
      ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded
      ((summable_pow_div_Gamma hβ hν (show 0 ≤ ‖μ‖ * t ^ β by positivity)).mul_left (t ^ (ν - 1))) fun n => ?_
    have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, norm_div, norm_pow, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg hG.le, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      show (n : ℝ) * β + ν - 1 = (ν - 1) + (n : ℝ) * β by ring, Real.rpow_add ht,
      mul_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β]
    ring_nf; rfl
  rw [hf_eq, hs1.tsum_eq_zero_add]

  have htail_eq : (∑' n : ℕ, μ ^ (n + 1) / Complex.Gamma (↑(((n + 1 : ℕ) : ℝ) * β + ν)) *
      ((t ^ (((n + 1 : ℕ) : ℝ) * β + ν - 1) : ℝ) : ℂ)) =
      μ * ∑' n : ℕ, μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν + β)) *
        ((t ^ ((n : ℝ) * β + ν + β - 1) : ℝ) : ℂ) := by
    have hs2 : Summable (fun n : ℕ => μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν + β)) *
        ((t ^ ((n : ℝ) * β + ν + β - 1) : ℝ) : ℂ)) := by
      refine Summable.of_norm_bounded
        ((summable_pow_div_Gamma (ν := ν + β) hβ (by linarith) (show 0 ≤ ‖μ‖ * t ^ β by positivity)).mul_left (t ^ (ν + β - 1))) fun n => ?_
      have hG : 0 < Real.Gamma ((n : ℝ) * β + ν + β) := Real.Gamma_pos_of_pos (by positivity)
      rw [norm_mul, norm_div, norm_pow, Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hG.le, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
        show (n : ℝ) * β + ν + β - 1 = (ν + β - 1) + (n : ℝ) * β by ring, Real.rpow_add ht,
        mul_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β,
        show (n : ℝ) * β + ν + β = (n : ℝ) * β + (ν + β) by ring]
      ring_nf; rfl
    rw [← hs2.tsum_mul_left]
    exact tsum_congr fun n => by
      rw [pow_succ', show ((n + 1 : ℕ) : ℝ) * β + ν = (n : ℝ) * β + ν + β by push_cast; ring]; ring
  rw [htail_eq, add_sub_cancel_right]
  simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, Complex.Gamma_ofReal, Complex.ofReal_div]
  ring

private lemma lemma_2_i {β₁ β₂ ν t : ℝ} {μ₁ μ₂ : ℂ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hν : 0 < ν) (ht : 0 < t) :
    mlOp β₂ μ₂ (mlFun β₂ ν μ₂) t = mlFun β₁ ν μ₁ t - μ₁ * rlInt ν (mlFun β₁ β₁ μ₁) t := by
  rw [mlFun_volterra hβ₂ hν ht]
  rw [rlInt_mlFun hν hβ₁ hβ₁ ht]
  have hf_eq : mlFun β₁ ν μ₁ t = ∑' n : ℕ, μ₁ ^ n / Complex.Gamma (↑((n : ℝ) * β₁ + ν)) *
      ((t ^ ((n : ℝ) * β₁ + ν - 1) : ℝ) : ℂ) := by
    simp only [mlFun, mlScalar]
    rw [← (summable_mlScalar_term hβ₁ hν _).tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (t ^ β₁) n, ← Real.rpow_mul ht.le, mul_comm β₁]
    have hadd : ((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β₁) : ℝ) : ℂ) =
        ((t ^ ((n : ℝ) * β₁ + ν - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht]; congr 2; ring
    calc ((t ^ (ν - 1) : ℝ) : ℂ) * (((t ^ ((n : ℝ) * β₁) : ℝ) : ℂ) * μ₁ ^ n / Complex.Gamma (↑((n : ℝ) * β₁ + ν)))
        = μ₁ ^ n / Complex.Gamma (↑((n : ℝ) * β₁ + ν)) * (((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β₁) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hadd]
  have hs1 : Summable (fun n : ℕ => μ₁ ^ n / Complex.Gamma (↑((n : ℝ) * β₁ + ν)) *
      ((t ^ ((n : ℝ) * β₁ + ν - 1) : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded
      ((summable_pow_div_Gamma hβ₁ hν (show 0 ≤ ‖μ₁‖ * t ^ β₁ by positivity)).mul_left (t ^ (ν - 1))) fun n => ?_
    have hG : 0 < Real.Gamma ((n : ℝ) * β₁ + ν) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, norm_div, norm_pow, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg hG.le, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      show (n : ℝ) * β₁ + ν - 1 = (ν - 1) + (n : ℝ) * β₁ by ring, Real.rpow_add ht,
      mul_pow, ← Real.rpow_natCast (t ^ β₁) n, ← Real.rpow_mul ht.le, mul_comm β₁]
    ring_nf; rfl
  have hs2 : Summable (fun n : ℕ => μ₁ ^ n / Complex.Gamma (↑((n : ℝ) * β₁ + β₁ + ν)) *
      ((t ^ ((n : ℝ) * β₁ + β₁ + ν - 1) : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded
      ((summable_pow_div_Gamma (ν := β₁ + ν) hβ₁ (by linarith) (show 0 ≤ ‖μ₁‖ * t ^ β₁ by positivity)).mul_left (t ^ (β₁ + ν - 1))) fun n => ?_
    have hG : 0 < Real.Gamma ((n : ℝ) * β₁ + β₁ + ν) := Real.Gamma_pos_of_pos (by positivity)
    rw [norm_mul, norm_div, norm_pow, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg hG.le, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      show (n : ℝ) * β₁ + β₁ + ν - 1 = (β₁ + ν - 1) + (n : ℝ) * β₁ by ring, Real.rpow_add ht,
      mul_pow, ← Real.rpow_natCast (t ^ β₁) n, ← Real.rpow_mul ht.le, mul_comm β₁,
      show (n : ℝ) * β₁ + β₁ + ν = (n : ℝ) * β₁ + (β₁ + ν) by ring]
    ring_nf; rfl
  rw [hf_eq, hs1.tsum_eq_zero_add, ← hs2.tsum_mul_left]
  have htail : (∑' n : ℕ, μ₁ ^ (n + 1) / Complex.Gamma (↑(((n + 1 : ℕ) : ℝ) * β₁ + ν)) *
      ((t ^ (((n + 1 : ℕ) : ℝ) * β₁ + ν - 1) : ℝ) : ℂ)) =
      ∑' n : ℕ, μ₁ * (μ₁ ^ n / Complex.Gamma (↑((n : ℝ) * β₁ + β₁ + ν)) *
        ((t ^ ((n : ℝ) * β₁ + β₁ + ν - 1) : ℝ) : ℂ)) :=
    tsum_congr fun n => by
      rw [pow_succ', show ((n + 1 : ℕ) : ℝ) * β₁ + ν = (n : ℝ) * β₁ + β₁ + ν by push_cast; ring]; ring
  rw [htail, add_sub_cancel_right]
  simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, Complex.Gamma_ofReal, Complex.ofReal_div]
  ring

private lemma lemma_2_ii {β₁ β₂ ν t : ℝ} {μ₁ μ₂ : ℂ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hν : 0 < ν) (ht : 0 < t) :
    mlOp β₂ μ₂ (volConv (mlFun β₁ ν μ₁) (mlFun β₂ β₂ μ₂)) t = rlInt β₂ (mlFun β₁ ν μ₁) t := by
  unfold mlOp
  rw [rlInt_eq_volConv hβ₂]
  set M1 := ∑' n : ℕ, (t ^ β₁ * ‖μ₁‖) ^ n / Real.Gamma ((n : ℝ) * β₁ + ν)
  set M2 := ∑' n : ℕ, (t ^ β₂ * ‖μ₂‖) ^ n / Real.Gamma ((n : ℝ) * β₂ + β₂)
  rw [volConv_assoc (g := mlFun β₂ β₂ μ₂) (h := fun r => (Complex.Gamma (β₂ : ℂ))⁻¹ * ((r ^ (β₂ - 1) : ℝ) : ℂ)) hν hβ₂ hβ₂ ht
    (mlFun_continuousOn hβ₁ hν) (mlFun_continuousOn hβ₂ hβ₂)
    (fun r hr => (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const r (β₂ - 1) (Or.inl hr.1.ne')))).continuousWithinAt)
    (fun τ hτ => mlFun_norm_le hβ₁ hν hτ)
    (fun τ hτ => mlFun_norm_le hβ₂ hβ₂ hτ)
    (Mh := (Real.Gamma β₂)⁻¹) (fun τ hτ => by
      rw [norm_mul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos hβ₂).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _)])]
  rw [rlInt_eq_volConv hβ₂]
  have h1 : IntervalIntegrable (fun τ : ℝ => mlFun β₁ ν μ₁ τ * mlFun β₂ β₂ μ₂ (t - τ)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le, ← (MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc)]
    refine ((integrable_rpow_prod_Ioo hν hβ₂ ht).const_mul (M1 * M2)).mono' ?_ ?_
    · exact (((mlFun_continuousOn hβ₁ hν).mono Set.Ioo_subset_Ioc_self).mul
        ((mlFun_continuousOn hβ₂ hβ₂).comp (continuous_const.sub continuous_id).continuousOn
          fun τ hτ => ⟨sub_pos.mpr hτ.2, sub_le_self t hτ.1.le⟩)).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hd : 0 < t - τ := sub_pos.mpr hτ.2
      rw [norm_mul]
      calc ‖mlFun β₁ ν μ₁ τ‖ * ‖mlFun β₂ β₂ μ₂ (t - τ)‖
          ≤ (M1 * τ ^ (ν - 1)) * (M2 * (t - τ) ^ (β₂ - 1)) :=
            mul_le_mul (mlFun_norm_le hβ₁ hν ⟨hτ.1, hτ.2.le⟩)
              (mlFun_norm_le hβ₂ hβ₂ ⟨hd, sub_le_self t hτ.1.le⟩)
              (norm_nonneg _) (mul_nonneg (tsum_nonneg fun _ => by
                have := Real.Gamma_pos_of_pos (by positivity : 0 < _ * β₁ + ν); positivity)
                (Real.rpow_nonneg hτ.1.le _))
        _ = M1 * M2 * (τ ^ (ν - 1) * (t - τ) ^ (β₂ - 1)) := by ring
  obtain ⟨hrl_c, M2', hM2'⟩ := rlInt_singular_bound hβ₂ hβ₂ ht
    (mlFun_continuousOn hβ₂ hβ₂) (fun τ hτ => mlFun_norm_le hβ₂ hβ₂ hτ)
  have h2 : IntervalIntegrable (fun τ : ℝ => mlFun β₁ ν μ₁ τ *
      (μ₂ * rlInt β₂ (mlFun β₂ β₂ μ₂) (t - τ))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le, ← (MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc)]
    refine ((integrable_rpow_prod_Ioo hν (by linarith : 0 < β₂ + β₂) ht).const_mul (M1 * ‖μ₂‖ * M2')).mono' ?_ ?_
    · exact (((mlFun_continuousOn hβ₁ hν).mono Set.Ioo_subset_Ioc_self).mul
        (continuousOn_const.mul (hrl_c.comp (continuous_const.sub continuous_id).continuousOn
          fun τ hτ => ⟨sub_pos.mpr hτ.2, sub_le_self t hτ.1.le⟩))).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hd : 0 < t - τ := sub_pos.mpr hτ.2
      rw [norm_mul, norm_mul]
      calc ‖mlFun β₁ ν μ₁ τ‖ * (‖μ₂‖ * ‖rlInt β₂ (mlFun β₂ β₂ μ₂) (t - τ)‖)
          ≤ (M1 * τ ^ (ν - 1)) * (‖μ₂‖ * (M2' * (t - τ) ^ (β₂ + β₂ - 1))) :=
            mul_le_mul (mlFun_norm_le hβ₁ hν ⟨hτ.1, hτ.2.le⟩)
              (mul_le_mul_of_nonneg_left (hM2' (t - τ) ⟨hd, sub_le_self t hτ.1.le⟩) (norm_nonneg μ₂))
              (by positivity) (mul_nonneg (tsum_nonneg fun _ => by
                have := Real.Gamma_pos_of_pos (by positivity : 0 < _ * β₁ + ν); positivity)
                (Real.rpow_nonneg hτ.1.le _))
        _ = M1 * ‖μ₂‖ * M2' * (τ ^ (ν - 1) * (t - τ) ^ (β₂ + β₂ - 1)) := by ring
  rw [show μ₂ * volConv (mlFun β₁ ν μ₁)
        (volConv (mlFun β₂ β₂ μ₂) (fun r => (Complex.Gamma (β₂ : ℂ))⁻¹ * ((r ^ (β₂ - 1) : ℝ) : ℂ))) t =
      ∫ τ in (0 : ℝ)..t, mlFun β₁ ν μ₁ τ *
        (μ₂ * rlInt β₂ (mlFun β₂ β₂ μ₂) (t - τ)) by
    unfold volConv; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [rlInt_eq_volConv hβ₂]; unfold volConv
    rw [mul_left_comm μ₂]]
  rw [show volConv (mlFun β₁ ν μ₁) (mlFun β₂ β₂ μ₂) t -
        ∫ τ in (0 : ℝ)..t, mlFun β₁ ν μ₁ τ * (μ₂ * rlInt β₂ (mlFun β₂ β₂ μ₂) (t - τ)) =
      ∫ τ in (0 : ℝ)..t, mlFun β₁ ν μ₁ τ * mlOp β₂ μ₂ (mlFun β₂ β₂ μ₂) (t - τ) by
    unfold volConv
    rw [← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun τ _ => by unfold mlOp; ring]
  unfold volConv
  rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
  rw [mlFun_volterra hβ₂ hβ₂ (sub_pos.mpr hτ.2), Complex.Gamma_ofReal, Complex.ofReal_div]
  ring


-- =====================================================================
-- Section 5: Commensurate m × m fractional linear systems
-- =====================================================================

private lemma mlScalar_zero {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) :
    mlScalar β ν 0 = (Complex.Gamma (ν : ℂ))⁻¹ := by
  unfold mlScalar
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

private lemma mittagLeffler_zero {m : ℕ} {β : ℝ} (hβ : 0 < β) :
    mittagLeffler β 1 (0 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j
  rw [mittagLeffler_entry_eq_tsum hβ one_pos, tsum_eq_single 0]
  · simp [Complex.Gamma_one]
  · intro n hn; simp [zero_pow hn]

private lemma mlFun_zero_one {β : ℝ} {μ : ℂ} (hβ : 0 < β) :
    mlFun β 1 μ 0 = 1 := by
  unfold mlFun
  rw [sub_self, Real.rpow_zero, Real.zero_rpow hβ.ne', Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, one_mul, mlScalar_zero hβ one_pos]
  simp [Complex.Gamma_one]

private lemma mlFun_eq_tsum {β ν t : ℝ} {μ : ℂ} (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t) :
    mlFun β ν μ t =
      ∑' n : ℕ, μ ^ n / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
  unfold mlFun mlScalar
  rw [← (summable_mlScalar_term hβ hν (((t ^ β : ℝ) : ℂ) * μ)).tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (t ^ β) n,
    ← Real.rpow_mul ht.le, mul_comm β]
  have hr : ((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β) : ℝ) : ℂ) =
      ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add ht]; congr 2; ring
  rw [show ((t ^ (ν - 1) : ℝ) : ℂ) *
      (((t ^ ((n : ℝ) * β) : ℝ) : ℂ) * μ ^ n / Complex.Gamma ↑((n : ℝ) * β + ν)) =
      μ ^ n / Complex.Gamma ↑((n : ℝ) * β + ν) *
        (((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β) : ℝ) : ℂ)) by ring, hr]

private lemma matKernel_entry_eq_tsum {m : ℕ} {β ν t : ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t)
    (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    matKernel β ν Z t i j =
      ∑' n : ℕ, (Z ^ n) i j / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
  unfold matKernel
  rw [Matrix.smul_apply, smul_eq_mul, mittagLeffler_entry_eq_tsum hβ hν]
  have hs : Summable (fun n : ℕ => (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((t ^ β : ℝ) : ℂ) • Z) ^ n) i j) :=
    by simpa only [Matrix.smul_apply, smul_eq_mul] using summable_mittagLeffler_entry hβ hν (((t ^ β : ℝ) : ℂ) • Z) i j
  rw [← hs.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul,
    ← Complex.ofReal_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β]
  have hr : ((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β) : ℝ) : ℂ) =
      ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add ht]; congr 2; ring
  rw [show ((t ^ (ν - 1) : ℝ) : ℂ) *
      ((Complex.Gamma ↑((n : ℝ) * β + ν))⁻¹ * (((t ^ ((n : ℝ) * β) : ℝ) : ℂ) * (Z ^ n) i j)) =
      (Z ^ n) i j / Complex.Gamma ↑((n : ℝ) * β + ν) *
        (((t ^ (ν - 1) : ℝ) : ℂ) * ((t ^ ((n : ℝ) * β) : ℝ) : ℂ)) by ring, hr]

private lemma matKernel_norm_le {m : ℕ} {β ν T M : ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (hM_nn : 0 ≤ M)
    (Z : Matrix (Fin m) (Fin m) ℂ) (hM : ∀ i : Fin m, ∑ j : Fin m, ‖Z i j‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ i j : Fin m,
      ‖matKernel β ν Z t i j‖ ≤ C * t ^ (ν - 1) := by
  by_cases hT : T ≤ 0
  · exact ⟨0, le_rfl, fun t ht => (not_lt_of_ge (ht.2.trans hT) ht.1).elim⟩
  push Not at hT
  let C : ℝ := ∑' n : ℕ, (M * T ^ β) ^ n / Real.Gamma ((n : ℝ) * β + ν)
  have hsC : Summable (fun n : ℕ => (M * T ^ β) ^ n / Real.Gamma ((n : ℝ) * β + ν)) :=
    summable_pow_div_Gamma hβ hν (mul_nonneg hM_nn (Real.rpow_nonneg hT.le β))
  have hC_nn : 0 ≤ C := tsum_nonneg fun n => by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) * β + ν); positivity
  refine ⟨C, hC_nn, fun t ht i j => ?_⟩
  rw [matKernel_entry_eq_tsum hβ hν ht.1]
  have hs_n : Summable (fun n : ℕ =>
      ‖(Z ^ n) i j / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsC.mul_right (t ^ (ν - 1)))
    have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
    have hent : ‖(Z ^ n) i j‖ ≤ M ^ n :=
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (matrix_pow_row_sum_le Z hM_nn hM n i)
    rw [norm_mul, norm_div, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
      show (n : ℝ) * β + ν - 1 = (n : ℝ) * β + (ν - 1) by ring, Real.rpow_add ht.1]
    have htβ : t ^ ((n : ℝ) * β) ≤ (T ^ β) ^ n := by
      rw [← Real.rpow_natCast (T ^ β) n, ← Real.rpow_mul hT.le, mul_comm β]
      exact Real.rpow_le_rpow ht.1.le ht.2 (by positivity)
    rw [mul_pow]
    calc ‖(Z ^ n) i j‖ / Real.Gamma ((n : ℝ) * β + ν) * (t ^ ((n : ℝ) * β) * t ^ (ν - 1))
        = ‖(Z ^ n) i j‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν) * t ^ (ν - 1) := by ring
      _ ≤ M ^ n * (T ^ β) ^ n / Real.Gamma ((n : ℝ) * β + ν) * t ^ (ν - 1) := by refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul hent htβ (Real.rpow_nonneg ht.1.le _) (pow_nonneg hM_nn n)) hG.le) (Real.rpow_nonneg ht.1.le _)
  calc ‖∑' n : ℕ, (Z ^ n) i j / Complex.Gamma (↑((n : ℝ) * β + ν)) *
          ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)‖
      ≤ ∑' n : ℕ, ‖(Z ^ n) i j / Complex.Gamma (↑((n : ℝ) * β + ν)) *
          ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hs_n
    _ ≤ ∑' n : ℕ, ((M * T ^ β) ^ n / Real.Gamma ((n : ℝ) * β + ν)) * t ^ (ν - 1) := by
        refine hs_n.tsum_le_tsum (fun n => ?_) (hsC.mul_right (t ^ (ν - 1)))
        have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
        have hent : ‖(Z ^ n) i j‖ ≤ M ^ n :=
          (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
            (matrix_pow_row_sum_le Z hM_nn hM n i)
        rw [norm_mul, norm_div, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG.le,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _),
          show (n : ℝ) * β + ν - 1 = (n : ℝ) * β + (ν - 1) by ring, Real.rpow_add ht.1]
        have htβ : t ^ ((n : ℝ) * β) ≤ (T ^ β) ^ n := by
          rw [← Real.rpow_natCast (T ^ β) n, ← Real.rpow_mul hT.le, mul_comm β]
          exact Real.rpow_le_rpow ht.1.le ht.2 (by positivity)
        rw [mul_pow]
        calc ‖(Z ^ n) i j‖ / Real.Gamma ((n : ℝ) * β + ν) * (t ^ ((n : ℝ) * β) * t ^ (ν - 1))
            = ‖(Z ^ n) i j‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν) * t ^ (ν - 1) := by ring
          _ ≤ M ^ n * (T ^ β) ^ n / Real.Gamma ((n : ℝ) * β + ν) * t ^ (ν - 1) := by refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul hent htβ (Real.rpow_nonneg ht.1.le _) (pow_nonneg hM_nn n)) hG.le) (Real.rpow_nonneg ht.1.le _)
    _ = C * t ^ (ν - 1) := by rw [tsum_mul_right]

private lemma mittagLeffler_entry_continuous {m : ℕ} {β ν : ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    Continuous (fun z : ℂ => mittagLeffler β ν (z • Z) i j) := by
  obtain ⟨M, hM_nn, hM, _⟩ := matrix_max_row_sum Z
  have heq : (fun z : ℂ => mittagLeffler β ν (z • Z) i j) =
      fun z : ℂ => ∑' n : ℕ, z ^ n * ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * (Z ^ n) i j) := by
    funext z
    rw [mittagLeffler_entry_eq_tsum hβ hν]
    refine tsum_congr fun n => ?_
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]; ring
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun z0 => ?_
  let R : ℝ := ‖z0‖ + 1
  have hR_pos : 0 < R := by positivity
  refine (continuousOn_tsum (u := fun n : ℕ => (R * M) ^ n / Real.Gamma ((n : ℝ) * β + ν))
    (s := Metric.ball z0 1)
    (fun n => (continuous_pow n).mul continuous_const |>.continuousOn)
    (summable_pow_div_Gamma hβ hν (mul_nonneg hR_pos.le hM_nn))
    (fun n z hz => ?_)).continuousAt (Metric.ball_mem_nhds z0 one_pos)
  have hzR : ‖z‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' z z0
    have hlt : ‖z - z0‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    linarith
  have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
  have hent : ‖(Z ^ n) i j‖ ≤ M ^ n :=
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (matrix_pow_row_sum_le Z hM_nn hM n i)
  dsimp only [Pi.mul_apply]
  rw [norm_mul, norm_pow, norm_mul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real,
    Real.norm_of_nonneg hG.le, mul_pow]
  calc ‖z‖ ^ n * ((Real.Gamma ((n : ℝ) * β + ν))⁻¹ * ‖(Z ^ n) i j‖)
      = ‖z‖ ^ n * ‖(Z ^ n) i j‖ / Real.Gamma ((n : ℝ) * β + ν) := by ring
    _ ≤ R ^ n * M ^ n / Real.Gamma ((n : ℝ) * β + ν) := by gcongr

private lemma mittagLeffler_pow_continuousOn {m : ℕ} {β ν : ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    ContinuousOn (fun t : ℝ => mittagLeffler β ν (((t ^ β : ℝ) : ℂ) • Z) i j) (Set.Ici 0) :=
  (mittagLeffler_entry_continuous hβ hν Z i j).comp_continuousOn
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_rpow_const hβ.le).continuousOn)

private lemma matKernel_continuousOn {m : ℕ} {β ν : ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (Z : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    ContinuousOn (fun t : ℝ => matKernel β ν Z t i j) (Set.Ioi 0) := by
  have heq : (fun t : ℝ => matKernel β ν Z t i j) =
      fun t : ℝ => ((t ^ (ν - 1) : ℝ) : ℂ) * mittagLeffler β ν (((t ^ β : ℝ) : ℂ) • Z) i j := by
    funext t; simp [matKernel]
  rw [heq]
  exact (show ContinuousOn (fun t : ℝ => ((t ^ (ν - 1) : ℝ) : ℂ)) (Set.Ioi 0) from fun t ht => (Complex.continuous_ofReal.continuousAt.comp
    (Real.continuousAt_rpow_const t (ν - 1) (Or.inl ht.ne'))).continuousWithinAt).mul
    ((mittagLeffler_pow_continuousOn hβ hν Z i j).mono Set.Ioi_subset_Ici_self)

private lemma matKernel_mulVec_eq_tsum {m : ℕ} {β ν t : ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t)
    (Z : Matrix (Fin m) (Fin m) ℂ) (Φ : Fin m → ℂ) (i : Fin m) :
    (matKernel β ν Z t).mulVec Φ i =
      ∑' n : ℕ, ((Z ^ n).mulVec Φ i) / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
  unfold Matrix.mulVec dotProduct
  have hsum : ∀ j : Fin m, Summable (fun n : ℕ =>
      (Z ^ n) i j * Φ j / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) := fun j => by
    obtain ⟨M, hM_nn, hM, _⟩ := matrix_max_row_sum Z
    refine Summable.of_norm_bounded
      ((summable_pow_div_Gamma hβ hν (mul_nonneg hM_nn (Real.rpow_nonneg ht.le β))).mul_right
        (‖Φ j‖ * t ^ (ν - 1))) fun n => ?_
    have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
    have hent : ‖(Z ^ n) i j‖ ≤ M ^ n :=
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (matrix_pow_row_sum_le Z hM_nn hM n i)
    rw [norm_mul, norm_div, norm_mul, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg hG.le, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      show (n : ℝ) * β + ν - 1 = (n : ℝ) * β + (ν - 1) by ring, Real.rpow_add ht]
    rw [show (M * t ^ β) ^ n / Real.Gamma ((n : ℝ) * β + ν) * (‖Φ j‖ * t ^ (ν - 1)) =
      M ^ n * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν) * (‖Φ j‖ * t ^ (ν - 1)) by
      rw [mul_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β]]
    rw [show ‖(Z ^ n) i j‖ * ‖Φ j‖ / Real.Gamma ((n : ℝ) * β + ν) * (t ^ ((n : ℝ) * β) * t ^ (ν - 1)) =
      ‖(Z ^ n) i j‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν) * (‖Φ j‖ * t ^ (ν - 1)) by ring]
    gcongr
  calc ∑ j : Fin m, matKernel β ν Z t i j * Φ j
      = ∑ j : Fin m, ∑' n : ℕ, (Z ^ n) i j * Φ j / Complex.Gamma (↑((n : ℝ) * β + ν)) *
          ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [matKernel_entry_eq_tsum hβ hν ht]
        obtain ⟨M, hM_nn, hM, _⟩ := matrix_max_row_sum Z
        have hsj : Summable (fun n : ℕ =>
            (Z ^ n) i j / Complex.Gamma (↑((n : ℝ) * β + ν)) *
              ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) := by
          refine Summable.of_norm_bounded
            ((summable_pow_div_Gamma hβ hν (mul_nonneg hM_nn (Real.rpow_nonneg ht.le β))).mul_right (t ^ (ν - 1))) fun n => ?_
          have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
          have hent : ‖(Z ^ n) i j‖ ≤ M ^ n :=
            (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
              (matrix_pow_row_sum_le Z hM_nn hM n i)
          rw [norm_mul, norm_div, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG.le,
            Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
            show (n : ℝ) * β + ν - 1 = (n : ℝ) * β + (ν - 1) by ring, Real.rpow_add ht, mul_pow,
            ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β]
          calc ‖(Z ^ n) i j‖ / Real.Gamma ((n : ℝ) * β + ν) * (t ^ ((n : ℝ) * β) * t ^ (ν - 1))
              = ‖(Z ^ n) i j‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν) * t ^ (ν - 1) := by ring
            _ ≤ M ^ n * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν) * t ^ (ν - 1) := by gcongr
        rw [← hsj.tsum_mul_right]
        exact tsum_congr fun n => by ring
    _ = ∑' n : ℕ, ∑ j : Fin m, (Z ^ n) i j * Φ j / Complex.Gamma (↑((n : ℝ) * β + ν)) *
          ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := (Summable.tsum_finsetSum fun j _ => hsum j).symm
    _ = ∑' n : ℕ, ((Z ^ n).mulVec Φ i) / Complex.Gamma (↑((n : ℝ) * β + ν)) *
          ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ) := by
        refine tsum_congr fun n => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]; rfl

private lemma rlInt_matKernel_mulVec {m : ℕ} {α β ν t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t)
    (Z : Matrix (Fin m) (Fin m) ℂ) (Φ : Fin m → ℂ) (i : Fin m) :
    rlInt α (fun τ => (matKernel β ν Z τ).mulVec Φ i) t =
      (matKernel β (ν + α) Z t).mulVec Φ i := by
  obtain ⟨M, hM_nn, hM, _⟩ := matrix_max_row_sum Z
  let W : ℝ := ∑ j : Fin m, ‖Φ j‖
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZΦ : ∀ n : ℕ, ∀ r : Fin m, ‖(Z ^ n).mulVec Φ r‖ ≤ W * M ^ n := fun n r => by
    calc ‖∑ j : Fin m, (Z ^ n) r j * Φ j‖
        ≤ ∑ j : Fin m, ‖(Z ^ n) r j‖ * ‖Φ j‖ := by
          simpa [norm_mul] using norm_sum_le Finset.univ (fun j => (Z ^ n) r j * Φ j)
      _ ≤ ∑ j : Fin m, M ^ n * ‖Φ j‖ := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
            (matrix_pow_row_sum_le Z hM_nn hM n r)
      _ = W * M ^ n := by rw [← Finset.mul_sum, mul_comm]
  have ha : Summable (fun n : ℕ =>
      ‖(Z ^ n).mulVec Φ i‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν)) := by
    refine Summable.of_nonneg_of_le (fun n => by
      have := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) * β + ν); positivity)
      (fun n => ?_) ((summable_pow_div_Gamma hβ hν (mul_nonneg hM_nn (Real.rpow_nonneg ht.le β))).mul_left W)
    have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
    rw [mul_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β]
    calc ‖(Z ^ n).mulVec Φ i‖ * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν)
        ≤ (W * M ^ n) * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν) := by gcongr; exact hZΦ n i
      _ = W * (M ^ n * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν)) := by ring
  have hcongr : rlInt α (fun τ => (matKernel β ν Z τ).mulVec Φ i) t =
      rlInt α (fun τ => ∑' n : ℕ, ((Z ^ n).mulVec Φ i) / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((τ ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) t := by
    rw [rlInt, if_neg hα.ne', rlInt, if_neg hα.ne']; congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
      rw [matKernel_mulVec_eq_tsum hβ hν hτ.1]
  rw [hcongr, rlInt_series_pow hα hβ hν ht ha, matKernel_mulVec_eq_tsum hβ (by linarith) ht]
  exact tsum_congr fun n => by
    have : (n : ℝ) * β + ν + α = (n : ℝ) * β + (ν + α) := by ring
    rw [this]

private lemma rlInt_Z_matKernel_mulVec {m : ℕ} {β ν t : ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t)
    (Z : Matrix (Fin m) (Fin m) ℂ) (Φ : Fin m → ℂ) (i : Fin m) :
    (matKernel β ν Z t).mulVec Φ i =
      ((t ^ (ν - 1) / Real.Gamma ν : ℝ) : ℂ) * Φ i +
        rlInt β (fun τ => Z.mulVec ((matKernel β ν Z τ).mulVec Φ) i) t := by
  have hZmul : ∀ τ : ℝ, 0 < τ →
      Z.mulVec ((matKernel β ν Z τ).mulVec Φ) i =
        (matKernel β ν Z τ).mulVec (Z.mulVec Φ) i := fun τ hτ => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hcomm : Z * matKernel β ν Z τ = matKernel β ν Z τ * Z := by
      ext r c
      simp only [Matrix.mul_apply, matKernel, Matrix.smul_apply, smul_eq_mul]
      rw [show (∑ j : Fin m, Z r j * (((τ ^ (ν - 1) : ℝ) : ℂ) * mittagLeffler β ν (((τ ^ β : ℝ) : ℂ) • Z) j c)) =
          ((τ ^ (ν - 1) : ℝ) : ℂ) * ∑ j : Fin m, Z r j * mittagLeffler β ν (((τ ^ β : ℝ) : ℂ) • Z) j c by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      rw [show (∑ j : Fin m, (((τ ^ (ν - 1) : ℝ) : ℂ) * mittagLeffler β ν (((τ ^ β : ℝ) : ℂ) • Z) r j) * Z j c) =
          ((τ ^ (ν - 1) : ℝ) : ℂ) * ∑ j : Fin m, mittagLeffler β ν (((τ ^ β : ℝ) : ℂ) • Z) r j * Z j c by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      congr 1
      have hsr : ∀ j : Fin m, Summable (fun n : ℕ =>
          Z r j * ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) j c)) := fun j => by
        simpa [smul_eq_mul] using (summable_mittagLeffler_entry hβ hν (((τ ^ β : ℝ) : ℂ) • Z) j c).mul_left (Z r j)
      have hsc : ∀ j : Fin m, Summable (fun n : ℕ =>
          (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) r j * Z j c) := fun j => by
        simpa [smul_eq_mul] using (summable_mittagLeffler_entry hβ hν (((τ ^ β : ℝ) : ℂ) • Z) r j).mul_right (Z j c)
      calc ∑ j : Fin m, Z r j * mittagLeffler β ν (((τ ^ β : ℝ) : ℂ) • Z) j c
          = ∑ j : Fin m, ∑' n : ℕ, Z r j * ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) j c) :=
            Finset.sum_congr rfl fun j _ => by
              rw [mittagLeffler_entry_eq_tsum hβ hν,
                ← (show Summable (fun n : ℕ => (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) j c) by
                  simpa only [Matrix.smul_apply, smul_eq_mul] using summable_mittagLeffler_entry hβ hν (((τ ^ β : ℝ) : ℂ) • Z) j c).tsum_mul_left]
        _ = ∑' n : ℕ, ∑ j : Fin m, Z r j * ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) j c) :=
            (Summable.tsum_finsetSum fun j _ => hsr j).symm
        _ = ∑' n : ℕ, ∑ j : Fin m, (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) r j * Z j c := by
            refine tsum_congr fun n => ?_
            have hpow_c : Z * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) = ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) * Z := by
              rw [smul_pow, Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
            have hent := congr_fun (congr_fun hpow_c r) c
            simp only [Matrix.mul_apply] at hent
            rw [show (∑ j : Fin m, Z r j * ((Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) j c)) =
                (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ∑ j : Fin m, Z r j * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) j c by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hent, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin m, ∑' n : ℕ, (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) r j * Z j c :=
            Summable.tsum_finsetSum fun j _ => hsc j
        _ = ∑ j : Fin m, mittagLeffler β ν (((τ ^ β : ℝ) : ℂ) • Z) r j * Z j c :=
            Finset.sum_congr rfl fun j _ => by
              rw [mittagLeffler_entry_eq_tsum hβ hν,
                ← (show Summable (fun n : ℕ => (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ * ((((τ ^ β : ℝ) : ℂ) • Z) ^ n) r j) by
                  simpa only [Matrix.smul_apply, smul_eq_mul] using summable_mittagLeffler_entry hβ hν (((τ ^ β : ℝ) : ℂ) • Z) r j).tsum_mul_right]
    rw [hcomm]
  have hcongr : rlInt β (fun τ => Z.mulVec ((matKernel β ν Z τ).mulVec Φ) i) t =
      rlInt β (fun τ => (matKernel β ν Z τ).mulVec (Z.mulVec Φ) i) t := by
    rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne']; congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by rw [hZmul τ hτ.1]
  rw [hcongr, rlInt_matKernel_mulVec hβ hβ hν ht, matKernel_mulVec_eq_tsum hβ hν ht,
    matKernel_mulVec_eq_tsum hβ (by linarith) ht]
  have hs_full : Summable (fun n : ℕ =>
      ((Z ^ n).mulVec Φ i) / Complex.Gamma (↑((n : ℝ) * β + ν)) *
        ((t ^ ((n : ℝ) * β + ν - 1) : ℝ) : ℂ)) := by
    obtain ⟨M, hM_nn, hM, _⟩ := matrix_max_row_sum Z
    let W : ℝ := ∑ j : Fin m, ‖Φ j‖
    refine Summable.of_norm_bounded
      ((summable_pow_div_Gamma hβ hν (mul_nonneg hM_nn (Real.rpow_nonneg ht.le β))).mul_right
        (W * t ^ (ν - 1))) fun n => ?_
    have hG : 0 < Real.Gamma ((n : ℝ) * β + ν) := Real.Gamma_pos_of_pos (by positivity)
    have hZΦ : ‖(Z ^ n).mulVec Φ i‖ ≤ W * M ^ n := by
      calc ‖∑ j : Fin m, (Z ^ n) i j * Φ j‖
          ≤ ∑ j : Fin m, ‖(Z ^ n) i j‖ * ‖Φ j‖ := by
            simpa [norm_mul] using norm_sum_le Finset.univ (fun j => (Z ^ n) i j * Φ j)
        _ ≤ ∑ j : Fin m, M ^ n * ‖Φ j‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
              ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
                (matrix_pow_row_sum_le Z hM_nn hM n i)) (norm_nonneg _)
        _ = W * M ^ n := by rw [← Finset.mul_sum, mul_comm]
    rw [norm_mul, norm_div, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG.le,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
      show (n : ℝ) * β + ν - 1 = (n : ℝ) * β + (ν - 1) by ring, Real.rpow_add ht,
      mul_pow, ← Real.rpow_natCast (t ^ β) n, ← Real.rpow_mul ht.le, mul_comm β]
    calc ‖(Z ^ n).mulVec Φ i‖ / Real.Gamma ((n : ℝ) * β + ν) * (t ^ ((n : ℝ) * β) * t ^ (ν - 1))
        ≤ W * M ^ n / Real.Gamma ((n : ℝ) * β + ν) * (t ^ ((n : ℝ) * β) * t ^ (ν - 1)) := by gcongr
      _ = M ^ n * t ^ ((n : ℝ) * β) / Real.Gamma ((n : ℝ) * β + ν) * (W * t ^ (ν - 1)) := by ring
  rw [hs_full.tsum_eq_zero_add]
  congr 1
  · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, Matrix.one_mulVec, Complex.Gamma_ofReal, Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]; ring
  · refine tsum_congr fun n => ?_
    have hpow : (Z ^ n).mulVec (Z.mulVec Φ) = (Z ^ (n + 1)).mulVec Φ := by
      rw [Matrix.mulVec_mulVec, ← pow_succ]
    have hexp : ((n + 1 : ℕ) : ℝ) * β + ν = (n : ℝ) * β + (ν + β) := by push_cast; ring
    rw [hpow, hexp]

private lemma rlInt_add_fun {β t : ℝ} {f g : ℝ → ℂ} (hβ : 0 < β) (ht : 0 < t)
    (hf : IntervalIntegrable (fun τ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * f τ) volume 0 t)
    (hg : IntervalIntegrable (fun τ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * g τ) volume 0 t) :
    rlInt β (fun τ => f τ + g τ) t = rlInt β f t + rlInt β g t := by
  rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne', ← mul_add]
  congr 1
  rw [← intervalIntegral.integral_add hf hg]
  exact intervalIntegral.integral_congr fun _ _ => by ring

private lemma rlInt_sum_fun {ι : Type*} {β t : ℝ} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hβ : 0 < β) (ht : 0 < t)
    (hf : ∀ j ∈ s, IntervalIntegrable (fun τ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * f j τ) volume 0 t) :
    rlInt β (fun τ => ∑ j ∈ s, f j τ) t = ∑ j ∈ s, rlInt β (f j) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rlInt]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ j ∈ s, IntervalIntegrable (fun τ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * f j τ) volume 0 t :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun τ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * ∑ j ∈ s, f j τ) volume 0 t := by
      have heq : (fun τ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * ∑ j ∈ s, f j τ) =
          fun τ => ∑ j ∈ s, (((t - τ) ^ (β - 1) : ℝ) : ℂ) * f j τ := funext fun _ => Finset.mul_sum ..
      rw [heq]
      exact (IntervalIntegrable.sum s hfs).congr fun τ _ => by simp only [Finset.sum_apply]
    simp only [Finset.sum_insert ha]
    rw [rlInt_add_fun hβ ht hfa hsum_int, ih hfs]

private lemma intervalIntegrable_rpow_mul_of_bound {α γ t M : ℝ} {f : ℝ → ℂ}
    (hα : 0 < α) (hγ : 0 < γ) (ht : 0 < t)
    (hf : ContinuousOn f (Set.Ioc 0 t)) (hM : ∀ τ ∈ Set.Ioc 0 t, ‖f τ‖ ≤ M * τ ^ (γ - 1)) :
    IntervalIntegrable (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,
    ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
  refine ((integrable_rpow_prod_Ioo hγ hα ht).const_mul M).mono' ?_ ?_
  · have hc : ContinuousOn (fun τ : ℝ => (((t - τ) ^ (α - 1) : ℝ) : ℂ) * f τ) (Set.Ioo 0 t) :=
      fun τ hτ => ((Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_rpow_const (t - τ) (α - 1) (Or.inl (sub_pos.mpr hτ.2).ne')).comp
          (continuousAt_const.sub continuousAt_id))).mul
        (hf.continuousAt (Ioc_mem_nhds hτ.1 hτ.2))).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)]
    calc (t - τ) ^ (α - 1) * ‖f τ‖ ≤ (t - τ) ^ (α - 1) * (M * τ ^ (γ - 1)) :=
          mul_le_mul_of_nonneg_left (hM τ ⟨hτ.1, hτ.2.le⟩) (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
      _ = M * (τ ^ (γ - 1) * (t - τ) ^ (α - 1)) := by ring

private lemma volConv_cont_bound {f g : ℝ → ℂ} {α T Mf : ℝ}
    (hα : 0 < α) (hT : 0 < T)
    (hf_c : ContinuousOn f (Set.Ioc 0 T)) (hg_c : ContinuousOn g (Set.Icc 0 T))
    (hMf : ∀ τ ∈ Set.Ioc 0 T, ‖f τ‖ ≤ Mf * τ ^ (α - 1)) :
    ContinuousOn (volConv f g) (Set.Icc 0 T) ∧
      ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ t ∈ Set.Icc 0 T, ‖volConv f g t‖ ≤ Mf * Mg * t ^ α / α := by
  have hc := volConv_continuousOn hα hT hf_c hg_c hMf
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_c
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0 ⟨le_rfl, hT.le⟩)
  have hMf_nn : 0 ≤ Mf := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hMf T ⟨hT, le_rfl⟩)) (Real.rpow_pos_of_pos hT _)
  refine ⟨hc, Mg, hMg_nn, fun t ht => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0; simp [volConv, Real.zero_rpow hα.ne']
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  unfold volConv
  rw [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hdom_int : MeasureTheory.IntegrableOn (fun τ : ℝ => Mf * Mg * τ ^ (α - 1)) (Set.Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le htp.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by linarith : -1 < α - 1)).const_mul (Mf * Mg))).congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc
  calc ‖∫ τ in Set.Ioo 0 t, f τ * g (t - τ)‖
      ≤ ∫ τ in Set.Ioo 0 t, Mf * Mg * τ ^ (α - 1) :=
        MeasureTheory.norm_integral_le_of_norm_le hdom_int (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [norm_mul]
          calc ‖f τ‖ * ‖g (t - τ)‖ ≤ (Mf * τ ^ (α - 1)) * Mg :=
                mul_le_mul (hMf τ ⟨hτ.1, hτ.2.le.trans ht.2⟩)
                  (hMg (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1, ht.2]⟩)
                  (norm_nonneg _) (mul_nonneg hMf_nn (Real.rpow_nonneg hτ.1.le _))
            _ = Mf * Mg * τ ^ (α - 1) := by ring)
    _ = Mf * Mg * ∫ τ in (0 : ℝ)..t, τ ^ (α - 1) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htp.le,
          intervalIntegral.integral_const_mul]
    _ = Mf * Mg * t ^ α / α := by
        rw [_root_.integral_rpow (Or.inl (by linarith : -1 < α - 1)),
          show α - 1 + 1 = α by ring, Real.zero_rpow hα.ne', sub_zero]
        ring

private lemma volterra_matrix_unique {m : ℕ} {β : ℝ} (hβ : 0 < β)
    (Z : Matrix (Fin m) (Fin m) ℂ) (d : ℝ → Fin m → ℂ)
    (hd_c : ContinuousOn d (Set.Ici 0))
    (hd_eq : ∀ t : ℝ, 0 < t → ∀ i : Fin m, d t i = rlInt β (fun τ => Z.mulVec (d τ) i) t) :
    ∀ t : ℝ, 0 ≤ t → d t = 0 := by
  intro t0 ht0
  have hpos : ∀ t : ℝ, 0 < t → d t = 0 := fun t ht => by
    obtain ⟨M, hM_nn, hM, _⟩ := matrix_max_row_sum Z
    have hbd_ex : ∃ W : ℝ, 0 ≤ W ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ i : Fin m, ‖d s i‖ ≤ W := by
      by_cases hm : m = 0
      · subst hm; exact ⟨0, le_rfl, fun _ _ i => Fin.elim0 i⟩
      have hi : ∀ i : Fin m, ∃ Wi : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) t, ‖d s i‖ ≤ Wi := fun i =>
        isCompact_Icc.exists_bound_of_continuousOn
          ((continuous_apply i).comp_continuousOn (hd_c.mono (fun s hs => hs.1)))
      choose Wi hWi using hi
      let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      let W := Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ Wi
      exact ⟨W, (norm_nonneg (d 0 i0)).trans ((hWi i0 0 ⟨le_rfl, ht.le⟩).trans (Finset.le_sup' Wi (Finset.mem_univ i0))),
        fun s hs i => (hWi i s hs).trans (Finset.le_sup' Wi (Finset.mem_univ i))⟩
    obtain ⟨W, hW_nn, hW⟩ := hbd_ex
    have hind : ∀ k : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) t, ∀ i : Fin m,
        ‖d s i‖ ≤ W * (M * s ^ β) ^ k / Real.Gamma ((k : ℝ) * β + 1) := by
      intro k
      induction k with
      | zero => intro s hs i; simp [Real.Gamma_one, hW s ⟨hs.1.le, hs.2⟩ i]
      | succ k ih =>
        intro s hs i
        rw [hd_eq s hs.1 i, rlInt, if_neg hβ.ne', norm_mul, norm_inv, Complex.Gamma_ofReal,
          Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hβ).le,
          intervalIntegral.integral_of_le hs.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hGk : 0 < Real.Gamma ((k : ℝ) * β + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
        have hGk1 : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) := Real.Gamma_pos_of_pos (by positivity)
        let K : ℝ := W * M ^ (k + 1) / Real.Gamma ((k : ℝ) * β + 1)
        have hK_nn : 0 ≤ K := by positivity
        have hdom : MeasureTheory.IntegrableOn
            (fun τ : ℝ => K * (τ ^ (((k : ℝ) * β + 1) - 1) * (s - τ) ^ (β - 1))) (Set.Ioo 0 s) :=
          (integrable_rpow_prod_Ioo (by positivity : 0 < (k : ℝ) * β + 1) hβ hs.1).const_mul K
        have hstep : ‖∫ τ in Set.Ioo 0 s, (((s - τ) ^ (β - 1) : ℝ) : ℂ) * Z.mulVec (d τ) i‖ ≤
            ∫ τ in Set.Ioo 0 s, K * (τ ^ (((k : ℝ) * β + 1) - 1) * (s - τ) ^ (β - 1)) := by
          refine MeasureTheory.norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)]
          have hmv : ‖Z.mulVec (d τ) i‖ ≤ M * (W * (M * τ ^ β) ^ k / Real.Gamma ((k : ℝ) * β + 1)) := by
            calc ‖∑ j : Fin m, Z i j * d τ j‖
                ≤ ∑ j : Fin m, ‖Z i j‖ * ‖d τ j‖ := by
                  simpa [norm_mul] using norm_sum_le Finset.univ (fun j => Z i j * d τ j)
              _ ≤ ∑ j : Fin m, ‖Z i j‖ * (W * (M * τ ^ β) ^ k / Real.Gamma ((k : ℝ) * β + 1)) :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih τ ⟨hτ.1, hτ.2.le.trans hs.2⟩ j) (norm_nonneg _)
              _ = (∑ j : Fin m, ‖Z i j‖) * (W * (M * τ ^ β) ^ k / Real.Gamma ((k : ℝ) * β + 1)) := (Finset.sum_mul ..).symm
              _ ≤ M * (W * (M * τ ^ β) ^ k / Real.Gamma ((k : ℝ) * β + 1)) :=
                  mul_le_mul_of_nonneg_right (hM i) (div_nonneg (mul_nonneg hW_nn (pow_nonneg (mul_nonneg hM_nn (Real.rpow_nonneg hτ.1.le _)) _)) hGk.le)
          calc (s - τ) ^ (β - 1) * ‖Z.mulVec (d τ) i‖
              ≤ (s - τ) ^ (β - 1) * (M * (W * (M * τ ^ β) ^ k / Real.Gamma ((k : ℝ) * β + 1))) :=
                mul_le_mul_of_nonneg_left hmv (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
            _ = K * (τ ^ (((k : ℝ) * β + 1) - 1) * (s - τ) ^ (β - 1)) := by
                have htτ : (τ ^ β) ^ k = τ ^ ((k : ℝ) * β) := by
                  rw [← Real.rpow_natCast (τ ^ β) k, ← Real.rpow_mul hτ.1.le, mul_comm β]
                simp only [K, mul_pow, htτ, pow_succ', add_sub_cancel_right]; ring
        have hbeta_val := real_beta_integral_eq (by positivity : 0 < (k : ℝ) * β + 1) hβ hs.1
        calc (Real.Gamma β)⁻¹ * ‖∫ τ in Set.Ioo 0 s, (((s - τ) ^ (β - 1) : ℝ) : ℂ) * Z.mulVec (d τ) i‖
            ≤ (Real.Gamma β)⁻¹ * ∫ τ in Set.Ioo 0 s, K * (τ ^ (((k : ℝ) * β + 1) - 1) * (s - τ) ^ (β - 1)) :=
              mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hGβ.le)
          _ = (Real.Gamma β)⁻¹ * (K * (Real.Gamma ((k : ℝ) * β + 1) * Real.Gamma β /
                Real.Gamma ((k : ℝ) * β + 1 + β) * s ^ ((k : ℝ) * β + 1 + β - 1))) := by
              rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le, hbeta_val]
          _ = W * (M * s ^ β) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β + 1) := by
              have hidx : (k : ℝ) * β + 1 + β = ((k + 1 : ℕ) : ℝ) * β + 1 := by push_cast; ring
              have hsp : (s ^ β) ^ (k + 1) = s ^ (((k + 1 : ℕ) : ℝ) * β) := by
                rw [← Real.rpow_natCast (s ^ β) (k + 1), ← Real.rpow_mul hs.1.le, mul_comm β]
              rw [hidx, mul_pow, hsp, show ((k + 1 : ℕ) : ℝ) * β + 1 - 1 = ((k + 1 : ℕ) : ℝ) * β by ring]
              simp only [K]
              field_simp [hGβ.ne', hGk.ne', hGk1.ne']
    ext i
    have htend : Filter.Tendsto (fun k : ℕ => W * ((M * t ^ β) ^ k / Real.Gamma ((k : ℝ) * β + 1)))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (summable_pow_div_Gamma hβ one_pos
        (mul_nonneg hM_nn (Real.rpow_nonneg ht.le β))).tendsto_atTop_zero.const_mul W
    have hle : ‖d t i‖ ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall fun k => by
      have := hind k t ⟨ht, le_rfl⟩ i; linarith [show W * (M * t ^ β) ^ k / Real.Gamma ((k : ℝ) * β + 1) =
        W * ((M * t ^ β) ^ k / Real.Gamma ((k : ℝ) * β + 1)) by ring])
    exact norm_le_zero_iff.mp hle
  by_cases h0 : t0 = 0
  · subst h0
    have htend_d : Filter.Tendsto d (nhdsWithin 0 (Set.Ioi 0)) (nhds (d 0)) :=
      ((hd_c 0 (by simp : (0 : ℝ) ∈ Set.Ici 0)).mono Set.Ioi_subset_Ici_self).tendsto
    have htend_0 : Filter.Tendsto d (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hpos s hs).symm)
    exact tendsto_nhds_unique htend_d htend_0
  · exact hpos t0 (lt_of_le_of_ne ht0 (Ne.symm h0))

private lemma commensurate_system {m : ℕ} {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (Z : Matrix (Fin m) (Fin m) ℂ) (Φ : Fin m → ℂ) (h : ℝ → Fin m → ℂ)
    (hh : ContinuousOn h (Set.Ici 0)) :
    let u : ℝ → Fin m → ℂ := fun t =>
      (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ +
        fun i => ∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i
    ContinuousOn u (Set.Ici 0) ∧
    u 0 = Φ ∧
    (∀ t : ℝ, 0 < t → ∀ i : Fin m,
      u t i = Φ i + rlInt β (fun τ => Z.mulVec (u τ) i + h τ i) t) ∧
    (∀ w : ℝ → Fin m → ℂ, ContinuousOn w (Set.Ici 0) →
      (∀ t : ℝ, 0 < t → ∀ i : Fin m,
        w t i = Φ i + rlInt β (fun τ => Z.mulVec (w τ) i + h τ i) t) →
      ∀ t : ℝ, 0 ≤ t → w t = u t) ∧
    (∀ t : ℝ, 0 < t → ∀ i : Fin m,
      caputoDeriv β (fun s => (mittagLeffler β 1 (((s ^ β : ℝ) : ℂ) • Z)).mulVec Φ i) t =
        Z.mulVec ((mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ) i) ∧
    let v : ℝ → Fin m → ℂ := fun t =>
      (matKernel β β Z t).mulVec Φ +
        fun i => ∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i
    (∀ t : ℝ, 0 < t → ∀ i : Fin m,
      v t i = ((t ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * Φ i +
        rlInt β (fun τ => Z.mulVec (v τ) i + h τ i) t) ∧
    (β < 1 →
      (∀ t : ℝ, 0 < t → ∀ i : Fin m,
        rlInt (1 - β) (fun s => (matKernel β β Z s).mulVec Φ i) t =
          (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ i) ∧
      (∀ i : Fin m,
        Filter.Tendsto (fun t : ℝ => rlInt (1 - β) (fun s => (matKernel β β Z s).mulVec Φ i) t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Φ i)))) := by
  intro u
  obtain ⟨M, hM_nn, hM, _⟩ := matrix_max_row_sum Z
  have hconv_eq : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin m,
      (∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i) =
        ∑ j : Fin m, volConv (fun r => matKernel β β Z r i j) (fun τ => h τ j) t := fun t ht i => by
    by_cases ht0 : t = 0
    · subst ht0; simp [volConv]
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    obtain ⟨C, hC_nn, hC⟩ := matKernel_norm_le (T := t) hβ hβ hM_nn Z hM
    have hh_int : ∀ j : Fin m, IntervalIntegrable
        (fun τ : ℝ => matKernel β β Z (t - τ) i j * h τ j) volume 0 t := fun j => by
      obtain ⟨Mj, hMj⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_apply j).comp_continuousOn (hh.mono (fun s hs => hs.1)))
      have hMj_nn : 0 ≤ Mj := (norm_nonneg (h 0 j)).trans (hMj 0 ⟨le_rfl, ht⟩)
      have h1 := intervalIntegrable_rpow_mul_of_bound hβ one_pos htp
        ((continuous_apply j).comp_continuousOn (hh.mono (fun s hs => hs.1.le)))
        (M := Mj) (fun τ hτ => by simpa using hMj τ ⟨hτ.1.le, hτ.2⟩)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo one_pos hβ htp).const_mul (C * Mj)).mono' ?_ ?_
      · exact ((((matKernel_continuousOn hβ hβ Z i j).comp (continuous_const.sub continuous_id).continuousOn
          fun τ hτ => sub_pos.mpr hτ.2).mul ((continuous_apply j).comp_continuousOn (hh.mono fun τ hτ => hτ.1.le)))).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_mul]
        calc ‖matKernel β β Z (t - τ) i j‖ * ‖h τ j‖
            ≤ (C * (t - τ) ^ (β - 1)) * Mj :=
              mul_le_mul (hC (t - τ) ⟨sub_pos.mpr hτ.2, sub_le_self t hτ.1.le⟩ i j)
                (hMj τ ⟨hτ.1.le, hτ.2.le⟩) (norm_nonneg _)
                (mul_nonneg hC_nn (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
          _ = C * Mj * (τ ^ ((1 : ℝ) - 1) * (t - τ) ^ (β - 1)) := by simp; ring
    have heq : (fun τ : ℝ => (matKernel β β Z (t - τ)).mulVec (h τ) i) =
        fun τ : ℝ => ∑ j : Fin m, matKernel β β Z (t - τ) i j * h τ j := rfl
    rw [heq, intervalIntegral.integral_finset_sum (fun j _ => hh_int j)]
    exact Finset.sum_congr rfl fun j _ => by
      have hc := volConv_comm (fun r => matKernel β β Z r i j) (fun τ => h τ j) t
      unfold volConv at hc ⊢; rw [hc]
      exact intervalIntegral.integral_congr fun _ _ => by ring
  have hhom_c : ContinuousOn (fun t : ℝ => (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ) (Set.Ici 0) :=
    continuousOn_pi.mpr fun i => by
      change ContinuousOn (fun t : ℝ => ∑ j : Fin m, mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z) i j * Φ j) (Set.Ici 0)
      exact continuousOn_finset_sum _ fun j _ => (mittagLeffler_pow_continuousOn hβ one_pos Z i j).mul continuousOn_const
  have hpart_c : ContinuousOn (fun t : ℝ => fun i : Fin m => ∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i) (Set.Ici 0) := by
    intro t0 ht0
    let T : ℝ := t0 + 1
    have hT : 0 < T := by dsimp only [T]; linarith [Set.mem_Ici.mp ht0]
    obtain ⟨C, hC_nn, hC⟩ := matKernel_norm_le (T := T) hβ hβ hM_nn Z hM
    have hc_T : ContinuousOn (fun t : ℝ => fun i : Fin m =>
        ∑ j : Fin m, volConv (fun r => matKernel β β Z r i j) (fun τ => h τ j) t) (Set.Icc 0 T) :=
      continuousOn_pi.mpr fun i => continuousOn_finset_sum _ fun j _ =>
        volConv_continuousOn hβ hT ((matKernel_continuousOn hβ hβ Z i j).mono Set.Ioc_subset_Ioi_self)
          ((continuous_apply j).comp_continuousOn (hh.mono (fun s hs => hs.1)))
          (fun τ hτ => hC τ hτ i j)
    have hnh : Set.Icc 0 T ∈ nhdsWithin t0 (Set.Ici 0) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Iio T, Iio_mem_nhds (by linarith),
        fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1.le⟩⟩
    have heq_T : ∀ t ∈ Set.Icc (0 : ℝ) T,
        (fun i : Fin m => ∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i) =
          fun i : Fin m => ∑ j : Fin m, volConv (fun r => matKernel β β Z r i j) (fun τ => h τ j) t :=
      fun t ht => funext fun i => hconv_eq t ht.1 i
    exact ((hc_T.congr heq_T) t0 ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hnh
  have hu_c : ContinuousOn u (Set.Ici 0) := hhom_c.add hpart_c
  have hu_0 : u 0 = Φ := by
    ext i
    simp [u, Real.zero_rpow hβ.ne', mittagLeffler_zero hβ]
  have hhom_eq_mk : ∀ t : ℝ, 0 < t → (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ =
      (matKernel β 1 Z t).mulVec Φ := fun t _ => by simp [matKernel]
  have hinhom_vol : ∀ t : ℝ, 0 < t → ∀ i : Fin m,
      (∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i) =
        rlInt β (fun τ => Z.mulVec (fun r => ∫ σ in (0 : ℝ)..τ, (matKernel β β Z (τ - σ)).mulVec (h σ) r) i + h τ i) t := by
    intro t ht i
    obtain ⟨C, hC_nn, hC⟩ := matKernel_norm_le (T := t) hβ hβ hM_nn Z hM
    have hMh_ex : ∃ Mh : ℝ, 0 ≤ Mh ∧ ∀ σ ∈ Set.Icc (0 : ℝ) t, ∀ j : Fin m, ‖h σ j‖ ≤ Mh := by
      by_cases hm : m = 0
      · subst hm; exact ⟨0, le_rfl, fun _ _ j => Fin.elim0 j⟩
      choose Mj hMj using fun j : Fin m => isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_apply j).comp_continuousOn (hh.mono (fun s hs => hs.1)))
      let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      let Mh := Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ Mj
      exact ⟨Mh, (norm_nonneg (h 0 i0)).trans ((hMj i0 0 ⟨le_rfl, ht.le⟩).trans (Finset.le_sup' Mj (Finset.mem_univ i0))),
        fun σ hσ j => (hMj j σ hσ).trans (Finset.le_sup' Mj (Finset.mem_univ j))⟩
    obtain ⟨Mh, hMh_nn, hMh⟩ := hMh_ex
    have hp_vol : ∀ r j : Fin m, ∀ σ ∈ Set.Ioc (0 : ℝ) t,
        volConv (fun ρ => matKernel β β Z ρ r j) (fun τ => h τ j) σ =
          (if r = j then rlInt β (fun τ => h τ j) σ else 0) +
            rlInt β (fun τ => ∑ l : Fin m, Z r l * volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ) σ := by
      intro r j σ hσ
      have hej : ∀ ρ : ℝ, 0 < ρ →
          matKernel β β Z ρ r j =
            (if r = j then ((ρ ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) else 0) +
              rlInt β (fun τ => ∑ l : Fin m, Z r l * matKernel β β Z τ l j) ρ := fun ρ hρ => by
        have hstep := rlInt_Z_matKernel_mulVec hβ hβ hρ Z (Pi.single j 1) r
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hstep
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm] using hstep
      have hterm1 : volConv (fun ρ => if r = j then ((ρ ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) else 0) (fun τ => h τ j) σ =
          if r = j then rlInt β (fun τ => h τ j) σ else 0 := by
        by_cases hrj : r = j
        · subst hrj; simp only [ite_true, volConv_comm, rlInt_eq_volConv hβ]
          unfold volConv; refine intervalIntegral.integral_congr fun _ _ => ?_
          simp only [Complex.Gamma_ofReal, Complex.ofReal_div]; ring
        · simp [hrj, volConv]
      have hterm2 : volConv (fun ρ => rlInt β (fun τ => ∑ l : Fin m, Z r l * matKernel β β Z τ l j) ρ) (fun τ => h τ j) σ =
          rlInt β (fun τ => ∑ l : Fin m, Z r l * volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ) σ := by
        have hker_c : ContinuousOn (fun ρ : ℝ => ((Complex.Gamma (β : ℂ))⁻¹ * ((ρ ^ (β - 1) : ℝ) : ℂ))) (Set.Ioc 0 σ) :=
          continuousOn_const.mul (fun ρ hρ => (Complex.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_rpow_const ρ (β - 1) (Or.inl hρ.1.ne'))).continuousWithinAt)
        have hker_b : ∀ ρ ∈ Set.Ioc (0 : ℝ) σ,
            ‖(Complex.Gamma (β : ℂ))⁻¹ * ((ρ ^ (β - 1) : ℝ) : ℂ)‖ ≤ (Real.Gamma β)⁻¹ * ρ ^ (β - 1) := fun ρ hρ => by
          rw [norm_mul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real,
            Real.norm_of_nonneg (Real.Gamma_pos_of_pos hβ).le, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hρ.1.le _)]
        have hsum_c : ContinuousOn (fun ρ : ℝ => ∑ l : Fin m, Z r l * matKernel β β Z ρ l j) (Set.Ioc 0 σ) :=
          continuousOn_finset_sum _ fun l _ => continuousOn_const.mul ((matKernel_continuousOn hβ hβ Z l j).mono Set.Ioc_subset_Ioi_self)
        have hsum_b : ∀ ρ ∈ Set.Ioc (0 : ℝ) σ, ‖∑ l : Fin m, Z r l * matKernel β β Z ρ l j‖ ≤ (M * C) * ρ ^ (β - 1) := fun ρ hρ => by
          calc ‖∑ l : Fin m, Z r l * matKernel β β Z ρ l j‖
              ≤ ∑ l : Fin m, ‖Z r l‖ * ‖matKernel β β Z ρ l j‖ := by
                simpa [norm_mul] using norm_sum_le Finset.univ (fun l => Z r l * matKernel β β Z ρ l j)
            _ ≤ ∑ l : Fin m, ‖Z r l‖ * (C * ρ ^ (β - 1)) :=
                Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hC ρ ⟨hρ.1, hρ.2.trans hσ.2⟩ l j) (norm_nonneg _)
            _ = (∑ l : Fin m, ‖Z r l‖) * (C * ρ ^ (β - 1)) := (Finset.sum_mul ..).symm
            _ ≤ M * (C * ρ ^ (β - 1)) := mul_le_mul_of_nonneg_right (hM r) (mul_nonneg hC_nn (Real.rpow_nonneg hρ.1.le _))
            _ = M * C * ρ ^ (β - 1) := by ring
        have hhj_c : ContinuousOn (fun τ : ℝ => h τ j) (Set.Ioc 0 σ) :=
          (continuous_apply j).comp_continuousOn (hh.mono (fun s hs => hs.1.le))
        have hhj_b : ∀ τ ∈ Set.Ioc (0 : ℝ) σ, ‖h τ j‖ ≤ Mh * τ ^ ((1 : ℝ) - 1) := fun τ hτ => by
          simpa using hMh τ ⟨hτ.1.le, hτ.2.trans hσ.2⟩ j
        rw [show (fun ρ => rlInt β (fun τ => ∑ l : Fin m, Z r l * matKernel β β Z τ l j) ρ) =
            volConv (fun ρ => (Complex.Gamma (β : ℂ))⁻¹ * ((ρ ^ (β - 1) : ℝ) : ℂ))
              (fun ρ => ∑ l : Fin m, Z r l * matKernel β β Z ρ l j) from
            funext fun ρ => (rlInt_eq_volConv hβ _).trans (volConv_comm ..)]
        rw [volConv_assoc hβ hβ one_pos hσ.1 hker_c hsum_c hhj_c hker_b hsum_b hhj_b,
          volConv_comm, ← rlInt_eq_volConv hβ]
        rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne']; congr 1
        rw [intervalIntegral.integral_of_le hσ.1.le, intervalIntegral.integral_of_le hσ.1.le]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => congr_arg _ ?_
        change (∫ u in (0 : ℝ)..τ, (∑ l : Fin m, Z r l * matKernel β β Z u l j) * h (τ - u) j) = _
        have heq_in : (fun u : ℝ => (∑ l : Fin m, Z r l * matKernel β β Z u l j) * h (τ - u) j) =
            fun u : ℝ => ∑ l : Fin m, Z r l * (matKernel β β Z u l j * h (τ - u) j) := funext fun u => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
        rw [heq_in, intervalIntegral.integral_finset_sum]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [intervalIntegral.integral_const_mul]; rfl
        · intro l _
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1.le,
            ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
          refine ((integrable_rpow_prod_Ioo hβ one_pos hτ.1).const_mul (‖Z r l‖ * C * Mh)).mono' ?_ ?_
          · exact (continuousOn_const.mul (((matKernel_continuousOn hβ hβ Z l j).mono Set.Ioo_subset_Ioi_self).mul
              (((continuous_apply j).comp_continuousOn (hh.mono (fun s (hs : s ∈ Set.Icc 0 t) => hs.1))).comp
                (continuous_const.sub continuous_id).continuousOn
                (fun u (hu : u ∈ Set.Ioo 0 τ) => by simp only [Pi.sub_apply, id_eq]; exact ⟨sub_nonneg.mpr hu.2.le, by linarith [hu.1, hτ.2, hσ.2]⟩)))).aestronglyMeasurable measurableSet_Ioo
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            rw [norm_mul, norm_mul]
            simp only [sub_self, Real.rpow_zero, mul_one]
            calc ‖Z r l‖ * (‖matKernel β β Z u l j‖ * ‖h (τ - u) j‖)
                ≤ ‖Z r l‖ * ((C * u ^ (β - 1)) * Mh) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (hC u ⟨hu.1, hu.2.le.trans (hτ.2.trans hσ.2)⟩ l j)
                      (hMh (τ - u) ⟨by linarith [hu.2], by linarith [hu.1, hτ.2, hσ.2]⟩ j)
                      (norm_nonneg _) (mul_nonneg hC_nn (Real.rpow_nonneg hu.1.le _)))
                    (norm_nonneg _)
              _ = ‖Z r l‖ * C * Mh * u ^ (β - 1) := by ring
      have heq_vc : volConv (fun ρ => matKernel β β Z ρ r j) (fun τ => h τ j) σ =
          volConv (fun ρ => (if r = j then ((ρ ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) else 0) +
            rlInt β (fun τ => ∑ l : Fin m, Z r l * matKernel β β Z τ l j) ρ) (fun τ => h τ j) σ := by
        unfold volConv
        rw [intervalIntegral.integral_of_le hσ.1.le, intervalIntegral.integral_of_le hσ.1.le]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ρ hρ => by dsimp only; rw [hej ρ hρ.1]
      rw [heq_vc]
      have h1_int : IntervalIntegrable (fun ρ =>
          (if r = j then ((ρ ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) else 0) * h (σ - ρ) j) volume 0 σ := by
        by_cases hrj : r = j
        · subst hrj; simp only [ite_true]
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.1.le,
            ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
          refine ((integrable_rpow_prod_Ioo hβ one_pos hσ.1).const_mul ((Real.Gamma β)⁻¹ * Mh)).mono' ?_ ?_
          · have hkc : ContinuousOn (fun ρ : ℝ => ((ρ ^ (β - 1) / Real.Gamma β : ℝ) : ℂ)) (Set.Ioo 0 σ) :=
              fun ρ hρ => (Complex.continuous_ofReal.continuousAt.comp
                ((Real.continuousAt_rpow_const ρ (β - 1) (Or.inl hρ.1.ne')).div_const (Real.Gamma β))).continuousWithinAt
            exact (hkc.mul (((continuous_apply r).comp_continuousOn hh).comp (continuous_const.sub continuous_id).continuousOn
              (fun ρ hρ => sub_nonneg.mpr hρ.2.le))).aestronglyMeasurable measurableSet_Ioo
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hρ.1.le _) (Real.Gamma_pos_of_pos hβ).le)]
            simp only [sub_self, Real.rpow_zero, mul_one, div_eq_mul_inv]
            calc ρ ^ (β - 1) * (Real.Gamma β)⁻¹ * ‖h (σ - ρ) r‖
                ≤ ρ ^ (β - 1) * (Real.Gamma β)⁻¹ * Mh :=
                  mul_le_mul_of_nonneg_left (hMh (σ - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1, hσ.2]⟩ r)
                    (mul_nonneg (Real.rpow_nonneg hρ.1.le _) (inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ).le))
              _ = (Real.Gamma β)⁻¹ * Mh * ρ ^ (β - 1) := by ring
        · simp [hrj]
      have h2_int : IntervalIntegrable (fun ρ =>
          rlInt β (fun τ => ∑ l : Fin m, Z r l * matKernel β β Z τ l j) ρ * h (σ - ρ) j) volume 0 σ := by
        have ⟨hrc, M', hM'⟩ := rlInt_singular_bound (f := fun τ => ∑ l : Fin m, Z r l * matKernel β β Z τ l j) hβ hβ hσ.1
          (continuousOn_finset_sum Finset.univ fun l _ => continuousOn_const.mul ((matKernel_continuousOn hβ hβ Z l j).mono Set.Ioc_subset_Ioi_self))
          (M := M * C) (fun ρ hρ => by
            calc ‖∑ l : Fin m, Z r l * matKernel β β Z ρ l j‖
                ≤ ∑ l : Fin m, ‖Z r l‖ * ‖matKernel β β Z ρ l j‖ := by
                  simpa [norm_mul] using norm_sum_le Finset.univ (fun l => Z r l * matKernel β β Z ρ l j)
              _ ≤ ∑ l : Fin m, ‖Z r l‖ * (C * ρ ^ (β - 1)) :=
                  Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hC ρ ⟨hρ.1, hρ.2.trans hσ.2⟩ l j) (norm_nonneg _)
              _ = (∑ l : Fin m, ‖Z r l‖) * (C * ρ ^ (β - 1)) := (Finset.sum_mul ..).symm
              _ ≤ M * (C * ρ ^ (β - 1)) := mul_le_mul_of_nonneg_right (hM r) (mul_nonneg hC_nn (Real.rpow_nonneg hρ.1.le _))
              _ = M * C * ρ ^ (β - 1) := by ring)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.1.le,
          ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
        refine ((integrable_rpow_prod_Ioo (by linarith : 0 < β + β) one_pos hσ.1).const_mul (M' * Mh)).mono' ?_ ?_
        · exact ((hrc.mono Set.Ioo_subset_Ioc_self).mul
            (((continuous_apply j).comp_continuousOn hh).comp (continuous_const.sub continuous_id).continuousOn
              (fun ρ (hρ : ρ ∈ Set.Ioo 0 σ) => sub_nonneg.mpr hρ.2.le))).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
          rw [norm_mul]
          have hM'_nn : 0 ≤ M' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM' ρ ⟨hρ.1, hρ.2.le⟩)) (Real.rpow_pos_of_pos hρ.1 _)
          simp only [sub_self, Real.rpow_zero, mul_one]
          calc ‖rlInt β (fun τ => ∑ l : Fin m, Z r l * matKernel β β Z τ l j) ρ‖ * ‖h (σ - ρ) j‖
              ≤ (M' * ρ ^ (β + β - 1)) * Mh :=
                mul_le_mul (hM' ρ ⟨hρ.1, hρ.2.le⟩) (hMh (σ - ρ) ⟨by linarith [hρ.2], by linarith [hρ.1, hσ.2]⟩ j)
                  (norm_nonneg _) (mul_nonneg hM'_nn (Real.rpow_nonneg hρ.1.le _))
            _ = M' * Mh * ρ ^ (β + β - 1) := by ring
      have hadd_vc : volConv (fun ρ => (if r = j then ((ρ ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) else 0) +
          rlInt β (fun τ => ∑ l : Fin m, Z r l * matKernel β β Z τ l j) ρ) (fun τ => h τ j) σ =
          volConv (fun ρ => if r = j then ((ρ ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) else 0) (fun τ => h τ j) σ +
          volConv (fun ρ => rlInt β (fun τ => ∑ l : Fin m, Z r l * matKernel β β Z τ l j) ρ) (fun τ => h τ j) σ := by
        unfold volConv; rw [← intervalIntegral.integral_add h1_int h2_int]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      rw [hadd_vc, hterm1, hterm2]
    rw [hconv_eq t ht.le i]
    have hsum_eq : ∑ j : Fin m, volConv (fun r => matKernel β β Z r i j) (fun τ => h τ j) t =
        (∑ j : Fin m, if i = j then rlInt β (fun τ => h τ j) t else 0) +
        ∑ j : Fin m, rlInt β (fun τ => ∑ l : Fin m, Z i l * volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ) t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hp_vol i j t ⟨ht, le_rfl⟩
    rw [hsum_eq]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hvol_c : ∀ l j : Fin m, ContinuousOn (fun τ : ℝ => volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ) (Set.Icc 0 t) :=
      fun l j => volConv_continuousOn hβ ht ((matKernel_continuousOn hβ hβ Z l j).mono Set.Ioc_subset_Ioi_self)
        ((continuous_apply j).comp_continuousOn (hh.mono (fun s hs => hs.1))) (fun τ hτ => hC τ hτ l j)
    have hrhs_int : ∀ j : Fin m, IntervalIntegrable (fun τ : ℝ =>
        (((t - τ) ^ (β - 1) : ℝ) : ℂ) * ∑ l : Fin m, Z i l * volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ) volume 0 t := fun j => by
      obtain ⟨Bj, hBj⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuousOn_finset_sum _ fun l _ => continuousOn_const.mul (hvol_c l j))
      exact intervalIntegrable_rpow_mul_of_bound hβ one_pos ht
        ((continuousOn_finset_sum _ fun l _ => continuousOn_const.mul (hvol_c l j)).mono Set.Ioc_subset_Icc_self)
        (M := Bj) (fun τ hτ => by simpa using hBj τ ⟨hτ.1.le, hτ.2⟩)
    have hh_int_i : IntervalIntegrable (fun τ : ℝ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * h τ i) volume 0 t :=
      intervalIntegrable_rpow_mul_of_bound hβ one_pos ht
        ((continuous_apply i).comp_continuousOn (hh.mono (fun s hs => hs.1.le)))
        (M := Mh) (fun τ hτ => by simpa using hMh τ ⟨hτ.1.le, hτ.2⟩ i)
    rw [← rlInt_sum_fun Finset.univ hβ ht (fun j _ => hrhs_int j), add_comm,
      ← rlInt_add_fun hβ ht (by
        have heq : (fun τ => (((t - τ) ^ (β - 1) : ℝ) : ℂ) * ∑ j : Fin m, ∑ l : Fin m, Z i l * volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ) =
            fun τ => ∑ j : Fin m, (((t - τ) ^ (β - 1) : ℝ) : ℂ) * ∑ l : Fin m, Z i l * volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ :=
          funext fun _ => Finset.mul_sum ..
        rw [heq]; exact (IntervalIntegrable.sum Finset.univ fun j _ => hrhs_int j).congr fun τ _ => by simp only [Finset.sum_apply]) hh_int_i]
    rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne']; congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    congr 1; congr 1
    calc ∑ j : Fin m, ∑ l : Fin m, Z i l * volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ
        = ∑ l : Fin m, ∑ j : Fin m, Z i l * volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ := Finset.sum_comm
      _ = ∑ l : Fin m, Z i l * ∑ j : Fin m, volConv (fun ρ => matKernel β β Z ρ l j) (fun u => h u j) τ :=
          Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm
      _ = Z.mulVec (fun r => ∫ σ in (0 : ℝ)..τ, (matKernel β β Z (τ - σ)).mulVec (h σ) r) i :=
          Finset.sum_congr rfl fun l _ => by dsimp only; rw [hconv_eq τ hτ.1.le l]
  have hu_vol : ∀ t : ℝ, 0 < t → ∀ i : Fin m,
      u t i = Φ i + rlInt β (fun τ => Z.mulVec (u τ) i + h τ i) t := by
    intro t ht i
    have hhom_v : (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ i =
        Φ i + rlInt β (fun τ => Z.mulVec ((mittagLeffler β 1 (((τ ^ β : ℝ) : ℂ) • Z)).mulVec Φ) i) t := by
      have hv := rlInt_Z_matKernel_mulVec hβ one_pos ht Z Φ i
      simpa [matKernel, Real.Gamma_one] using hv
    have hpart_v := hinhom_vol t ht i
    let f1 : ℝ → ℂ := fun τ => Z.mulVec ((mittagLeffler β 1 (((τ ^ β : ℝ) : ℂ) • Z)).mulVec Φ) i
    let f2 : ℝ → ℂ := fun τ => Z.mulVec (fun r => ∫ σ in (0 : ℝ)..τ, (matKernel β β Z (τ - σ)).mulVec (h σ) r) i + h τ i
    have hf1_c : ContinuousOn f1 (Set.Icc 0 t) := by
      change ContinuousOn (fun τ : ℝ => ∑ j : Fin m, Z i j * (mittagLeffler β 1 (((τ ^ β : ℝ) : ℂ) • Z)).mulVec Φ j) (Set.Icc 0 t)
      exact continuousOn_finset_sum Finset.univ fun j _ => continuousOn_const.mul ((continuous_apply j).comp_continuousOn (hhom_c.mono fun s (hs : s ∈ Set.Icc 0 t) => hs.1))
    have hf2_c : ContinuousOn f2 (Set.Icc 0 t) := by
      change ContinuousOn (fun τ : ℝ => (∑ j : Fin m, Z i j * ∫ σ in (0 : ℝ)..τ, (matKernel β β Z (τ - σ)).mulVec (h σ) j) + h τ i) (Set.Icc 0 t)
      exact (continuousOn_finset_sum Finset.univ fun j _ => continuousOn_const.mul ((continuous_apply j).comp_continuousOn (hpart_c.mono fun s (hs : s ∈ Set.Icc 0 t) => hs.1))).add
        ((continuous_apply i).comp_continuousOn (hh.mono fun s (hs : s ∈ Set.Icc 0 t) => hs.1))
    obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hf1_c
    obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2_c
    have h1_int := intervalIntegrable_rpow_mul_of_bound hβ one_pos ht (hf1_c.mono Set.Ioc_subset_Icc_self) (M := B1) (fun τ hτ => by simpa using hB1 τ ⟨hτ.1.le, hτ.2⟩)
    have h2_int := intervalIntegrable_rpow_mul_of_bound hβ one_pos ht (hf2_c.mono Set.Ioc_subset_Icc_self) (M := B2) (fun τ hτ => by simpa using hB2 τ ⟨hτ.1.le, hτ.2⟩)
    change (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ i +
      (∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i) = _
    rw [hhom_v, hpart_v, add_assoc, ← rlInt_add_fun hβ ht h1_int h2_int]
    congr 1
    rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne']; congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ => by
      simp only [f1, f2, u, Pi.add_apply, Matrix.mulVec_add]; ring
  have hu_uniq : ∀ w : ℝ → Fin m → ℂ, ContinuousOn w (Set.Ici 0) →
      (∀ t : ℝ, 0 < t → ∀ i : Fin m,
        w t i = Φ i + rlInt β (fun τ => Z.mulVec (w τ) i + h τ i) t) →
      ∀ t : ℝ, 0 ≤ t → w t = u t := fun w hw hw_eq t ht => by
    have hd_c : ContinuousOn (fun s => w s - u s) (Set.Ici 0) := hw.sub hu_c
    have hd_eq : ∀ s : ℝ, 0 < s → ∀ i : Fin m,
        (w s - u s) i = rlInt β (fun τ => Z.mulVec ((w τ - u τ)) i) s := fun s hs i => by
      have hws := hw_eq s hs i
      have hus := hu_vol s hs i
      have hwc : ContinuousOn (fun τ : ℝ => Z.mulVec (w τ) i + h τ i) (Set.Icc 0 s) :=
        (continuousOn_finset_sum Finset.univ fun j _ => continuousOn_const.mul ((continuous_apply j).comp_continuousOn (hw.mono fun r (hr : r ∈ Set.Icc 0 s) => hr.1))).add
          ((continuous_apply i).comp_continuousOn (hh.mono fun r hr => hr.1))
      have huc : ContinuousOn (fun τ : ℝ => -(Z.mulVec (u τ) i + h τ i)) (Set.Icc 0 s) :=
        ((continuousOn_finset_sum Finset.univ fun j _ => continuousOn_const.mul ((continuous_apply j).comp_continuousOn (hu_c.mono fun r (hr : r ∈ Set.Icc 0 s) => hr.1))).add
          ((continuous_apply i).comp_continuousOn (hh.mono fun r hr => hr.1))).neg
      obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
      obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
      have hw_i := intervalIntegrable_rpow_mul_of_bound hβ one_pos hs (hwc.mono Set.Ioc_subset_Icc_self) (M := Bw) (fun τ hτ => by simpa using hBw τ ⟨hτ.1.le, hτ.2⟩)
      have hu_i := intervalIntegrable_rpow_mul_of_bound hβ one_pos hs (huc.mono Set.Ioc_subset_Icc_self) (M := Bu) (fun τ hτ => by simpa using hBu τ ⟨hτ.1.le, hτ.2⟩)
      have hneg : -rlInt β (fun τ => Z.mulVec (u τ) i + h τ i) s = rlInt β (fun τ => -(Z.mulVec (u τ) i + h τ i)) s := by
        simpa using (rlInt_const_mul (-1 : ℂ) (fun τ => Z.mulVec (u τ) i + h τ i) (β := β) (t := s)).symm
      change w s i - u s i = _
      rw [hws, hus, show Φ i + rlInt β (fun τ => Z.mulVec (w τ) i + h τ i) s -
          (Φ i + rlInt β (fun τ => Z.mulVec (u τ) i + h τ i) s) =
          rlInt β (fun τ => Z.mulVec (w τ) i + h τ i) s + -rlInt β (fun τ => Z.mulVec (u τ) i + h τ i) s by ring,
        hneg, ← rlInt_add_fun hβ hs hw_i hu_i]
      rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne']; congr 1
      rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ => by
        simp only [Matrix.mulVec_sub, Pi.sub_apply]; ring
    exact sub_eq_zero.mp (volterra_matrix_unique hβ Z (fun s => w s - u s) hd_c hd_eq t ht)
  have hcap_hom : ∀ t : ℝ, 0 < t → ∀ i : Fin m,
      caputoDeriv β (fun s => (mittagLeffler β 1 (((s ^ β : ℝ) : ℂ) • Z)).mulVec Φ i) t =
        Z.mulVec ((mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ) i := by
    intro t ht i
    let F : ℝ → ℂ := fun s => (mittagLeffler β 1 (((s ^ β : ℝ) : ℂ) • Z)).mulVec Φ i
    let G : ℝ → ℂ := fun s => Z.mulVec ((mittagLeffler β 1 (((s ^ β : ℝ) : ℂ) • Z)).mulVec Φ) i
    have hG_c : ContinuousOn G (Set.Ici 0) :=
      continuousOn_finset_sum Finset.univ fun j _ => continuousOn_const.mul ((continuous_apply j).comp_continuousOn hhom_c)
    have hF0 : F 0 = Φ i := by simp [F, Real.zero_rpow hβ.ne', mittagLeffler_zero hβ]
    have hF_vol : ∀ s : ℝ, 0 < s → F s = Φ i + rlInt β G s := fun s hs => by
      simpa [F, G, matKernel, Real.Gamma_one] using rlInt_Z_matKernel_mulVec hβ one_pos hs Z Φ i
    by_cases hβeq : β = 1
    · subst hβeq
      simp only [caputoDeriv, ite_true]
      have hG_ev : ∀ᶠ s in nhds t, F s = Φ i + ∫ r in (0 : ℝ)..s, G r := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        rw [hF_vol s hs, rlInt, if_neg one_ne_zero]; simp [Complex.Gamma_one]
      have hder_int : HasDerivAt (fun s : ℝ => Φ i + ∫ r in (0 : ℝ)..s, G r) (G t) t := by
        have h1 : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, G r) (G t) t :=
          intervalIntegral.integral_hasDerivAt_right
            ((hG_c.mono (fun r hr => hr.1)).intervalIntegrable_of_Icc ht.le)
            ⟨Set.Ioi 0, Ioi_mem_nhds ht, (hG_c.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
            (hG_c.continuousAt (Ici_mem_nhds ht))
        simpa using h1.const_add (Φ i)
      exact (hder_int.congr_of_eventuallyEq hG_ev).deriv
    · have hβlt : β < 1 := lt_of_le_of_ne hβ₁ hβeq
      have h1β : 0 < 1 - β := sub_pos.mpr hβlt
      simp only [caputoDeriv, if_neg hβeq]
      have hG_ev : ∀ᶠ s in nhds t, rlInt (1 - β) (fun τ => F τ - F 0) s = ∫ r in (0 : ℝ)..s, G r := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        have hcongr : rlInt (1 - β) (fun τ => F τ - F 0) s = rlInt (1 - β) (rlInt β G) s := by
          rw [rlInt, if_neg h1β.ne', rlInt, if_neg h1β.ne']; congr 1
          rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
            rw [hF_vol τ hτ.1, hF0]; ring
        rw [hcongr, rlInt_semigroup h1β hβ hs (hG_c.mono (fun r hr => hr.1)),
          show 1 - β + β = (1 : ℝ) by ring, rlInt, if_neg one_ne_zero]
        simp [Complex.Gamma_one]
      have hder_int : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, G r) (G t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hG_c.mono (fun r hr => hr.1)).intervalIntegrable_of_Icc ht.le)
          ⟨Set.Ioi 0, Ioi_mem_nhds ht, (hG_c.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
          (hG_c.continuousAt (Ici_mem_nhds ht))
      exact (hder_int.congr_of_eventuallyEq hG_ev).deriv
  have hv_vol : ∀ t : ℝ, 0 < t → ∀ i : Fin m,
      ((matKernel β β Z t).mulVec Φ i + ∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (h τ) i) =
        ((t ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * Φ i +
          rlInt β (fun τ => Z.mulVec ((matKernel β β Z τ).mulVec Φ +
            fun r => ∫ σ in (0 : ℝ)..τ, (matKernel β β Z (τ - σ)).mulVec (h σ) r) i + h τ i) t := by
    intro t ht i
    have hhom_v := rlInt_Z_matKernel_mulVec hβ hβ ht Z Φ i
    have hpart_v := hinhom_vol t ht i
    obtain ⟨C, hC_nn, hC⟩ := matKernel_norm_le (T := t) hβ hβ hM_nn Z hM
    let WΦ : ℝ := ∑ j : Fin m, ‖Φ j‖
    have hf1_c : ContinuousOn (fun τ : ℝ => Z.mulVec ((matKernel β β Z τ).mulVec Φ) i) (Set.Ioc 0 t) := by
      change ContinuousOn (fun τ : ℝ => ∑ j : Fin m, Z i j * ∑ l : Fin m, matKernel β β Z τ j l * Φ l) (Set.Ioc 0 t)
      exact continuousOn_finset_sum Finset.univ fun j _ => continuousOn_const.mul
        (continuousOn_finset_sum Finset.univ fun l _ => ((matKernel_continuousOn hβ hβ Z j l).mono Set.Ioc_subset_Ioi_self).mul continuousOn_const)
    have hf1_b : ∀ τ ∈ Set.Ioc (0 : ℝ) t, ‖Z.mulVec ((matKernel β β Z τ).mulVec Φ) i‖ ≤ (M * C * WΦ) * τ ^ (β - 1) := fun τ hτ => by
      have hmv : ∀ j : Fin m, ‖(matKernel β β Z τ).mulVec Φ j‖ ≤ C * WΦ * τ ^ (β - 1) := fun j => by
        calc ‖∑ l : Fin m, matKernel β β Z τ j l * Φ l‖
            ≤ ∑ l : Fin m, ‖matKernel β β Z τ j l‖ * ‖Φ l‖ := by
              simpa [norm_mul] using norm_sum_le Finset.univ (fun l => matKernel β β Z τ j l * Φ l)
          _ ≤ ∑ l : Fin m, (C * τ ^ (β - 1)) * ‖Φ l‖ :=
              Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hC τ hτ j l) (norm_nonneg _)
          _ = C * WΦ * τ ^ (β - 1) := by rw [← Finset.mul_sum]; ring
      calc ‖∑ j : Fin m, Z i j * (matKernel β β Z τ).mulVec Φ j‖
          ≤ ∑ j : Fin m, ‖Z i j‖ * ‖(matKernel β β Z τ).mulVec Φ j‖ := by
            simpa [norm_mul] using norm_sum_le Finset.univ (fun j => Z i j * (matKernel β β Z τ).mulVec Φ j)
        _ ≤ ∑ j : Fin m, ‖Z i j‖ * (C * WΦ * τ ^ (β - 1)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmv j) (norm_nonneg _)
        _ = (∑ j : Fin m, ‖Z i j‖) * (C * WΦ * τ ^ (β - 1)) := (Finset.sum_mul ..).symm
        _ ≤ M * (C * WΦ * τ ^ (β - 1)) := mul_le_mul_of_nonneg_right (hM i) (mul_nonneg (mul_nonneg hC_nn (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (Real.rpow_nonneg hτ.1.le _))
        _ = M * C * WΦ * τ ^ (β - 1) := by ring
    let f2 : ℝ → ℂ := fun τ => Z.mulVec (fun r => ∫ σ in (0 : ℝ)..τ, (matKernel β β Z (τ - σ)).mulVec (h σ) r) i + h τ i
    have hf2_c : ContinuousOn f2 (Set.Icc 0 t) :=
      (continuousOn_finset_sum Finset.univ fun j _ => continuousOn_const.mul ((continuous_apply j).comp_continuousOn (hpart_c.mono fun s (hs : s ∈ Set.Icc 0 t) => hs.1))).add
        ((continuous_apply i).comp_continuousOn (hh.mono fun s hs => hs.1))
    obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2_c
    have h1_int := intervalIntegrable_rpow_mul_of_bound hβ hβ ht hf1_c hf1_b
    have h2_int := intervalIntegrable_rpow_mul_of_bound hβ one_pos ht (hf2_c.mono Set.Ioc_subset_Icc_self) (M := B2) (fun τ hτ => by simpa using hB2 τ ⟨hτ.1.le, hτ.2⟩)
    rw [hhom_v, hpart_v, add_assoc, ← rlInt_add_fun hβ ht h1_int h2_int]
    congr 1
    rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne']; congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ => by
      simp only [f2, Matrix.mulVec_add, Pi.add_apply]; ring
  have hrl_init : β < 1 →
      (∀ t : ℝ, 0 < t → ∀ i : Fin m,
        rlInt (1 - β) (fun s => (matKernel β β Z s).mulVec Φ i) t =
          (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ i) ∧
      (∀ i : Fin m,
        Filter.Tendsto (fun t : ℝ => rlInt (1 - β) (fun s => (matKernel β β Z s).mulVec Φ i) t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Φ i))) := fun hβlt => by
    have h1 : ∀ t : ℝ, 0 < t → ∀ i : Fin m,
        rlInt (1 - β) (fun s => (matKernel β β Z s).mulVec Φ i) t =
          (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ i := fun t ht i => by
      have := rlInt_matKernel_mulVec (sub_pos.mpr hβlt) hβ hβ ht Z Φ i
      rw [show β + (1 - β) = (1 : ℝ) by ring] at this
      simpa [matKernel] using this
    refine ⟨h1, fun i => ?_⟩
    have htend : Filter.Tendsto (fun t : ℝ => (mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φ i)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Φ i)) := by
      have hc0 := ((continuous_apply i).comp_continuousOn hhom_c) 0 (by simp : (0 : ℝ) ∈ Set.Ici 0)
      have h0v : (mittagLeffler β 1 ((((0 : ℝ) ^ β : ℝ) : ℂ) • Z)).mulVec Φ i = Φ i := by
        simp [Real.zero_rpow hβ.ne', mittagLeffler_zero hβ]
      rw [← h0v]
      exact (hc0.mono Set.Ioi_subset_Ici_self).tendsto
    exact htend.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (h1 t ht i).symm)
  exact ⟨hu_c, hu_0, hu_vol, hu_uniq, hcap_hom, hv_vol, hrl_init⟩

-- =====================================================================
-- Section 6: Incommensurate m = 2 lower-triangular systems & main
-- =====================================================================

private lemma mlFun_vol_inhom_eq {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (μ Φ : ℂ) (g : ℝ → ℂ) (hg : ContinuousOn g (Set.Ici 0)) :
    let u : ℝ → ℂ := fun t => mlFun β 1 μ t * Φ + volConv (mlFun β β μ) g t
    ContinuousOn u (Set.Ici 0) ∧ u 0 = Φ ∧
    (∀ t : ℝ, 0 < t → u t = Φ + rlInt β (fun τ => μ * u τ + g τ) t) := by
  let Z : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => μ
  let Φv : Fin 1 → ℂ := fun _ => Φ
  let hv : ℝ → Fin 1 → ℂ := fun t _ => g t
  have hZpow : ∀ n : ℕ, (Z ^ n) 0 0 = μ ^ n := fun n => by
    induction n with
    | zero => simp [Z]
    | succ n ih => simp [pow_succ, Matrix.mul_apply, ih, Z]
  have hml : ∀ ν t : ℝ, 0 < ν → 0 < t → matKernel β ν Z t 0 0 = mlFun β ν μ t := fun ν t hν ht => by
    rw [matKernel_entry_eq_tsum hβ hν ht, mlFun_eq_tsum hβ hν ht]
    exact tsum_congr fun n => by rw [hZpow n]
  have hml1 : ∀ t : ℝ, 0 ≤ t → mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z) 0 0 = mlFun β 1 μ t := fun t ht => by
    by_cases ht0 : t = 0
    · subst ht0; simp [Real.zero_rpow hβ.ne', mittagLeffler_zero hβ, mlFun_zero_one hβ]
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have := hml 1 t one_pos htp
    simpa [matKernel] using this
  have hh_c : ContinuousOn hv (Set.Ici 0) := continuousOn_pi.mpr fun _ => hg
  obtain ⟨hu_c, hu_0, hu_vol, _, _, _, _⟩ := commensurate_system hβ hβ₁ Z Φv hv hh_c
  have heq : ∀ t : ℝ, 0 ≤ t →
      ((mittagLeffler β 1 (((t ^ β : ℝ) : ℂ) • Z)).mulVec Φv 0 +
        ∫ τ in (0 : ℝ)..t, (matKernel β β Z (t - τ)).mulVec (hv τ) 0) =
      mlFun β 1 μ t * Φ + volConv (mlFun β β μ) g t := fun t ht => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Φv, hv, hml1 t ht]
    congr 1
    by_cases ht0 : t = 0
    · subst ht0; simp [volConv]
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [volConv_comm, volConv, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ => by
      rw [hml β (t - τ) hβ (sub_pos.mpr hτ.2)]; ring
  refine ⟨((continuous_apply 0).comp_continuousOn hu_c).congr (fun t ht => (heq t ht).symm), ?_, ?_⟩
  · have := congr_fun hu_0 0; dsimp only; rw [← heq 0 le_rfl]; exact this
  · intro t ht
    have hv0 := hu_vol t ht 0
    dsimp only; rw [← heq t ht.le]
    simpa [Z, hv, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using
      hv0.trans (by
        congr 1
        rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne']; congr 1
        rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
          dsimp only; rw [← heq τ hτ.1.le]; simp [Z, hv, Matrix.mulVec, dotProduct, Fin.sum_univ_one])

private lemma mlFun_rl_inhom_eq {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (μ Ψ : ℂ) (h : ℝ → ℂ) (hh : ContinuousOn h (Set.Ici 0)) :
    ∀ t : ℝ, 0 < t →
      let v : ℝ → ℂ := fun s => mlFun β β μ s * Ψ + volConv (mlFun β β μ) h s
      v t = ((t ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * Ψ +
        rlInt β (fun τ => μ * v τ + h τ) t := by
  let Z : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => μ
  let Ψv : Fin 1 → ℂ := fun _ => Ψ
  let hv : ℝ → Fin 1 → ℂ := fun t _ => h t
  have hZpow : ∀ n : ℕ, (Z ^ n) 0 0 = μ ^ n := fun n => by
    induction n with
    | zero => simp [Z]
    | succ n ih => simp [pow_succ, Matrix.mul_apply, ih, Z]
  have hml : ∀ t : ℝ, 0 < t → matKernel β β Z t 0 0 = mlFun β β μ t := fun t ht => by
    rw [matKernel_entry_eq_tsum hβ hβ ht, mlFun_eq_tsum hβ hβ ht]
    exact tsum_congr fun n => by rw [hZpow n]
  have hh_c : ContinuousOn hv (Set.Ici 0) := continuousOn_pi.mpr fun _ => hh
  obtain ⟨_, _, _, _, _, hv_vol, _⟩ := commensurate_system hβ hβ₁ Z Ψv hv hh_c
  intro t ht
  have heq : ∀ s : ℝ, 0 < s →
      ((matKernel β β Z s).mulVec Ψv 0 +
        ∫ τ in (0 : ℝ)..s, (matKernel β β Z (s - τ)).mulVec (hv τ) 0) =
      mlFun β β μ s * Ψ + volConv (mlFun β β μ) h s := fun s hs => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Ψv, hv, hml s hs]
    congr 1
    rw [volConv_comm, volConv, intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ => by
      rw [hml (s - τ) (sub_pos.mpr hτ.2)]; ring
  have hvt := hv_vol t ht 0
  dsimp only; rw [← heq t ht]
  refine hvt.trans ?_
  congr 1
  rw [rlInt, if_neg hβ.ne', rlInt, if_neg hβ.ne']; congr 1
  rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
    rw [← heq τ hτ.1]; simp [Z, hv, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

private lemma volterra_scalar_unique {β : ℝ} (hβ : 0 < β) (μ : ℂ) (d : ℝ → ℂ)
    (hd_c : ContinuousOn d (Set.Ici 0))
    (hd_eq : ∀ t : ℝ, 0 < t → d t = rlInt β (fun τ => μ * d τ) t) :
    ∀ t : ℝ, 0 ≤ t → d t = 0 := fun t ht => by
  let Z : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => μ
  have := volterra_matrix_unique hβ Z (fun s _ => d s) (continuousOn_pi.mpr fun _ => hd_c)
    (fun s hs i => by fin_cases i; simpa [Z, Matrix.mulVec, dotProduct] using hd_eq s hs) t ht
  exact congr_fun this 0

private lemma volConv_rpow_cont_bound {f g : ℝ → ℂ} {α β T Mf Mg : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    (hf_c : ContinuousOn f (Set.Ioc 0 T)) (hg_c : ContinuousOn g (Set.Ioc 0 T))
    (hMf : ∀ τ ∈ Set.Ioc 0 T, ‖f τ‖ ≤ Mf * τ ^ (α - 1))
    (hMg : ∀ τ ∈ Set.Ioc 0 T, ‖g τ‖ ≤ Mg * τ ^ (β - 1)) :
    ContinuousOn (volConv f g) (Set.Ioc 0 T) ∧
      ∀ t ∈ Set.Ioc 0 T, ‖volConv f g t‖ ≤
        (Mf * Mg * (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β))) * t ^ (α + β - 1) := by
  have hMf_nn : 0 ≤ Mf := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hMf T ⟨hT, le_rfl⟩)) (Real.rpow_pos_of_pos hT _)
  have hMg_nn : 0 ≤ Mg := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hMg T ⟨hT, le_rfl⟩)) (Real.rpow_pos_of_pos hT _)
  have hbd : ∀ t ∈ Set.Ioc (0 : ℝ) T, ‖volConv f g t‖ ≤
      (Mf * Mg * (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β))) * t ^ (α + β - 1) := fun t ht => by
    unfold volConv
    rw [intervalIntegral.integral_of_le ht.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc ‖∫ τ in Set.Ioo 0 t, f τ * g (t - τ)‖
        ≤ ∫ τ in Set.Ioo 0 t, (Mf * Mg) * (τ ^ (α - 1) * (t - τ) ^ (β - 1)) :=
          MeasureTheory.norm_integral_le_of_norm_le ((integrable_rpow_prod_Ioo hα hβ ht.1).const_mul (Mf * Mg)) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
            rw [norm_mul]
            calc ‖f τ‖ * ‖g (t - τ)‖ ≤ (Mf * τ ^ (α - 1)) * (Mg * (t - τ) ^ (β - 1)) :=
                  mul_le_mul (hMf τ ⟨hτ.1, hτ.2.le.trans ht.2⟩)
                    (hMg (t - τ) ⟨sub_pos.mpr hτ.2, by linarith [hτ.1, ht.2]⟩)
                    (norm_nonneg _) (mul_nonneg hMf_nn (Real.rpow_nonneg hτ.1.le _))
              _ = Mf * Mg * (τ ^ (α - 1) * (t - τ) ^ (β - 1)) := by ring)
      _ = Mf * Mg * (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * t ^ (α + β - 1)) := by
          rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le, real_beta_integral_eq hα hβ ht.1]
      _ = _ := by ring
  refine ⟨?_, hbd⟩
  intro t0 ht0
  set δ : ℝ := t0 / 2 with hδ_def
  have hδ_pos : 0 < δ := by linarith [ht0.1]
  let f_shift : ℝ → ℂ := fun r => f (r + δ)
  have hf_shift_c : ContinuousOn f_shift (Set.Icc 0 (T - δ)) :=
    hf_c.comp (continuous_id.add continuous_const).continuousOn fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcont_sub : ContinuousOn (volConv f g) (Set.Icc (3 * t0 / 4) T) := by
    let p1 : ℝ → ℂ := fun t => ∫ τ in (0 : ℝ)..δ, f τ * g (t - τ)
    let p2 : ℝ → ℂ := fun t => volConv g f_shift (t - δ)
    have hp1_c : ContinuousOn p1 (Set.Icc (3 * t0 / 4) T) := by
      have hp1_eq : p1 = fun t => ∫ τ in Set.Ioc (0 : ℝ) δ, f τ * g (t - τ) :=
        funext fun t => intervalIntegral.integral_of_le hδ_pos.le
      rw [hp1_eq]
      obtain ⟨Mg_s, hMg_s⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hg_c.mono (Set.Icc_subset_Ioc_left (by linarith [ht0.1] : (0 : ℝ) < t0 / 4)))
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun τ : ℝ => (Mf * Mg_s) * τ ^ (α - 1)) ?_ ?_ ?_ ?_
      · intro t ht
        exact ((hf_c.mono (Set.Ioc_subset_Ioc_right (by linarith [ht0.2]))).mul
          (hg_c.comp (continuous_const.sub continuous_id).continuousOn fun τ (hτ : τ ∈ Set.Ioc 0 δ) => by
            simp only [Pi.sub_apply, id_eq]; exact ⟨by linarith [ht.1, hτ.2, hδ_def, ht0.1], by linarith [ht.2, hτ.1]⟩)).aestronglyMeasurable measurableSet_Ioc
      · intro t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        rw [norm_mul]
        calc ‖f τ‖ * ‖g (t - τ)‖ ≤ (Mf * τ ^ (α - 1)) * Mg_s :=
              mul_le_mul (hMf τ ⟨hτ.1, hτ.2.trans (by linarith [ht0.2])⟩)
                (hMg_s (t - τ) ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩)
                (norm_nonneg _) (mul_nonneg hMf_nn (Real.rpow_nonneg hτ.1.le _))
          _ = Mf * Mg_s * τ ^ (α - 1) := by ring
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (by linarith : -1 < α - 1)).const_mul (Mf * Mg_s))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        intro t ht
        exact (continuousAt_const.mul
          ((hg_c.continuousAt (Ioc_mem_nhds (by linarith [ht.1, hτ.2])
            (by linarith [ht.2, hτ.1]))).comp (f := fun s : ℝ => s - τ) (continuousAt_id.sub continuousAt_const))
          ).continuousWithinAt
    have hp2_c : ContinuousOn p2 (Set.Icc (3 * t0 / 4) T) :=
      (volConv_continuousOn hβ (by linarith [ht0.2] : 0 < T - δ)
        (hg_c.mono (Set.Ioc_subset_Ioc_right (by linarith))) hf_shift_c
        (fun τ hτ => hMg τ ⟨hτ.1, hτ.2.trans (by linarith)⟩)).comp
        (continuous_id.sub continuous_const).continuousOn fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq_on : ∀ t ∈ Set.Icc (3 * t0 / 4) T, volConv f g t = p1 t + p2 t := fun t ht => by
      unfold volConv p1 p2
      have h1 : IntervalIntegrable (fun τ : ℝ => f τ * g (t - τ)) volume 0 δ := by
        obtain ⟨Mg_s, hMg_s⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hg_c.mono (Set.Icc_subset_Ioc_left (by linarith [ht0.1] : (0 : ℝ) < t0 / 4)))
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le]
        refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (by linarith : -1 < α - 1)).const_mul (Mf * Mg_s))).mono' ?_ ?_
        · exact ((hf_c.mono (Set.Ioc_subset_Ioc_right (by linarith [ht0.2]))).mul
            (hg_c.comp (continuous_const.sub continuous_id).continuousOn fun τ (hτ : τ ∈ Set.Ioc 0 δ) => by
              simp only [Pi.sub_apply, id_eq]; exact ⟨by linarith [ht.1, hτ.2, hδ_def, ht0.1], by linarith [ht.2, hτ.1]⟩)).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          rw [norm_mul]
          calc ‖f τ‖ * ‖g (t - τ)‖ ≤ (Mf * τ ^ (α - 1)) * Mg_s :=
                mul_le_mul (hMf τ ⟨hτ.1, hτ.2.trans (by linarith [ht0.2])⟩)
                  (hMg_s (t - τ) ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩)
                  (norm_nonneg _) (mul_nonneg hMf_nn (Real.rpow_nonneg hτ.1.le _))
            _ = Mf * Mg_s * τ ^ (α - 1) := by ring
      have h2 : IntervalIntegrable (fun τ : ℝ => f τ * g (t - τ)) volume δ t := by
        obtain ⟨Mf_s, hMf_s⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hf_c.mono (Set.Icc_subset_Ioc_left hδ_pos))
        have hMf_s_nn : 0 ≤ Mf_s := (norm_nonneg (f δ)).trans (hMf_s δ ⟨le_rfl, by linarith [ht0.2, hδ_def]⟩)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.1]),
          ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
        have hker : MeasureTheory.IntegrableOn (fun τ : ℝ => Mf_s * Mg * (t - τ) ^ (β - 1)) (Set.Ioo δ t) := by
          have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.1] : 0 ≤ t - δ)).mp
            (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - δ) (by linarith : -1 < β - 1))).integrable_indicator measurableSet_Ioc
          exact MeasureTheory.IntegrableOn.congr_fun (((this.comp_sub_left t).integrableOn (s := Set.Ioo δ t)).const_mul (Mf_s * Mg))
            (fun τ hτ => by rw [Set.indicator_of_mem (show t - τ ∈ Set.Ioc 0 (t - δ) from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)]) measurableSet_Ioo
        refine hker.mono' ?_ ?_
        · exact ((hf_c.mono (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc hδ_pos.le ht.2))).mul
            (hg_c.comp (continuous_const.sub continuous_id).continuousOn fun τ (hτ : τ ∈ Set.Ioo δ t) => by
              simp only [Pi.sub_apply, id_eq]; exact ⟨sub_pos.mpr hτ.2, by linarith [hτ.1, ht.2, hδ_pos, ht0.1]⟩)).aestronglyMeasurable measurableSet_Ioo
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [norm_mul]
          calc ‖f τ‖ * ‖g (t - τ)‖ ≤ Mf_s * (Mg * (t - τ) ^ (β - 1)) :=
                mul_le_mul (hMf_s τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)
                  (hMg (t - τ) ⟨sub_pos.mpr hτ.2, by linarith [hτ.1, ht.2]⟩)
                  (norm_nonneg _) hMf_s_nn
            _ = Mf_s * Mg * (t - τ) ^ (β - 1) := by ring
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      congr 1
      rw [volConv_comm, volConv]
      have hsh := intervalIntegral.integral_comp_add_left (fun τ : ℝ => f τ * g (t - τ)) δ (a := 0) (b := t - δ)
      simp only [add_zero, add_sub_cancel] at hsh
      rw [← hsh]
      exact intervalIntegral.integral_congr fun u _ => by simp only [f_shift]; ring_nf
    exact (hp1_c.add hp2_c).congr heq_on
  by_cases htT : t0 = T
  · subst htT
    have hnh : Set.Icc (3 * t0 / 4) t0 ∈ nhdsWithin t0 (Set.Ioc 0 t0) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Ioi (3 * t0 / 4), Ioi_mem_nhds (by linarith),
        fun x ⟨hx1, hx2⟩ => ⟨hx1.le, hx2.2⟩⟩
    exact (hcont_sub t0 ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin hnh
  · have ht_lt : t0 < T := lt_of_le_of_ne ht0.2 htT
    exact (hcont_sub.continuousAt (Icc_mem_nhds (by linarith) ht_lt)).continuousWithinAt

private lemma thm_m21 {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁_le : β₁ ≤ 1)
    (hβ₂ : 0 < β₂) (hβ₂_le : β₂ ≤ 1)
    (f₁₁ f₂₁ f₂₂ Φ₁ Φ₂ : ℂ) (g₁ g₂ : ℝ → ℂ)
    (hg₁ : ContinuousOn g₁ (Set.Ici 0)) (hg₂ : ContinuousOn g₂ (Set.Ici 0)) :
    let S₁₁ := mlFun β₁ 1 f₁₁
    let S₂₂ := mlFun β₂ 1 f₂₂
    let s₁₁ := mlFun β₁ β₁ f₁₁
    let s₂₂ := mlFun β₂ β₂ f₂₂
    let S₂₁ := fun t => f₂₁ * volConv S₁₁ s₂₂ t
    let s₂₁ := fun t => f₂₁ * volConv s₁₁ s₂₂ t
    let u₁ := fun t => S₁₁ t * Φ₁ + volConv s₁₁ g₁ t
    let u₂ := fun t => S₂₁ t * Φ₁ + S₂₂ t * Φ₂ + volConv s₂₁ g₁ t + volConv s₂₂ g₂ t
    ContinuousOn u₁ (Set.Ici 0) ∧ ContinuousOn u₂ (Set.Ici 0) ∧
    u₁ 0 = Φ₁ ∧ u₂ 0 = Φ₂ ∧
    (∀ t : ℝ, 0 < t →
      u₁ t = Φ₁ + rlInt β₁ (fun τ => f₁₁ * u₁ τ + g₁ τ) t ∧
      u₂ t = Φ₂ + rlInt β₂ (fun τ => f₂₁ * u₁ τ + f₂₂ * u₂ τ + g₂ τ) t) ∧
    (∀ w₁ w₂ : ℝ → ℂ, ContinuousOn w₁ (Set.Ici 0) → ContinuousOn w₂ (Set.Ici 0) →
      (∀ t : ℝ, 0 < t →
        w₁ t = Φ₁ + rlInt β₁ (fun τ => f₁₁ * w₁ τ + g₁ τ) t ∧
        w₂ t = Φ₂ + rlInt β₂ (fun τ => f₂₁ * w₁ τ + f₂₂ * w₂ τ + g₂ τ) t) →
      ∀ t : ℝ, 0 ≤ t → w₁ t = u₁ t ∧ w₂ t = u₂ t) := by
  intro S₁₁ S₂₂ s₁₁ s₂₂ S₂₁ s₂₁ u₁ u₂
  obtain ⟨hu₁_c, hu₁_0, hu₁_vol⟩ := mlFun_vol_inhom_eq hβ₁ hβ₁_le f₁₁ Φ₁ g₁ hg₁
  let g₂_eff : ℝ → ℂ := fun τ => f₂₁ * u₁ τ + g₂ τ
  have hg₂_eff_c : ContinuousOn g₂_eff (Set.Ici 0) := (continuousOn_const.mul hu₁_c).add hg₂
  obtain ⟨hu₂'_c, hu₂'_0, hu₂'_vol⟩ := mlFun_vol_inhom_eq hβ₂ hβ₂_le f₂₂ Φ₂ g₂_eff hg₂_eff_c
  have hu₂_eq : ∀ t : ℝ, 0 ≤ t → u₂ t = S₂₂ t * Φ₂ + volConv s₂₂ g₂_eff t := fun t ht => by
    by_cases ht0 : t = 0
    · subst ht0; simp [u₂, S₂₁, volConv]
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have h1_eq : S₂₁ t * Φ₁ = volConv s₂₂ (fun τ => f₂₁ * (S₁₁ τ * Φ₁)) t := by
      simp only [S₂₁]
      rw [volConv_comm S₁₁ s₂₂ t]
      unfold volConv; rw [mul_assoc, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    obtain ⟨Mg₁, hMg₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg₁.mono fun s hs => hs.1)
    have h2_eq : volConv s₂₁ g₁ t = volConv s₂₂ (fun τ => f₂₁ * volConv s₁₁ g₁ τ) t := by
      have hassoc := volConv_assoc (f := s₂₂) (g := s₁₁) (h := g₁) hβ₂ hβ₁ one_pos htp
        (mlFun_continuousOn hβ₂ hβ₂) (mlFun_continuousOn hβ₁ hβ₁) (hg₁.mono fun s hs => hs.1.le)
        (fun τ hτ => mlFun_norm_le hβ₂ hβ₂ hτ) (fun τ hτ => mlFun_norm_le hβ₁ hβ₁ hτ)
        (fun τ hτ => by simpa using hMg₁ τ ⟨hτ.1.le, hτ.2⟩)
      have hsub : volConv s₂₁ g₁ t = f₂₁ * volConv (volConv s₂₂ s₁₁) g₁ t := by
        unfold s₂₁ volConv; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun τ _ => by dsimp only; rw [show (∫ τ_1 in (0 : ℝ)..τ, s₁₁ τ_1 * s₂₂ (τ - τ_1)) = volConv s₁₁ s₂₂ τ from rfl, volConv_comm s₁₁ s₂₂ τ]; unfold volConv; ring
      rw [hsub, hassoc]; unfold volConv; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    let C1 := ∑' n : ℕ, (t ^ β₁ * ‖f₁₁‖) ^ n / Real.Gamma ((n : ℝ) * β₁ + 1)
    let C2 := ∑' n : ℕ, (t ^ β₂ * ‖f₂₂‖) ^ n / Real.Gamma ((n : ℝ) * β₂ + β₂)
    have hC1_nn : 0 ≤ C1 := tsum_nonneg fun n => by
      have := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) * β₁ + 1); positivity
    have hC2_nn : 0 ≤ C2 := tsum_nonneg fun n => by
      have := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) * β₂ + β₂); positivity
    have ha_int : IntervalIntegrable (fun τ : ℝ => s₂₂ τ * (f₂₁ * (S₁₁ (t - τ) * Φ₁))) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo hβ₂ one_pos htp).const_mul (C2 * (‖f₂₁‖ * C1 * ‖Φ₁‖))).mono' ?_ ?_
      · exact (((mlFun_continuousOn hβ₂ hβ₂ (T := t)).mono Set.Ioo_subset_Ioc_self).mul
          (continuousOn_const.mul (((mlFun_continuousOn hβ₁ one_pos (T := t)).comp (continuous_const.sub continuous_id).continuousOn
            fun τ hτ => ⟨sub_pos.mpr hτ.2, sub_le_self t hτ.1.le⟩).mul continuousOn_const))).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_mul, norm_mul, norm_mul]
        simp only [sub_self, Real.rpow_zero, mul_one]
        have h1b : ‖S₁₁ (t - τ)‖ ≤ C1 := by simpa [C1, S₁₁] using mlFun_norm_le (μ := f₁₁) hβ₁ one_pos ⟨sub_pos.mpr hτ.2, sub_le_self t hτ.1.le⟩
        calc ‖s₂₂ τ‖ * (‖f₂₁‖ * (‖S₁₁ (t - τ)‖ * ‖Φ₁‖))
            ≤ (C2 * τ ^ (β₂ - 1)) * (‖f₂₁‖ * (C1 * ‖Φ₁‖)) :=
              mul_le_mul (mlFun_norm_le (μ := f₂₂) hβ₂ hβ₂ ⟨hτ.1, hτ.2.le⟩) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1b (norm_nonneg Φ₁)) (norm_nonneg f₂₁))
                (by positivity) (mul_nonneg hC2_nn (Real.rpow_nonneg hτ.1.le _))
          _ = C2 * (‖f₂₁‖ * C1 * ‖Φ₁‖) * τ ^ (β₂ - 1) := by ring
    have hb_int : IntervalIntegrable (fun τ : ℝ => s₂₂ τ * (f₂₁ * volConv s₁₁ g₁ (t - τ))) volume 0 t := by
      have hvc_c : ContinuousOn (fun r => volConv s₁₁ g₁ r) (Set.Icc 0 t) :=
        volConv_continuousOn hβ₁ htp (mlFun_continuousOn hβ₁ hβ₁) (hg₁.mono fun s hs => hs.1)
          (fun τ hτ => mlFun_norm_le hβ₁ hβ₁ hτ)
      obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc_c
      have hBv_nn : 0 ≤ Bv := (norm_nonneg (volConv s₁₁ g₁ 0)).trans (hBv 0 ⟨le_rfl, ht⟩)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo hβ₂ one_pos htp).const_mul (C2 * (‖f₂₁‖ * Bv))).mono' ?_ ?_
      · exact (((mlFun_continuousOn hβ₂ hβ₂ (T := t)).mono Set.Ioo_subset_Ioc_self).mul
          (continuousOn_const.mul (hvc_c.comp (continuous_const.sub continuous_id).continuousOn
            fun τ hτ => ⟨sub_nonneg.mpr hτ.2.le, sub_le_self t hτ.1.le⟩))).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_mul, norm_mul]; simp only [sub_self, Real.rpow_zero, mul_one]
        calc ‖s₂₂ τ‖ * (‖f₂₁‖ * ‖volConv s₁₁ g₁ (t - τ)‖)
            ≤ (C2 * τ ^ (β₂ - 1)) * (‖f₂₁‖ * Bv) :=
              mul_le_mul (mlFun_norm_le (μ := f₂₂) hβ₂ hβ₂ ⟨hτ.1, hτ.2.le⟩)
                (mul_le_mul_of_nonneg_left (hBv (t - τ) ⟨sub_nonneg.mpr hτ.2.le, sub_le_self t hτ.1.le⟩) (norm_nonneg f₂₁))
                (by positivity) (mul_nonneg hC2_nn (Real.rpow_nonneg hτ.1.le _))
          _ = C2 * (‖f₂₁‖ * Bv) * τ ^ (β₂ - 1) := by ring
    have hc_int : IntervalIntegrable (fun τ : ℝ => s₂₂ τ * g₂ (t - τ)) volume 0 t := by
      obtain ⟨Mg₂, hMg₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg₂.mono fun s hs => hs.1)
      have hMg₂_nn : 0 ≤ Mg₂ := (norm_nonneg (g₂ 0)).trans (hMg₂ 0 ⟨le_rfl, ht⟩)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo hβ₂ one_pos htp).const_mul (C2 * Mg₂)).mono' ?_ ?_
      · exact (((mlFun_continuousOn hβ₂ hβ₂ (T := t)).mono Set.Ioo_subset_Ioc_self).mul
          ((hg₂.mono fun s (hs : s ∈ Set.Icc 0 t) => hs.1).comp (continuous_const.sub continuous_id).continuousOn
            fun τ hτ => ⟨sub_nonneg.mpr hτ.2.le, sub_le_self t hτ.1.le⟩)).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_mul]; simp only [sub_self, Real.rpow_zero, mul_one]
        calc ‖s₂₂ τ‖ * ‖g₂ (t - τ)‖ ≤ (C2 * τ ^ (β₂ - 1)) * Mg₂ :=
              mul_le_mul (mlFun_norm_le (μ := f₂₂) hβ₂ hβ₂ ⟨hτ.1, hτ.2.le⟩)
                (hMg₂ (t - τ) ⟨sub_nonneg.mpr hτ.2.le, sub_le_self t hτ.1.le⟩)
                (norm_nonneg _) (mul_nonneg hC2_nn (Real.rpow_nonneg hτ.1.le _))
          _ = C2 * Mg₂ * τ ^ (β₂ - 1) := by ring
    change S₂₁ t * Φ₁ + S₂₂ t * Φ₂ + volConv s₂₁ g₁ t + volConv s₂₂ g₂ t = _
    rw [h1_eq, h2_eq]
    have hcombine : volConv s₂₂ (fun τ => f₂₁ * (S₁₁ τ * Φ₁)) t +
        volConv s₂₂ (fun τ => f₂₁ * volConv s₁₁ g₁ τ) t + volConv s₂₂ g₂ t =
        volConv s₂₂ g₂_eff t := by
      unfold volConv; dsimp only
      change (∫ τ in (0 : ℝ)..t, s₂₂ τ * (f₂₁ * (S₁₁ (t - τ) * Φ₁))) +
        (∫ τ in (0 : ℝ)..t, s₂₂ τ * (f₂₁ * volConv s₁₁ g₁ (t - τ))) +
        (∫ τ in (0 : ℝ)..t, s₂₂ τ * g₂ (t - τ)) = _
      rw [← intervalIntegral.integral_add ha_int hb_int,
        ← intervalIntegral.integral_add (ha_int.add hb_int) hc_int]
      exact intervalIntegral.integral_congr fun τ _ => by simp only [g₂_eff, u₁]; ring
    rw [← hcombine]; ring
  have hu₂_c : ContinuousOn u₂ (Set.Ici 0) := hu₂'_c.congr (fun t ht => hu₂_eq t ht)
  have hu₂_0 : u₂ 0 = Φ₂ := (hu₂_eq 0 le_rfl).trans hu₂'_0
  have hu₂_vol : ∀ t : ℝ, 0 < t → u₂ t = Φ₂ + rlInt β₂ (fun τ => f₂₁ * u₁ τ + f₂₂ * u₂ τ + g₂ τ) t := fun t ht => by
    rw [hu₂_eq t ht.le]; dsimp only at hu₂'_vol; rw [hu₂'_vol t ht]
    congr 1
    rw [rlInt, if_neg hβ₂.ne', rlInt, if_neg hβ₂.ne']; congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
      rw [hu₂_eq τ hτ.1.le]; simp only [g₂_eff]; ring
  refine ⟨hu₁_c, hu₂_c, hu₁_0, hu₂_0, fun t ht => ⟨hu₁_vol t ht, hu₂_vol t ht⟩, ?_⟩
  intro w₁ w₂ hw₁ hw₂ hw_eq t ht
  have hw₁_eq : ∀ s : ℝ, 0 ≤ s → w₁ s = u₁ s := fun s hs => by
    have hd_eq : ∀ r : ℝ, 0 < r → (w₁ r - u₁ r) = rlInt β₁ (fun τ => f₁₁ * (w₁ τ - u₁ τ)) r := fun r hr => by
      have h1 := (hw_eq r hr).1
      have h2 := hu₁_vol r hr
      have hc1 : ContinuousOn (fun τ => f₁₁ * w₁ τ + g₁ τ) (Set.Icc 0 r) :=
        (continuousOn_const.mul (hw₁.mono fun x hx => hx.1)).add (hg₁.mono fun x hx => hx.1)
      have hc2 : ContinuousOn (fun τ => -(f₁₁ * u₁ τ + g₁ τ)) (Set.Icc 0 r) :=
        ((continuousOn_const.mul (hu₁_c.mono fun x hx => hx.1)).add (hg₁.mono fun x hx => hx.1)).neg
      obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
      obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
      have hi1 := intervalIntegrable_rpow_mul_of_bound hβ₁ one_pos hr (hc1.mono Set.Ioc_subset_Icc_self) (M := B1) (fun τ hτ => by simpa using hB1 τ ⟨hτ.1.le, hτ.2⟩)
      have hi2 := intervalIntegrable_rpow_mul_of_bound hβ₁ one_pos hr (hc2.mono Set.Ioc_subset_Icc_self) (M := B2) (fun τ hτ => by simpa using hB2 τ ⟨hτ.1.le, hτ.2⟩)
      have hneg : -rlInt β₁ (fun τ => f₁₁ * u₁ τ + g₁ τ) r = rlInt β₁ (fun τ => -(f₁₁ * u₁ τ + g₁ τ)) r := by
        simpa using (rlInt_const_mul (-1 : ℂ) (fun τ => f₁₁ * u₁ τ + g₁ τ) (β := β₁) (t := r)).symm
      rw [h1, show u₁ r = Φ₁ + rlInt β₁ (fun τ => f₁₁ * u₁ τ + g₁ τ) r from h2, show Φ₁ + rlInt β₁ (fun τ => f₁₁ * w₁ τ + g₁ τ) r -
          (Φ₁ + rlInt β₁ (fun τ => f₁₁ * u₁ τ + g₁ τ) r) =
          rlInt β₁ (fun τ => f₁₁ * w₁ τ + g₁ τ) r + -rlInt β₁ (fun τ => f₁₁ * u₁ τ + g₁ τ) r by ring,
        hneg, ← rlInt_add_fun hβ₁ hr hi1 hi2]
      rw [rlInt, if_neg hβ₁.ne', rlInt, if_neg hβ₁.ne']; congr 1
      rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun _ _ => by ring
    exact sub_eq_zero.mp (volterra_scalar_unique hβ₁ f₁₁ (fun r => w₁ r - u₁ r) (hw₁.sub hu₁_c) hd_eq s hs)
  have hw₂_eq : ∀ s : ℝ, 0 ≤ s → w₂ s = u₂ s := fun s hs => by
    have hd_eq : ∀ r : ℝ, 0 < r → (w₂ r - u₂ r) = rlInt β₂ (fun τ => f₂₂ * (w₂ τ - u₂ τ)) r := fun r hr => by
      have h1 := (hw_eq r hr).2
      have h2 := hu₂_vol r hr
      have hc1 : ContinuousOn (fun τ => f₂₁ * w₁ τ + f₂₂ * w₂ τ + g₂ τ) (Set.Icc 0 r) :=
        ((continuousOn_const.mul (hw₁.mono fun x hx => hx.1)).add (continuousOn_const.mul (hw₂.mono fun x hx => hx.1))).add (hg₂.mono fun x hx => hx.1)
      have hc2 : ContinuousOn (fun τ => -(f₂₁ * u₁ τ + f₂₂ * u₂ τ + g₂ τ)) (Set.Icc 0 r) :=
        (((continuousOn_const.mul (hu₁_c.mono fun x hx => hx.1)).add (continuousOn_const.mul (hu₂_c.mono fun x hx => hx.1))).add (hg₂.mono fun x hx => hx.1)).neg
      obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
      obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
      have hi1 := intervalIntegrable_rpow_mul_of_bound hβ₂ one_pos hr (hc1.mono Set.Ioc_subset_Icc_self) (M := B1) (fun τ hτ => by simpa using hB1 τ ⟨hτ.1.le, hτ.2⟩)
      have hi2 := intervalIntegrable_rpow_mul_of_bound hβ₂ one_pos hr (hc2.mono Set.Ioc_subset_Icc_self) (M := B2) (fun τ hτ => by simpa using hB2 τ ⟨hτ.1.le, hτ.2⟩)
      have hneg : -rlInt β₂ (fun τ => f₂₁ * u₁ τ + f₂₂ * u₂ τ + g₂ τ) r = rlInt β₂ (fun τ => -(f₂₁ * u₁ τ + f₂₂ * u₂ τ + g₂ τ)) r := by
        simpa using (rlInt_const_mul (-1 : ℂ) (fun τ => f₂₁ * u₁ τ + f₂₂ * u₂ τ + g₂ τ) (β := β₂) (t := r)).symm
      rw [h1, h2, show Φ₂ + rlInt β₂ (fun τ => f₂₁ * w₁ τ + f₂₂ * w₂ τ + g₂ τ) r -
          (Φ₂ + rlInt β₂ (fun τ => f₂₁ * u₁ τ + f₂₂ * u₂ τ + g₂ τ) r) =
          rlInt β₂ (fun τ => f₂₁ * w₁ τ + f₂₂ * w₂ τ + g₂ τ) r + -rlInt β₂ (fun τ => f₂₁ * u₁ τ + f₂₂ * u₂ τ + g₂ τ) r by ring,
        hneg, ← rlInt_add_fun hβ₂ hr hi1 hi2]
      rw [rlInt, if_neg hβ₂.ne', rlInt, if_neg hβ₂.ne']; congr 1
      rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
        rw [hw₁_eq τ hτ.1.le]; ring
    exact sub_eq_zero.mp (volterra_scalar_unique hβ₂ f₂₂ (fun r => w₂ r - u₂ r) (hw₂.sub hu₂_c) hd_eq s hs)
  exact ⟨hw₁_eq t ht, hw₂_eq t ht⟩

private lemma thm_m721 {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁_le : β₁ ≤ 1)
    (hβ₂ : 0 < β₂) (hβ₂_le : β₂ ≤ 1)
    (f₁₁ f₂₁ f₂₂ Ψ₁ Ψ₂ : ℂ) (h₁ h₂ : ℝ → ℂ)
    (hh₁ : ContinuousOn h₁ (Set.Ici 0)) (hh₂ : ContinuousOn h₂ (Set.Ici 0)) :
    let s₁₁ := mlFun β₁ β₁ f₁₁
    let s₂₂ := mlFun β₂ β₂ f₂₂
    let s₂₁ := fun t => f₂₁ * volConv s₁₁ s₂₂ t
    let v₁ := fun t => s₁₁ t * Ψ₁ + volConv s₁₁ h₁ t
    let v₂ := fun t => s₂₁ t * Ψ₁ + s₂₂ t * Ψ₂ + volConv s₂₁ h₁ t + volConv s₂₂ h₂ t
    ∀ t : ℝ, 0 < t →
      v₁ t = ((t ^ (β₁ - 1) / Real.Gamma β₁ : ℝ) : ℂ) * Ψ₁ +
        rlInt β₁ (fun τ => f₁₁ * v₁ τ + h₁ τ) t ∧
      v₂ t = ((t ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) * Ψ₂ +
        rlInt β₂ (fun τ => f₂₁ * v₁ τ + f₂₂ * v₂ τ + h₂ τ) t := by
  intro s₁₁ s₂₂ s₂₁ v₁ v₂ t ht
  have hv₁_eq : ∀ s : ℝ, 0 < s →
      v₁ s = ((s ^ (β₁ - 1) / Real.Gamma β₁ : ℝ) : ℂ) * Ψ₁ +
        rlInt β₁ (fun τ => f₁₁ * v₁ τ + h₁ τ) s :=
    mlFun_rl_inhom_eq hβ₁ hβ₁_le f₁₁ Ψ₁ h₁ hh₁
  refine ⟨hv₁_eq t ht, ?_⟩
  let h₂_eff : ℝ → ℂ := fun τ => f₂₁ * v₁ τ + h₂ τ
  let C1 := ∑' n : ℕ, (t ^ β₁ * ‖f₁₁‖) ^ n / Real.Gamma ((n : ℝ) * β₁ + β₁)
  let C2 := ∑' n : ℕ, (t ^ β₂ * ‖f₂₂‖) ^ n / Real.Gamma ((n : ℝ) * β₂ + β₂)
  have hC1_nn : 0 ≤ C1 := tsum_nonneg fun n => by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) * β₁ + β₁); positivity
  have hC2_nn : 0 ≤ C2 := tsum_nonneg fun n => by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) * β₂ + β₂); positivity
  obtain ⟨Mh₁, hMh₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh₁.mono fun s hs => hs.1)
  obtain ⟨Mh₂, hMh₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh₂.mono fun s hs => hs.1)
  have hMh₂_nn : 0 ≤ Mh₂ := (norm_nonneg (h₂ 0)).trans (hMh₂ 0 ⟨le_rfl, ht.le⟩)
  have hvc1_cb := volConv_cont_bound (f := s₁₁) (g := h₁) hβ₁ ht (mlFun_continuousOn hβ₁ hβ₁) (hh₁.mono fun s hs => hs.1)
    (fun τ hτ => mlFun_norm_le hβ₁ hβ₁ hτ)
  obtain ⟨B1, hB1_nn, hB1⟩ := hvc1_cb.2
  have hv₁_c : ContinuousOn v₁ (Set.Ioc 0 t) :=
    ((mlFun_continuousOn hβ₁ hβ₁).mul continuousOn_const).add (hvc1_cb.1.mono Set.Ioc_subset_Icc_self)
  have hv₁_b : ∀ τ ∈ Set.Ioc (0 : ℝ) t, ‖v₁ τ‖ ≤ (C1 * ‖Ψ₁‖ + C1 * B1 * t / β₁) * τ ^ (β₁ - 1) := fun τ hτ => by
    calc ‖s₁₁ τ * Ψ₁ + volConv s₁₁ h₁ τ‖
        ≤ ‖s₁₁ τ‖ * ‖Ψ₁‖ + ‖volConv s₁₁ h₁ τ‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ (C1 * τ ^ (β₁ - 1)) * ‖Ψ₁‖ + C1 * B1 * τ ^ β₁ / β₁ :=
          add_le_add (mul_le_mul_of_nonneg_right (mlFun_norm_le hβ₁ hβ₁ hτ) (norm_nonneg Ψ₁))
            (hB1 τ ⟨hτ.1.le, hτ.2⟩)
      _ ≤ (C1 * τ ^ (β₁ - 1)) * ‖Ψ₁‖ + C1 * B1 * (t * τ ^ (β₁ - 1)) / β₁ := by
          have hr : τ ^ β₁ = τ * τ ^ (β₁ - 1) := by
            rw [← Real.rpow_one_add' hτ.1.le (by linarith : (1 : ℝ) + (β₁ - 1) ≠ 0)]; congr 1; ring
          have hle : τ ^ β₁ ≤ t * τ ^ (β₁ - 1) := by
            rw [hr]; exact mul_le_mul_of_nonneg_right hτ.2 (Real.rpow_nonneg hτ.1.le _)
          gcongr
      _ = (C1 * ‖Ψ₁‖ + C1 * B1 * t / β₁) * τ ^ (β₁ - 1) := by ring
  let Mv1 : ℝ := C1 * ‖Ψ₁‖ + C1 * B1 * t / β₁
  have hMv1_nn : 0 ≤ Mv1 := by positivity
  have hh2_eff_c : ContinuousOn h₂_eff (Set.Ioc 0 t) :=
    (continuousOn_const.mul hv₁_c).add (hh₂.mono fun s hs => hs.1.le)
  let Mh2e : ℝ := ‖f₂₁‖ * Mv1 + Mh₂ * t ^ (1 - β₁)
  have hh2_eff_b : ∀ τ ∈ Set.Ioc (0 : ℝ) t, ‖h₂_eff τ‖ ≤ Mh2e * τ ^ (β₁ - 1) := fun τ hτ => by
    have hpow : 1 ≤ t ^ (1 - β₁) * τ ^ (β₁ - 1) := by
      have : τ ^ (1 - β₁) * τ ^ (β₁ - 1) = 1 := by rw [← Real.rpow_add hτ.1, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      calc (1 : ℝ) = τ ^ (1 - β₁) * τ ^ (β₁ - 1) := this.symm
        _ ≤ t ^ (1 - β₁) * τ ^ (β₁ - 1) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2 (sub_nonneg.mpr hβ₁_le)) (Real.rpow_nonneg hτ.1.le _)
    calc ‖f₂₁ * v₁ τ + h₂ τ‖
        ≤ ‖f₂₁‖ * ‖v₁ τ‖ + ‖h₂ τ‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ ‖f₂₁‖ * (Mv1 * τ ^ (β₁ - 1)) + Mh₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (hv₁_b τ hτ) (norm_nonneg f₂₁)) (hMh₂ τ ⟨hτ.1.le, hτ.2⟩)
      _ ≤ ‖f₂₁‖ * (Mv1 * τ ^ (β₁ - 1)) + Mh₂ * (t ^ (1 - β₁) * τ ^ (β₁ - 1)) :=
          add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_left hpow hMh₂_nn)
      _ = Mh2e * τ ^ (β₁ - 1) := by ring
  have hv₂_eq : ∀ s ∈ Set.Ioc (0 : ℝ) t, v₂ s = s₂₂ s * Ψ₂ + volConv s₂₂ h₂_eff s := fun s hs => by
    have h1_eq : s₂₁ s * Ψ₁ = volConv s₂₂ (fun τ => f₂₁ * (s₁₁ τ * Ψ₁)) s := by
      simp only [s₂₁]; rw [volConv_comm s₁₁ s₂₂ s]
      unfold volConv; rw [mul_assoc, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    have h2_eq : volConv s₂₁ h₁ s = volConv s₂₂ (fun τ => f₂₁ * volConv s₁₁ h₁ τ) s := by
      have hassoc := volConv_assoc (f := s₂₂) (g := s₁₁) (h := h₁) hβ₂ hβ₁ one_pos hs.1
        ((mlFun_continuousOn hβ₂ hβ₂).mono (Set.Ioc_subset_Ioc_right hs.2))
        ((mlFun_continuousOn hβ₁ hβ₁).mono (Set.Ioc_subset_Ioc_right hs.2))
        (hh₁.mono fun r hr => hr.1.le)
        (fun τ hτ => mlFun_norm_le hβ₂ hβ₂ ⟨hτ.1, hτ.2.trans hs.2⟩)
        (fun τ hτ => mlFun_norm_le hβ₁ hβ₁ ⟨hτ.1, hτ.2.trans hs.2⟩)
        (fun τ hτ => by simpa using hMh₁ τ ⟨hτ.1.le, hτ.2.trans hs.2⟩)
      have hsub : volConv s₂₁ h₁ s = f₂₁ * volConv (volConv s₂₂ s₁₁) h₁ s := by
        unfold s₂₁ volConv; rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun τ _ => by dsimp only; rw [show (∫ τ_1 in (0 : ℝ)..τ, s₁₁ τ_1 * s₂₂ (τ - τ_1)) = volConv s₁₁ s₂₂ τ from rfl, volConv_comm s₁₁ s₂₂ τ]; unfold volConv; ring
      rw [hsub, hassoc]; unfold volConv; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    have ha_i : IntervalIntegrable (fun τ : ℝ => s₂₂ τ * (f₂₁ * (s₁₁ (s - τ) * Ψ₁))) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo hβ₂ hβ₁ hs.1).const_mul (C2 * ‖f₂₁‖ * C1 * ‖Ψ₁‖)).mono' ?_ ?_
      · exact (((mlFun_continuousOn hβ₂ hβ₂ (T := t)).mono (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hs.2))).mul
          (continuousOn_const.mul (((mlFun_continuousOn hβ₁ hβ₁ (T := t)).comp (continuous_const.sub continuous_id).continuousOn
            fun τ (hτ : τ ∈ Set.Ioo 0 s) => by simp only [Pi.sub_apply, id_eq]; exact ⟨sub_pos.mpr hτ.2, by linarith [hτ.1, hs.2]⟩).mul continuousOn_const))).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_mul, norm_mul, norm_mul]
        calc ‖s₂₂ τ‖ * (‖f₂₁‖ * (‖s₁₁ (s - τ)‖ * ‖Ψ₁‖))
            ≤ (C2 * τ ^ (β₂ - 1)) * (‖f₂₁‖ * ((C1 * (s - τ) ^ (β₁ - 1)) * ‖Ψ₁‖)) :=
              mul_le_mul (mlFun_norm_le hβ₂ hβ₂ ⟨hτ.1, hτ.2.le.trans hs.2⟩)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mlFun_norm_le hβ₁ hβ₁ ⟨sub_pos.mpr hτ.2, by linarith [hτ.1, hs.2]⟩) (norm_nonneg Ψ₁)) (norm_nonneg f₂₁))
                (by positivity) (mul_nonneg hC2_nn (Real.rpow_nonneg hτ.1.le _))
          _ = C2 * ‖f₂₁‖ * C1 * ‖Ψ₁‖ * (τ ^ (β₂ - 1) * (s - τ) ^ (β₁ - 1)) := by ring
    have hb_i : IntervalIntegrable (fun τ : ℝ => s₂₂ τ * (f₂₁ * volConv s₁₁ h₁ (s - τ))) volume 0 s := by
      have hvc_c' := (hvc1_cb.1).mono (Set.Icc_subset_Icc_right hs.2)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo hβ₂ one_pos hs.1).const_mul (C2 * ‖f₂₁‖ * (C1 * B1 * t ^ β₁ / β₁))).mono' ?_ ?_
      · exact (((mlFun_continuousOn hβ₂ hβ₂ (T := t)).mono (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hs.2))).mul
          (continuousOn_const.mul (hvc_c'.comp (continuous_const.sub continuous_id).continuousOn
            fun τ hτ => ⟨sub_nonneg.mpr hτ.2.le, sub_le_self s hτ.1.le⟩))).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_mul, norm_mul]; simp only [sub_self, Real.rpow_zero, mul_one]
        have hvb : ‖volConv s₁₁ h₁ (s - τ)‖ ≤ C1 * B1 * t ^ β₁ / β₁ :=
          (hB1 (s - τ) ⟨sub_nonneg.mpr hτ.2.le, by linarith [hτ.1, hs.2]⟩).trans
            (by have := Real.rpow_le_rpow (sub_nonneg.mpr hτ.2.le) (by linarith [hτ.1, hs.2] : s - τ ≤ t) hβ₁.le; gcongr)
        calc ‖s₂₂ τ‖ * (‖f₂₁‖ * ‖volConv s₁₁ h₁ (s - τ)‖)
            ≤ (C2 * τ ^ (β₂ - 1)) * (‖f₂₁‖ * (C1 * B1 * t ^ β₁ / β₁)) :=
              mul_le_mul (mlFun_norm_le hβ₂ hβ₂ ⟨hτ.1, hτ.2.le.trans hs.2⟩)
                (mul_le_mul_of_nonneg_left hvb (norm_nonneg f₂₁))
                (by positivity) (mul_nonneg hC2_nn (Real.rpow_nonneg hτ.1.le _))
          _ = C2 * ‖f₂₁‖ * (C1 * B1 * t ^ β₁ / β₁) * τ ^ (β₂ - 1) := by ring
    have hc_i : IntervalIntegrable (fun τ : ℝ => s₂₂ τ * h₂ (s - τ)) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo hβ₂ one_pos hs.1).const_mul (C2 * Mh₂)).mono' ?_ ?_
      · exact (((mlFun_continuousOn hβ₂ hβ₂ (T := t)).mono (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hs.2))).mul
          ((hh₂.mono fun r (hr : r ∈ Set.Icc 0 t) => hr.1).comp (continuous_const.sub continuous_id).continuousOn
            fun τ (hτ : τ ∈ Set.Ioo 0 s) => by simp only [Pi.sub_apply, id_eq]; exact ⟨sub_nonneg.mpr hτ.2.le, by linarith [hτ.1, hs.2]⟩)).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_mul]; simp only [sub_self, Real.rpow_zero, mul_one]
        calc ‖s₂₂ τ‖ * ‖h₂ (s - τ)‖ ≤ (C2 * τ ^ (β₂ - 1)) * Mh₂ :=
              mul_le_mul (mlFun_norm_le hβ₂ hβ₂ ⟨hτ.1, hτ.2.le.trans hs.2⟩)
                (hMh₂ (s - τ) ⟨sub_nonneg.mpr hτ.2.le, by linarith [hτ.1, hs.2]⟩)
                (norm_nonneg _) (mul_nonneg hC2_nn (Real.rpow_nonneg hτ.1.le _))
          _ = C2 * Mh₂ * τ ^ (β₂ - 1) := by ring
    change s₂₁ s * Ψ₁ + s₂₂ s * Ψ₂ + volConv s₂₁ h₁ s + volConv s₂₂ h₂ s = _
    rw [h1_eq, h2_eq]
    have hcombine : volConv s₂₂ (fun τ => f₂₁ * (s₁₁ τ * Ψ₁)) s +
        volConv s₂₂ (fun τ => f₂₁ * volConv s₁₁ h₁ τ) s + volConv s₂₂ h₂ s =
        volConv s₂₂ h₂_eff s := by
      unfold volConv; dsimp only
      change (∫ τ in (0 : ℝ)..s, s₂₂ τ * (f₂₁ * (s₁₁ (s - τ) * Ψ₁))) +
        (∫ τ in (0 : ℝ)..s, s₂₂ τ * (f₂₁ * volConv s₁₁ h₁ (s - τ))) +
        (∫ τ in (0 : ℝ)..s, s₂₂ τ * h₂ (s - τ)) = _
      rw [← intervalIntegral.integral_add ha_i hb_i,
        ← intervalIntegral.integral_add (ha_i.add hb_i) hc_i]
      exact intervalIntegral.integral_congr fun τ _ => by simp only [h₂_eff, v₁]; ring
    rw [← hcombine]; ring
  have hker2_c : ContinuousOn (fun ρ : ℝ => (Complex.Gamma (β₂ : ℂ))⁻¹ * ((ρ ^ (β₂ - 1) : ℝ) : ℂ)) (Set.Ioc 0 t) :=
    continuousOn_const.mul (fun ρ hρ => (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const ρ (β₂ - 1) (Or.inl hρ.1.ne'))).continuousWithinAt)
  have hker2_b : ∀ ρ ∈ Set.Ioc (0 : ℝ) t,
      ‖(Complex.Gamma (β₂ : ℂ))⁻¹ * ((ρ ^ (β₂ - 1) : ℝ) : ℂ)‖ ≤ (Real.Gamma β₂)⁻¹ * ρ ^ (β₂ - 1) := fun ρ hρ => by
    rw [norm_mul, norm_inv, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hβ₂).le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hρ.1.le _)]
  have hvc_vol : volConv s₂₂ h₂_eff t = rlInt β₂ (fun τ => f₂₂ * volConv s₂₂ h₂_eff τ + h₂_eff τ) t := by
    have heq_in : volConv s₂₂ h₂_eff t =
        volConv (fun ρ => ((ρ ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) + f₂₂ * rlInt β₂ s₂₂ ρ) h₂_eff t := by
      unfold volConv
      rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ρ hρ => by
        have hv := mlFun_volterra hβ₂ hβ₂ hρ.1 (μ := f₂₂); unfold mlOp at hv; dsimp only; change s₂₂ ρ * h₂_eff (t - ρ) = _;
        have hs_eq : s₂₂ ρ = ((ρ ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) + f₂₂ * rlInt β₂ s₂₂ ρ := by linear_combination hv
        rw [hs_eq]
    obtain ⟨hrc2, M2', hM2'⟩ := rlInt_singular_bound hβ₂ hβ₂ ht (mlFun_continuousOn hβ₂ hβ₂) (fun τ hτ => mlFun_norm_le hβ₂ hβ₂ hτ)
    have hM2'_nn : 0 ≤ M2' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hM2' t ⟨ht, le_rfl⟩)) (Real.rpow_pos_of_pos ht _)
    have hi1 : IntervalIntegrable (fun ρ => ((ρ ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) * h₂_eff (t - ρ)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo hβ₂ hβ₁ ht).const_mul ((Real.Gamma β₂)⁻¹ * Mh2e)).mono' ?_ ?_
      · have hkc : ContinuousOn (fun ρ : ℝ => ((ρ ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ)) (Set.Ioo 0 t) :=
          fun ρ hρ => (Complex.continuous_ofReal.continuousAt.comp
            ((Real.continuousAt_rpow_const ρ (β₂ - 1) (Or.inl hρ.1.ne')).div_const (Real.Gamma β₂))).continuousWithinAt
        exact (hkc.mul
          (hh2_eff_c.comp (continuous_const.sub continuous_id).continuousOn
            fun ρ hρ => ⟨sub_pos.mpr hρ.2, sub_le_self t hρ.1.le⟩)).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hρ.1.le _) (Real.Gamma_pos_of_pos hβ₂).le), div_eq_mul_inv]
        calc ρ ^ (β₂ - 1) * (Real.Gamma β₂)⁻¹ * ‖h₂_eff (t - ρ)‖
            ≤ ρ ^ (β₂ - 1) * (Real.Gamma β₂)⁻¹ * (Mh2e * (t - ρ) ^ (β₁ - 1)) :=
              mul_le_mul_of_nonneg_left (hh2_eff_b (t - ρ) ⟨sub_pos.mpr hρ.2, sub_le_self t hρ.1.le⟩)
                (mul_nonneg (Real.rpow_nonneg hρ.1.le _) (inv_nonneg.mpr (Real.Gamma_pos_of_pos hβ₂).le))
          _ = (Real.Gamma β₂)⁻¹ * Mh2e * (ρ ^ (β₂ - 1) * (t - ρ) ^ (β₁ - 1)) := by ring
    have hi2 : IntervalIntegrable (fun ρ => (f₂₂ * rlInt β₂ s₂₂ ρ) * h₂_eff (t - ρ)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,
        ← MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc]
      refine ((integrable_rpow_prod_Ioo (by linarith : 0 < β₂ + β₂) hβ₁ ht).const_mul (‖f₂₂‖ * M2' * Mh2e)).mono' ?_ ?_
      · exact ((continuousOn_const.mul (hrc2.mono Set.Ioo_subset_Ioc_self)).mul
          (hh2_eff_c.comp (continuous_const.sub continuous_id).continuousOn
            fun ρ hρ => ⟨sub_pos.mpr hρ.2, sub_le_self t hρ.1.le⟩)).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        rw [norm_mul, norm_mul]
        calc ‖f₂₂‖ * ‖rlInt β₂ s₂₂ ρ‖ * ‖h₂_eff (t - ρ)‖
            ≤ ‖f₂₂‖ * (M2' * ρ ^ (β₂ + β₂ - 1)) * (Mh2e * (t - ρ) ^ (β₁ - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hM2' ρ ⟨hρ.1, hρ.2.le⟩) (norm_nonneg f₂₂))
                (hh2_eff_b (t - ρ) ⟨sub_pos.mpr hρ.2, sub_le_self t hρ.1.le⟩) (norm_nonneg _)
                (mul_nonneg (norm_nonneg f₂₂) (mul_nonneg hM2'_nn (Real.rpow_nonneg hρ.1.le _)))
          _ = ‖f₂₂‖ * M2' * Mh2e * (ρ ^ (β₂ + β₂ - 1) * (t - ρ) ^ (β₁ - 1)) := by ring
    have hsplit : volConv (fun ρ => ((ρ ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) + f₂₂ * rlInt β₂ s₂₂ ρ) h₂_eff t =
        rlInt β₂ h₂_eff t + rlInt β₂ (fun τ => f₂₂ * volConv s₂₂ h₂_eff τ) t := by
      have ht1 : volConv (fun ρ => ((ρ ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ)) h₂_eff t = rlInt β₂ h₂_eff t := by
        rw [volConv_comm, rlInt_eq_volConv hβ₂]; unfold volConv
        exact intervalIntegral.integral_congr fun _ _ => by simp only [Complex.Gamma_ofReal, Complex.ofReal_div]; ring
      have ht2 : volConv (fun ρ => f₂₂ * rlInt β₂ s₂₂ ρ) h₂_eff t =
          rlInt β₂ (fun τ => f₂₂ * volConv s₂₂ h₂_eff τ) t := by
        have hassoc := volConv_assoc (g := s₂₂) hβ₂ hβ₂ hβ₁ ht hker2_c (mlFun_continuousOn hβ₂ hβ₂) hh2_eff_c hker2_b
          (fun τ hτ => mlFun_norm_le hβ₂ hβ₂ hτ) hh2_eff_b
        rw [show volConv (fun ρ => f₂₂ * rlInt β₂ s₂₂ ρ) h₂_eff t =
            f₂₂ * volConv (volConv (fun ρ => (Complex.Gamma (β₂ : ℂ))⁻¹ * ((ρ ^ (β₂ - 1) : ℝ) : ℂ)) s₂₂) h₂_eff t by
          unfold volConv; rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun ρ _ => by dsimp only; rw [rlInt_eq_volConv hβ₂, volConv_comm]; unfold volConv; ring]
        rw [hassoc, volConv_comm, ← rlInt_eq_volConv hβ₂, ← rlInt_const_mul]
      rw [← ht1, ← ht2]; unfold volConv; rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    rw [heq_in, hsplit, add_comm]
    have hvc_cb := volConv_rpow_cont_bound (f := s₂₂) hβ₂ hβ₁ ht (mlFun_continuousOn hβ₂ hβ₂) hh2_eff_c
      (fun τ hτ => mlFun_norm_le hβ₂ hβ₂ hτ) hh2_eff_b
    have hfi := intervalIntegrable_rpow_mul_of_bound (f := fun τ => f₂₂ * volConv s₂₂ h₂_eff τ) hβ₂ (by linarith : 0 < β₂ + β₁) ht
      (continuousOn_const.mul hvc_cb.1)
      (M := ‖f₂₂‖ * (C2 * Mh2e * (Real.Gamma β₂ * Real.Gamma β₁ / Real.Gamma (β₂ + β₁))))
      (fun τ hτ => by
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hvc_cb.2 τ hτ) (norm_nonneg f₂₂))
    have hgi := intervalIntegrable_rpow_mul_of_bound hβ₂ hβ₁ ht hh2_eff_c hh2_eff_b
    exact (rlInt_add_fun hβ₂ ht hfi hgi).symm
  have hs22_v : s₂₂ t * Ψ₂ = ((t ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) * Ψ₂ +
      rlInt β₂ (fun τ => f₂₂ * (s₂₂ τ * Ψ₂)) t := by
    have hv := mlFun_volterra hβ₂ hβ₂ ht (μ := f₂₂); unfold mlOp at hv
    have hs_eq : s₂₂ t = ((t ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) + f₂₂ * rlInt β₂ s₂₂ t := by linear_combination hv
    calc s₂₂ t * Ψ₂ = (((t ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) + f₂₂ * rlInt β₂ s₂₂ t) * Ψ₂ := by rw [hs_eq]
      _ = ((t ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) * Ψ₂ + (f₂₂ * Ψ₂) * rlInt β₂ s₂₂ t := by ring
      _ = ((t ^ (β₂ - 1) / Real.Gamma β₂ : ℝ) : ℂ) * Ψ₂ + rlInt β₂ (fun τ => f₂₂ * (s₂₂ τ * Ψ₂)) t := by
          congr 1; rw [← rlInt_const_mul, rlInt, if_neg hβ₂.ne', rlInt, if_neg hβ₂.ne']; congr 1
          exact intervalIntegral.integral_congr fun _ _ => by ring
  have h1_i := intervalIntegrable_rpow_mul_of_bound (f := fun τ => f₂₂ * (s₂₂ τ * Ψ₂)) hβ₂ hβ₂ ht
    (continuousOn_const.mul ((mlFun_continuousOn hβ₂ hβ₂).mul continuousOn_const))
    (M := ‖f₂₂‖ * (C2 * ‖Ψ₂‖))
    (fun τ hτ => by
      rw [norm_mul, norm_mul]
      calc ‖f₂₂‖ * (‖s₂₂ τ‖ * ‖Ψ₂‖) ≤ ‖f₂₂‖ * ((C2 * τ ^ (β₂ - 1)) * ‖Ψ₂‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mlFun_norm_le hβ₂ hβ₂ hτ) (norm_nonneg Ψ₂)) (norm_nonneg f₂₂)
        _ = ‖f₂₂‖ * (C2 * ‖Ψ₂‖) * τ ^ (β₂ - 1) := by ring)
  have hvc_cb := volConv_rpow_cont_bound (f := s₂₂) hβ₂ hβ₁ ht (mlFun_continuousOn hβ₂ hβ₂) hh2_eff_c
    (fun τ hτ => mlFun_norm_le hβ₂ hβ₂ hτ) hh2_eff_b
  have h2_i : IntervalIntegrable (fun τ => (((t - τ) ^ (β₂ - 1) : ℝ) : ℂ) * (f₂₂ * volConv s₂₂ h₂_eff τ + h₂_eff τ)) volume 0 t := by
    have hfi := intervalIntegrable_rpow_mul_of_bound (f := fun τ => f₂₂ * volConv s₂₂ h₂_eff τ) hβ₂ (by linarith : 0 < β₂ + β₁) ht
      (continuousOn_const.mul hvc_cb.1)
      (M := ‖f₂₂‖ * (C2 * Mh2e * (Real.Gamma β₂ * Real.Gamma β₁ / Real.Gamma (β₂ + β₁))))
      (fun τ hτ => by
        rw [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hvc_cb.2 τ hτ) (norm_nonneg f₂₂))
    have hgi := intervalIntegrable_rpow_mul_of_bound hβ₂ hβ₁ ht hh2_eff_c hh2_eff_b
    exact (hfi.add hgi).congr fun _ _ => by ring
  rw [hv₂_eq t ⟨ht, le_rfl⟩, hs22_v, hvc_vol, add_assoc, ← rlInt_add_fun hβ₂ ht h1_i h2_i]
  congr 1
  rw [rlInt, if_neg hβ₂.ne', rlInt, if_neg hβ₂.ne']; congr 1
  rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
    rw [hv₂_eq τ hτ]; simp only [h₂_eff]; ring

end OMA_2402_02638_c2_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_02638_c2.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro m β ν hβ _hβ₁ hν M J Z hZ
    exact OMA_2402_02638_c2_Proof.mittagLeffler_similarity β ν M J Z hZ
  · intro β ν hβ hν
    exact OMA_2402_02638_c2_Proof.mlScalar_differentiable hβ hν
  · intro m β ν hβ hν Z i j
    exact OMA_2402_02638_c2_Proof.summable_mittagLeffler_entry hβ hν Z i j
  · intro m β ν hβ _hβ₁ hν Z s hs hZ
    exact OMA_2402_02638_c2_Proof.thm_gen_laplace hβ hν Z hs hZ
  · intro β γ t hβ hγ ht
    exact OMA_2402_02638_c2_Proof.rlInt_rpow hβ hγ ht
  · intro α β t f hα hβ ht hf
    exact OMA_2402_02638_c2_Proof.rlInt_semigroup hα hβ ht hf
  · intro β₁ β₂ ν μ k t hβ₁ hβ₂ hν ht
    exact ⟨OMA_2402_02638_c2_Proof.lemma_1_a hβ₁ hν k ht,
      OMA_2402_02638_c2_Proof.lemma_1_b hβ₁ hβ₂ hν k ht⟩
  · intro β₁ β₂ ν μ₁ μ₂ t hβ₁ hβ₂ hν ht
    exact ⟨OMA_2402_02638_c2_Proof.lemma_2_i hβ₁ hβ₂ hν ht,
      OMA_2402_02638_c2_Proof.lemma_2_ii hβ₁ hβ₂ hν ht⟩
  · intro m β hβ hβ₁ Z Φ h hh
    exact OMA_2402_02638_c2_Proof.commensurate_system hβ hβ₁ Z Φ h hh
  · intro β₁ β₂ hβ₁ hβ₁_le hβ₂ hβ₂_le f₁₁ f₂₁ f₂₂ Φ₁ Φ₂ g₁ g₂ hg₁ hg₂
    exact OMA_2402_02638_c2_Proof.thm_m21 hβ₁ hβ₁_le hβ₂ hβ₂_le f₁₁ f₂₁ f₂₂ Φ₁ Φ₂ g₁ g₂ hg₁ hg₂
  · intro β₁ β₂ hβ₁ hβ₁_le hβ₂ hβ₂_le f₁₁ f₂₁ f₂₂ Ψ₁ Ψ₂ h₁ h₂ hh₁ hh₂
    exact OMA_2402_02638_c2_Proof.thm_m721 hβ₁ hβ₁_le hβ₂ hβ₂_le f₁₁ f₂₁ f₂₂ Ψ₁ Ψ₂ h₁ h₂ hh₁ hh₂
