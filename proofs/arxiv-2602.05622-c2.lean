import OMAStatements.S_arxiv_2602_05622_c2

namespace OMA.P_arxiv_2602_05622_c2
noncomputable section

open OMA.S_arxiv_2602_05622_c2

private lemma harmonic_cast_eq (k : ℕ) :
    (harmonic k : ℝ) = ∑ m ∈ Finset.range k, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  symm
  refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega
  · intro m1 _ m2 _ h; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, by simp only [Finset.mem_range]; omega, by omega⟩
  · intro m _; push_cast; ring

private lemma harmonic_le_one_add_log (k : ℕ) (hk : 1 ≤ k) :
    (harmonic k : ℝ) ≤ 1 + Real.log k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hstep : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
        rw [harmonic_cast_eq, harmonic_cast_eq, Finset.sum_range_succ]
      rw [hstep]
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
        have hkpos : (0 : ℝ) < k := by positivity
        have h1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [← Real.log_div h1pos.ne' hkpos.ne']
        have hsub : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hkpos h1pos)
        have hrew : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
          field_simp [h1pos.ne']; ring
        have hinv : Real.log ((k : ℝ) / ((k : ℝ) + 1)) =
            -Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
          rw [← Real.log_inv]; congr 1; field_simp [hkpos.ne', h1pos.ne']
        rw [hinv, hrew] at hsub
        linarith
      have hprev := ih hk1
      push_cast
      linarith

private lemma log_one_add_le_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ Real.sqrt x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hmono : MonotoneOn (fun t : ℝ => Real.sqrt t - Real.log (1 + t)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · apply ContinuousOn.sub Real.continuous_sqrt.continuousOn
      exact (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => by
          have ht0 : 0 ≤ t := ht
          show 1 + t ≠ 0; linarith))
    · intro t ht
      have htpos : 0 < t := by rwa [interior_Ici] at ht
      have hsq : DifferentiableAt ℝ Real.sqrt t := (Real.hasDerivAt_sqrt htpos.ne').differentiableAt
      have hlg : DifferentiableAt ℝ (fun s => Real.log (1 + s)) t :=
        ((differentiableAt_const 1).add differentiableAt_id).log (show 1 + t ≠ 0 by linarith [htpos])
      exact (hsq.sub hlg).differentiableWithinAt
    · intro t ht
      have htpos : 0 < t := by rwa [interior_Ici] at ht
      have hd1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt htpos.ne'
      have hd2 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        have hl : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add 1
        simpa using hl.log (by linarith)
      rw [show deriv (fun s => Real.sqrt s - Real.log (1 + s)) t =
          1 / (2 * Real.sqrt t) - 1 / (1 + t) from (hd1.sub hd2).deriv]
      have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq_eq : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
      nlinarith [sq_nonneg (Real.sqrt t - 1)]
  have hle := hmono (show 0 ≤ (0 : ℝ) from le_rfl) hx hx
  simp only [Real.sqrt_zero, add_zero, Real.log_one, sub_zero] at hle
  linarith

-- Summability of (k+1)^N * r^k for 0 ≤ r < 1
private lemma summable_poly_geom (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ N * r ^ k) := by
  induction N with
  | zero =>
    simpa using summable_geometric_of_lt_one hr0 hr1
  | succ N _ih =>
    by_cases hrz : r = 0
    · subst hrz
      exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by
        simp at hk; simp [hk])
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
      have hratio : Filter.Tendsto
          (fun k : ℕ => ‖(((k + 1 : ℕ) : ℝ) + 1) ^ (N + 1) * r ^ (k + 1)‖ /
            ‖((k : ℝ) + 1) ^ (N + 1) * r ^ k‖)
          Filter.atTop (nhds r) := by
        have heq : (fun k : ℕ => ‖(((k + 1 : ℕ) : ℝ) + 1) ^ (N + 1) * r ^ (k + 1)‖ /
            ‖((k : ℝ) + 1) ^ (N + 1) * r ^ k‖) =
            fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ (N + 1) * r := by
          ext k
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (mul_pos (by positivity) (pow_pos hrpos _)),
            abs_of_pos (mul_pos (by positivity) (pow_pos hrpos _))]
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h1 : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) * (1 + 1 / ((k : ℝ) + 1)) := by
            push_cast; field_simp [hk1]
          rw [h1, mul_pow, pow_succ r k]
          have hkp : ((k : ℝ) + 1) ^ (N + 1) ≠ 0 := pow_ne_zero _ hk1
          have hrk : r ^ k ≠ 0 := pow_ne_zero _ hrz
          field_simp [hkp, hrk]
        rw [heq]
        have hlim : Filter.Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using (hlim.pow (N + 1)).mul_const r
      refine summable_of_ratio_test_tendsto_lt_one hr1 ?_ hratio
      exact Filter.Eventually.of_forall fun k => (mul_pos (by positivity) (pow_pos hrpos k)).ne'

-- Geometric weighted sum ∑_{k=0}^∞ q^{k+1} * (k+1)^2 = q (1+q)/(1-q)^3
private lemma hasSum_geom_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * q ^ (k + 1))
      (q * (1 + q) / (1 - q) ^ 3) := by
  have h1q : 1 - q ≠ 0 := by linarith
  let rem : ℕ → ℝ := fun n =>
    ((n : ℝ) + 1) ^ 2 / (1 - q) + 2 * q * ((n : ℝ) + 1) / (1 - q) ^ 2 +
      q * (1 + q) / (1 - q) ^ 3
  have hpart : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 * q ^ (k + 1) =
        q * (1 + q) / (1 - q) ^ 3 - q ^ (n + 1) * rem n := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, rem, Nat.cast_zero]
      field_simp [h1q]; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [rem]
      rw [show n + 1 + 1 = (n + 1) + 1 from rfl, pow_succ q (n + 1)]
      push_cast; field_simp [h1q]; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  simp_rw [hpart]
  have ht0 : Filter.Tendsto (fun n : ℕ => q ^ n) Filter.atTop (nhds 0) :=
    (summable_poly_geom 0 hq0 hq1).tendsto_atTop_zero.congr fun n => by simp
  have ht1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) Filter.atTop (nhds 0) :=
    (summable_poly_geom 1 hq0 hq1).tendsto_atTop_zero.congr fun n => by simp
  have ht2 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * q ^ n) Filter.atTop (nhds 0) :=
    (summable_poly_geom 2 hq0 hq1).tendsto_atTop_zero.congr fun n => by simp
  have hrem : Filter.Tendsto (fun n : ℕ => q ^ (n + 1) * rem n) Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ => q ^ (n + 1) * rem n) = fun n : ℕ =>
        (q / (1 - q)) * (((n : ℝ) + 1) ^ 2 * q ^ n) +
        (2 * q ^ 2 / (1 - q) ^ 2) * (((n : ℝ) + 1) * q ^ n) +
        (q ^ 2 * (1 + q) / (1 - q) ^ 3) * q ^ n := by
      ext n; dsimp only [rem]; rw [pow_succ]; ring
    rw [heq]
    simpa using ((ht2.const_mul _).add (ht1.const_mul _)).add (ht0.const_mul _)
  simpa using tendsto_const_nhds.sub hrem

-- Tail sum: ∑_{k=m}^∞ p^{k+1}(1-p) = p^{m+1}
private lemma hasSum_geom_tail {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    HasSum (fun j : ℕ => p ^ (m + j + 1) * (1 - p)) (p ^ (m + 1)) := by
  have hg := (hasSum_geometric_of_lt_one hp0 hp1).mul_left (p ^ (m + 1) * (1 - p))
  have hval : p ^ (m + 1) * (1 - p) * (1 - p)⁻¹ = p ^ (m + 1) := by
    field_simp [show 1 - p ≠ 0 by linarith]
  rw [hval] at hg
  refine hg.congr_fun fun j => ?_
  rw [show m + j + 1 = (m + 1) + j by omega, pow_add]; ring

-- Weighted double-sum Fubini for general Theorem 3.6(i)
private lemma hasSum_abel_run_length {c : ℕ → ℝ} {C ρc α p : ℝ}
    (_hC : 0 ≤ C) (hρ : 0 ≤ ρc) (_hα0 : 0 < α) (hα1 : α < 1) (hαρ : α * ρc < 1)
    (hpl : 1 - α ≤ p) (hpu : p ≤ α)
    (hc : ∀ m : ℕ, |c (m + 1)| ≤ C * ρc ^ (m + 1)) :
    Summable (fun m : ℕ => |c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1))|) ∧
    HasSum (fun k : ℕ => (p ^ (k + 1) * (1 - p) - (1 - p) ^ (k + 1) * p) * partialCoef c (k + 1))
      (∑' m : ℕ, c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1))) := by
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  have hp1 : p < 1 := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hp_le : p ≤ α := hpu
  have hq_le : 1 - p ≤ α := by linarith
  have hside : ∀ r : ℝ, 0 ≤ r → r ≤ α →
      Summable (fun m : ℕ => |c (m + 1)| * r ^ (m + 1)) ∧
      HasSum (fun k : ℕ => r ^ (k + 1) * (1 - r) * partialCoef c (k + 1))
        (∑' m : ℕ, c (m + 1) * r ^ (m + 1)) := by
    intro r hr0 hrα
    have hr1 : r < 1 := lt_of_le_of_lt hrα hα1
    have hrρ : r * ρc < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrα hρ) hαρ
    have hsumm_abs : Summable (fun m : ℕ => |c (m + 1)| * r ^ (m + 1)) := by
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
        ((summable_geometric_of_lt_one (mul_nonneg hρ hr0) (by linarith)).mul_left (C * (ρc * r)))
      calc |c (m + 1)| * r ^ (m + 1)
          ≤ C * ρc ^ (m + 1) * r ^ (m + 1) := mul_le_mul_of_nonneg_right (hc m) (by positivity)
        _ = C * (ρc * r) * (ρc * r) ^ m := by rw [pow_succ, pow_succ, mul_pow]; ring
    let f : ℕ × ℕ → ℝ := fun x =>
      if x.1 ≤ x.2 then c (x.1 + 1) * (r ^ (x.2 + 1) * (1 - r)) else 0
    have h1r_nn : 0 ≤ 1 - r := by linarith
    have hf_summ_norm : Summable (fun x : ℕ × ℕ => ‖f x‖) := by
      refine summable_prod_of_nonneg (fun _ => norm_nonneg _) |>.mpr ⟨?_, ?_⟩
      · intro m
        have htail : Summable (fun k : ℕ => if m ≤ k then r ^ (k + 1) * (1 - r) else 0) := by
          have hs := (hasSum_geom_tail hr0 hr1 m).summable
          refine (summable_nat_add_iff m).mp ?_
          exact hs.congr fun j => by
            rw [if_pos (by omega), show j + m + 1 = m + j + 1 by omega]
        refine (htail.mul_left |c (m + 1)|).congr fun k => ?_
        dsimp only [f]; split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) h1r_nn)]
        · simp
      · refine hsumm_abs.congr fun m => ?_
        have htail := hasSum_geom_tail hr0 hr1 m
        have hrow : HasSum (fun k : ℕ => ‖f (m, k)‖) (|c (m + 1)| * r ^ (m + 1)) := by
          have h1 := htail.mul_left |c (m + 1)|
          have h2 : HasSum (fun j : ℕ => ‖f (m, j + m)‖) (|c (m + 1)| * r ^ (m + 1)) :=
            h1.congr_fun fun j => by
              dsimp only [f]
              rw [if_pos (by omega), Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _) h1r_nn),
                show j + m + 1 = m + j + 1 by omega]
          rw [← hasSum_nat_add_iff' m]
          have hz : ∑ i ∈ Finset.range m, ‖f (m, i)‖ = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            dsimp only [f]; rw [if_neg (by simp only [Finset.mem_range] at hi; omega), norm_zero]
          rw [hz, sub_zero]
          exact h2
        exact hrow.tsum_eq.symm
    have hrow_sum : ∀ m : ℕ, ∑' k : ℕ, f (m, k) = c (m + 1) * r ^ (m + 1) := by
      intro m
      have h1 := (hasSum_geom_tail hr0 hr1 m).mul_left (c (m + 1))
      have h2 : HasSum (fun j : ℕ => f (m, j + m)) (c (m + 1) * r ^ (m + 1)) :=
        h1.congr_fun fun j => by
          dsimp only [f]; rw [if_pos (by omega), show j + m + 1 = m + j + 1 by omega]
      have h3 : HasSum (fun k : ℕ => f (m, k)) (c (m + 1) * r ^ (m + 1)) := by
        rw [← hasSum_nat_add_iff' m]
        have hz : ∑ i ∈ Finset.range m, f (m, i) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          dsimp only [f]; rw [if_neg (by simp only [Finset.mem_range] at hi; omega)]
        rw [hz, sub_zero]
        exact h2
      exact h3.tsum_eq
    have hcol_sum : ∀ k : ℕ, ∑' m : ℕ, f (m, k) = r ^ (k + 1) * (1 - r) * partialCoef c (k + 1) := by
      intro k
      have hfin : HasSum (fun m : ℕ => f (m, k))
          (∑ m ∈ Finset.range (k + 1), f (m, k)) :=
        hasSum_sum_of_ne_finset_zero fun m hm => by
          dsimp only [f]; rw [if_neg (by simp only [Finset.mem_range] at hm; omega)]
      rw [hfin.tsum_eq]
      unfold partialCoef
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m hm
      dsimp only [f]; rw [if_pos (by simp only [Finset.mem_range] at hm; omega)]; ring
    have hf_summ : Summable f := Summable.of_norm hf_summ_norm
    have hf_swap_norm : Summable (fun x : ℕ × ℕ => ‖f (x.2, x.1)‖) :=
      hf_summ_norm.comp_injective (fun ⟨a, b⟩ ⟨c, d⟩ h => by simp_all)
    have hf_swap : Summable (fun x : ℕ × ℕ => f (x.2, x.1)) := Summable.of_norm hf_swap_norm
    have hpair := (summable_prod_of_nonneg (fun x : ℕ × ℕ => norm_nonneg (f (x.2, x.1)))).mp hf_swap_norm
    have hrow_pair := (summable_prod_of_nonneg (fun x : ℕ × ℕ => norm_nonneg (f x))).mp hf_summ_norm
    have hswap : (∑' k : ℕ, ∑' m : ℕ, f (m, k)) = ∑' m : ℕ, ∑' k : ℕ, f (m, k) := by
      have hL : (∑' p : ℕ × ℕ, f (p.2, p.1)) = ∑' k : ℕ, ∑' m : ℕ, f (m, k) :=
        hf_swap.tsum_prod' (fun k => Summable.of_norm (hpair.1 k))
      have hR : (∑' p : ℕ × ℕ, f p) = ∑' m : ℕ, ∑' k : ℕ, f (m, k) :=
        hf_summ.tsum_prod' (fun m => Summable.of_norm (hrow_pair.1 m))
      calc (∑' k : ℕ, ∑' m : ℕ, f (m, k))
          = ∑' x : ℕ × ℕ, f (x.2, x.1) := hL.symm
        _ = ∑' x : ℕ × ℕ, f x := (Equiv.prodComm ℕ ℕ).tsum_eq f
        _ = ∑' m : ℕ, ∑' k : ℕ, f (m, k) := hR
    have hcol_hs : HasSum (fun k : ℕ => ∑' m : ℕ, f (m, k)) (∑' m : ℕ, ∑' k : ℕ, f (m, k)) := by
      have hs_col : Summable (fun k : ℕ => ∑' m : ℕ, f (m, k)) :=
        Summable.of_norm_bounded (g := fun k => ∑' m : ℕ, ‖f (m, k)‖)
          hpair.2 (fun k => norm_tsum_le_tsum_norm (hpair.1 k))
      rw [← hswap]
      exact hs_col.hasSum
    refine ⟨hsumm_abs, ?_⟩
    convert hcol_hs using 1
    · ext k; exact (hcol_sum k).symm
    · simp_rw [hrow_sum]
  obtain ⟨hsp, hhsp⟩ := hside p hp0 hp_le
  obtain ⟨hsq, hhsq⟩ := hside (1 - p) hq0 hq_le
  have hdiff_summ : Summable (fun m : ℕ => |c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1))|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) (hsp.add hsq)
    calc |c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1))|
        = |c (m + 1)| * |p ^ (m + 1) - (1 - p) ^ (m + 1)| := abs_mul _ _
      _ ≤ |c (m + 1)| * (|p ^ (m + 1)| + |(1 - p) ^ (m + 1)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ = |c (m + 1)| * p ^ (m + 1) + |c (m + 1)| * (1 - p) ^ (m + 1) := by
          rw [abs_of_nonneg (pow_nonneg hp0 _), abs_of_nonneg (pow_nonneg hq0 _)]; ring
  have hs_cp : Summable (fun m : ℕ => c (m + 1) * p ^ (m + 1)) :=
    Summable.of_abs (hsp.congr fun m => by rw [abs_mul, abs_of_nonneg (pow_nonneg hp0 _)])
  have hs_cq : Summable (fun m : ℕ => c (m + 1) * (1 - p) ^ (m + 1)) :=
    Summable.of_abs (hsq.congr fun m => by rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 _)])
  refine ⟨hdiff_summ, ?_⟩
  have hsub := hhsp.sub hhsq
  have hlim_eq : (∑' m : ℕ, c (m + 1) * p ^ (m + 1)) -
      (∑' m : ℕ, c (m + 1) * (1 - p) ^ (m + 1)) =
      ∑' m : ℕ, c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1)) := by
    rw [← hs_cp.tsum_sub hs_cq]
    congr 1; ext m; ring
  rw [hlim_eq] at hsub
  refine hsub.congr_fun fun k => ?_
  ring

-- Part 1: Parent arxiv-2602.05622 verbatim
lemma part1_parent :
    ∀ (p α τ : ℝ), 0 < p → p < 1 → 1 - α ≤ p → p ≤ α → α < 1 → 0 < τ →
      HasSum (fun n : ℕ =>
        τ * (p ^ (n + 1) * (1 - p) - (1 - p) ^ (n + 1) * p) * (harmonic (n + 1) : ℝ))
        (τ * Real.log (p / (1 - p))) ∧
      HasSum (fun n : ℕ => p ^ (n + 1) + (1 - p) ^ (n + 1))
        (p / (1 - p) + (1 - p) / p) ∧
      1 + (p / (1 - p) + (1 - p) / p) ≤ 1 + 1 / (1 - α) := by
  intro p α τ hp0 hp1 hpl hpu hα1 hτ
  have hα0 : 0 < α := lt_of_lt_of_le hp0 hpu
  let c : ℕ → ℝ := fun m => if m = 0 then 0 else 1 / (m : ℝ)
  have hc_bd : ∀ m : ℕ, |c (m + 1)| ≤ 1 * (1 : ℝ) ^ (m + 1) := by
    intro m; simp only [c, Nat.succ_ne_zero, ↓reduceIte, one_pow, mul_one,
      Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  have habel := (hasSum_abel_run_length (c := c) (C := 1) (ρc := 1) (α := α) (p := p)
    zero_le_one zero_le_one hα0 hα1 (by rw [mul_one]; exact hα1) hpl hpu hc_bd).2
  have hlog : ∀ r : ℝ, 0 < r → r < 1 →
      HasSum (fun m : ℕ => r ^ (m + 1) / ((m : ℝ) + 1)) (-Real.log (1 - r)) := by
    intro r hr0 hr1
    exact Real.hasSum_pow_div_log_of_abs_lt_one (show |r| < 1 by rwa [abs_of_pos hr0])
  have hlp := (hlog p hp0 hp1).sub (hlog (1 - p) (by linarith) (by linarith))
  have htsum_eq : ∑' m : ℕ, c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1)) =
      Real.log (p / (1 - p)) := by
    have hlog_eq : -Real.log (1 - p) - -Real.log (1 - (1 - p)) = Real.log (p / (1 - p)) := by
      rw [show 1 - (1 - p) = p by ring, Real.log_div hp0.ne' (show 1 - p ≠ 0 by linarith)]; ring
    rw [hlog_eq] at hlp
    refine (hlp.congr_fun fun m => ?_).tsum_eq
    simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
  rw [htsum_eq] at habel
  have h1 := habel.mul_left τ
  have h1' : HasSum (fun n : ℕ =>
      τ * (p ^ (n + 1) * (1 - p) - (1 - p) ^ (n + 1) * p) * (harmonic (n + 1) : ℝ))
      (τ * Real.log (p / (1 - p))) := by
    refine h1.congr_fun fun n => ?_
    have hpc : partialCoef c (n + 1) = (harmonic (n + 1) : ℝ) := by
      rw [harmonic_cast_eq]; unfold partialCoef
      apply Finset.sum_congr rfl; intro m _
      simp [c, Nat.cast_add, Nat.cast_one]
    rw [hpc]; ring
  have hgp : HasSum (fun n : ℕ => p ^ (n + 1)) (p / (1 - p)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hp0.le hp1).mul_left p
      |>.congr_fun fun n => by rw [pow_succ']
  have hgq : HasSum (fun n : ℕ => (1 - p) ^ (n + 1)) ((1 - p) / p) := by
    have h := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - p) (by linarith : 1 - p < 1)).mul_left (1 - p)
    rw [show 1 - (1 - p) = p by ring] at h
    simpa [div_eq_mul_inv] using h.congr_fun fun n => by rw [pow_succ']
  have h2 := hgp.add hgq
  have h3 : 1 + (p / (1 - p) + (1 - p) / p) ≤ 1 + 1 / (1 - α) := by
    have h1p : 0 < 1 - p := by linarith
    have h1α : 0 < 1 - α := by linarith
    have hbound : p / (1 - p) + (1 - p) / p ≤ 1 / (1 - α) := by
      rw [show p / (1 - p) + (1 - p) / p = (1 - 2 * p * (1 - p)) / (p * (1 - p)) by
        field_simp [hp0.ne', h1p.ne']; ring]
      rw [div_le_div_iff₀ (mul_pos hp0 h1p) h1α]
      have hfac : α * (1 - α) ≤ p * (1 - p) := by nlinarith [hpl, hpu]
      have hα_half : 1 / 2 ≤ α := by linarith
      have hkey : 0 ≤ (1 - α) ^ 2 * (2 * α - 1) := mul_nonneg (sq_nonneg _) (by linarith)
      have hstep : (3 - 2 * α) * (α * (1 - α)) - (1 - α) = (1 - α) ^ 2 * (2 * α - 1) := by ring
      have h3pos : 0 ≤ 3 - 2 * α := by linarith
      nlinarith [hfac, hkey, hstep, h3pos]
    linarith
  exact ⟨h1', h2, h3⟩

-- Part 2: General Theorem 3.6(i)
lemma part2_general_unbiased :
    ∀ (c : ℕ → ℝ) (C ρc α p τ : ℝ),
      0 ≤ C → 0 ≤ ρc → 0 < α → α < 1 → α * ρc < 1 →
      1 - α ≤ p → p ≤ α → 0 < τ →
      (∀ m : ℕ, |c (m + 1)| ≤ C * ρc ^ (m + 1)) →
      Summable (fun m : ℕ => |c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1))|) ∧
      HasSum (fun k : ℕ =>
        τ * (p ^ (k + 1) * (1 - p) - (1 - p) ^ (k + 1) * p) * partialCoef c (k + 1))
        (τ * ∑' m : ℕ, c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1))) := by
  intro c C ρc α p τ hC hρ hα0 hα1 hαρ hpl hpu hτ hc
  obtain ⟨hs, hh⟩ := hasSum_abel_run_length hC hρ hα0 hα1 hαρ hpl hpu hc
  exact ⟨hs, (hh.mul_left τ).congr_fun fun k => by ring⟩

private lemma partialCoef_abs_le {c : ℕ → ℝ} {C ρc : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρc) (hc : ∀ m : ℕ, |c (m + 1)| ≤ C * ρc ^ (m + 1)) (k : ℕ) :
    |partialCoef c (k + 1)| ≤ C * ((k : ℝ) + 1) * (max 1 ρc) ^ (k + 1) := by
  unfold partialCoef
  calc |∑ m ∈ Finset.range (k + 1), c (m + 1)|
      ≤ ∑ m ∈ Finset.range (k + 1), |c (m + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range (k + 1), C * (max 1 ρc) ^ (k + 1) := by
        apply Finset.sum_le_sum; intro m hm
        have hmk : m + 1 ≤ k + 1 := Finset.mem_range.mp hm
        calc |c (m + 1)| ≤ C * ρc ^ (m + 1) := hc m
          _ ≤ C * (max 1 ρc) ^ (m + 1) := by
              gcongr; exact le_max_right 1 ρc
          _ ≤ C * (max 1 ρc) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (le_max_left 1 ρc) hmk) hC
    _ = C * ((k : ℝ) + 1) * (max 1 ρc) ^ (k + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

-- Part 3: General Theorem 3.6(iii)
lemma part3_general_m2 :
    ∀ (c : ℕ → ℝ) (C ρc α p τ : ℝ),
      0 ≤ C → 0 ≤ ρc → 0 < α → α < 1 → α * (max 1 ρc) ^ 2 < 1 →
      1 - α ≤ p → p ≤ α → 0 < τ →
      (∀ m : ℕ, |c (m + 1)| ≤ C * ρc ^ (m + 1)) →
      let θ := α * (max 1 ρc) ^ 2
      Summable (fun k : ℕ =>
        τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (partialCoef c (k + 1)) ^ 2) ∧
      ∑' k : ℕ,
        τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (partialCoef c (k + 1)) ^ 2 ≤
        2 * C ^ 2 * θ * (1 + θ) / (1 - θ) ^ 3 * τ ^ 2 := by
  intro c C ρc α p τ hC hρ hα0 hα1 hθ1 hpl hpu hτ hc θ
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hdom : ∀ k : ℕ,
      τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (partialCoef c (k + 1)) ^ 2 ≤
      (2 * C ^ 2 * τ ^ 2) * (((k : ℝ) + 1) ^ 2 * θ ^ (k + 1)) := by
    intro k
    have hpk : p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p ≤ 2 * α ^ (k + 1) := by
      have h1 : p ^ (k + 1) * (1 - p) ≤ α ^ (k + 1) * 1 :=
        mul_le_mul (pow_le_pow_left₀ hp0 hpu _) (by linarith) hq0 (by positivity)
      have h2 : (1 - p) ^ (k + 1) * p ≤ α ^ (k + 1) * 1 :=
        mul_le_mul (pow_le_pow_left₀ hq0 (by linarith) _) (by linarith) hp0 (by positivity)
      linarith
    have hsk : (partialCoef c (k + 1)) ^ 2 ≤
        C ^ 2 * ((k : ℝ) + 1) ^ 2 * ((max 1 ρc) ^ 2) ^ (k + 1) := by
      have h := partialCoef_abs_le hC hρ hc k
      have hsq : |partialCoef c (k + 1)| ^ 2 ≤
          (C * ((k : ℝ) + 1) * (max 1 ρc) ^ (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      calc (partialCoef c (k + 1)) ^ 2
          ≤ (C * ((k : ℝ) + 1) * (max 1 ρc) ^ (k + 1)) ^ 2 := hsq
        _ = C ^ 2 * ((k : ℝ) + 1) ^ 2 * ((max 1 ρc) ^ 2) ^ (k + 1) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 1) 2]
    calc τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (partialCoef c (k + 1)) ^ 2
        ≤ τ ^ 2 * (2 * α ^ (k + 1)) * (C ^ 2 * ((k : ℝ) + 1) ^ 2 * ((max 1 ρc) ^ 2) ^ (k + 1)) := by
          gcongr
      _ = (2 * C ^ 2 * τ ^ 2) * (((k : ℝ) + 1) ^ 2 * θ ^ (k + 1)) := by
          dsimp only [θ]; rw [mul_pow]; ring
  have hgeom := (hasSum_geom_sq hθ0 hθ1).mul_left (2 * C ^ 2 * τ ^ 2)
  have hsumm : Summable (fun k : ℕ =>
      τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (partialCoef c (k + 1)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdom hgeom.summable
  refine ⟨hsumm, ?_⟩
  have hle := hsumm.tsum_le_tsum hdom hgeom.summable
  rw [hgeom.tsum_eq] at hle
  calc _ ≤ 2 * C ^ 2 * τ ^ 2 * (θ * (1 + θ) / (1 - θ) ^ 3) := hle
    _ = 2 * C ^ 2 * θ * (1 + θ) / (1 - θ) ^ 3 * τ ^ 2 := by ring

-- Helper: ∑_{j=1}^∞ j * e^{-j} = e / (e - 1)^2
private lemma hasSum_nat_exp_neg :
    HasSum (fun j : ℕ => (j : ℝ) * Real.exp (-(j : ℝ)))
      (Real.exp (-1) / (1 - Real.exp (-1)) ^ 2) := by
  have he0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hnorm : ‖Real.exp (-1)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg he0]
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  refine hs.congr_fun fun j => ?_
  rw [← Real.exp_nat_mul]; congr 1; congr 1; ring

-- Helper: numerical bounds on e^{-1}/(1-e^{-1}) and e^{-1}/(1-e^{-1})^2
private lemma exp_neg_one_coeffs :
    1 + 2 * (Real.exp (-1) / (1 - Real.exp (-1))) ≤ 2.2 ∧
    2 * (Real.exp (-1) / (1 - Real.exp (-1)) ^ 2) ≤ 1.9 := by
  have he_lo : (2.7 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    have hval : (2.7 : ℝ) ≤ ∑ i ∈ Finset.range 6, (1 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans hval hsum
  have he_hi : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have he_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hpos : 0 < Real.exp 1 := by linarith
  have hne : Real.exp 1 - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [he_inv]
    have hd : 1 - (Real.exp 1)⁻¹ = (Real.exp 1 - 1) / Real.exp 1 := by field_simp [hpos.ne']
    rw [hd, show (Real.exp 1)⁻¹ / ((Real.exp 1 - 1) / Real.exp 1) = 1 / (Real.exp 1 - 1) by
      field_simp [hpos.ne']]
    rw [show 1 + 2 * (1 / (Real.exp 1 - 1)) = (Real.exp 1 + 1) / (Real.exp 1 - 1) by
      field_simp [hne]; ring]
    rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [he_inv]
    have hd : (1 - (Real.exp 1)⁻¹) ^ 2 = (Real.exp 1 - 1) ^ 2 / Real.exp 1 ^ 2 := by
      field_simp [hpos.ne']
    rw [hd, show 2 * ((Real.exp 1)⁻¹ / ((Real.exp 1 - 1) ^ 2 / Real.exp 1 ^ 2)) =
        2 * Real.exp 1 / (Real.exp 1 - 1) ^ 2 by field_simp [hpos.ne']]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (2.7 - 1 : ℝ) ^ 2 ≤ (Real.exp 1 - 1) ^ 2 := by nlinarith
    linarith

private lemma logistic_log2_bound {wt : ℕ → ℝ} {α : ℝ} {k0 : ℕ}
    (hwt_nn : ∀ k : ℕ, 0 ≤ wt k) (hwt_sum : HasSum wt 1)
    (hwt_tail : ∀ N : ℕ, ∑' j : ℕ, wt (N + j) ≤ α ^ N)
    (hα_pos : 0 < α) (hk0_pos : 1 ≤ k0) (hα_pow_k0 : α ^ k0 ≤ Real.exp (-1))
    (hlog2_summ : Summable (fun k : ℕ => wt k * (Real.log ((k : ℝ) + 1)) ^ 2)) :
    ∑' k : ℕ, wt k * (Real.log ((k : ℝ) + 1)) ^ 2 ≤
      (1 + 2 * (Real.exp (-1) / (1 - Real.exp (-1)))) * (Real.log (k0 : ℝ)) ^ 2 +
      2 * (Real.exp (-1) / (1 - Real.exp (-1)) ^ 2) := by
  have he0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs_tail0 : HasSum (fun j : ℕ => Real.exp (-((j : ℝ) + 1)))
      (Real.exp (-1) / (1 - Real.exp (-1))) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one he0 he1).mul_left (Real.exp (-1))
      |>.congr_fun fun j => by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hs_tail1 : HasSum (fun j : ℕ => ((j : ℝ) + 1) * Real.exp (-((j : ℝ) + 1)))
      (Real.exp (-1) / (1 - Real.exp (-1)) ^ 2) := by
    have ht := (hasSum_nat_add_iff' 1).mpr hasSum_nat_exp_neg
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at ht
    simpa [Nat.cast_add, Nat.cast_one] using ht
  have hblock_le : ∀ j : ℕ,
      ∑ i ∈ Finset.range k0, wt (j * k0 + i) * (Real.log (((j * k0 + i : ℕ) : ℝ) + 1)) ^ 2 ≤
      if j = 0 then (Real.log (k0 : ℝ)) ^ 2
      else Real.exp (-(j : ℝ)) * (2 * (Real.log (k0 : ℝ)) ^ 2 + 2 * (j : ℝ)) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte, zero_mul, zero_add]
      calc ∑ i ∈ Finset.range k0, wt i * (Real.log ((i : ℝ) + 1)) ^ 2
          ≤ ∑ i ∈ Finset.range k0, wt i * (Real.log (k0 : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum; intro i hi
            apply mul_le_mul_of_nonneg_left _ (hwt_nn i)
            have hle_k0 : (i : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi)
            exact pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]))
              (Real.log_le_log (by positivity) hle_k0) 2
        _ = (∑ i ∈ Finset.range k0, wt i) * (Real.log (k0 : ℝ)) ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (Real.log (k0 : ℝ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            rw [← hwt_sum.tsum_eq]
            exact hwt_sum.summable.sum_le_tsum (Finset.range k0) (fun k _ => hwt_nn k)
        _ = (Real.log (k0 : ℝ)) ^ 2 := one_mul _
    · simp only [hj, ↓reduceIte]
      have hsum_wt : ∑ i ∈ Finset.range k0, wt (j * k0 + i) ≤ Real.exp (-(j : ℝ)) := by
        have hs_le : ∑ i ∈ Finset.range k0, wt (j * k0 + i) ≤ ∑' i : ℕ, wt (j * k0 + i) :=
          ((summable_nat_add_iff (j * k0)).mpr hwt_sum.summable).congr (fun i => by rw [add_comm])
            |>.sum_le_tsum (Finset.range k0) (fun i _ => hwt_nn _)
        have hpow : α ^ (j * k0) ≤ Real.exp (-(j : ℝ)) := by
          rw [mul_comm, pow_mul]
          calc (α ^ k0) ^ j ≤ (Real.exp (-1)) ^ j := pow_le_pow_left₀ (by positivity) hα_pow_k0 j
            _ = Real.exp (-(j : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        exact le_trans hs_le (le_trans (hwt_tail (j * k0)) hpow)
      calc ∑ i ∈ Finset.range k0, wt (j * k0 + i) * (Real.log (((j * k0 + i : ℕ) : ℝ) + 1)) ^ 2
          ≤ ∑ i ∈ Finset.range k0, wt (j * k0 + i) * (2 * (Real.log (k0 : ℝ)) ^ 2 + 2 * (j : ℝ)) := by
            apply Finset.sum_le_sum; intro i hi
            apply mul_le_mul_of_nonneg_left _ (hwt_nn _)
            have hle_prod : ((j * k0 + i : ℕ) : ℝ) + 1 ≤ ((j : ℝ) + 1) * (k0 : ℝ) := by
              have : j * k0 + i + 1 ≤ (j + 1) * k0 := by
                have := Finset.mem_range.mp hi; nlinarith
              exact_mod_cast this
            have hlg : Real.log (((j * k0 + i : ℕ) : ℝ) + 1) ≤
                Real.log (k0 : ℝ) + Real.log ((j : ℝ) + 1) := by
              calc Real.log (((j * k0 + i : ℕ) : ℝ) + 1)
                  ≤ Real.log (((j : ℝ) + 1) * (k0 : ℝ)) :=
                    Real.log_le_log (by positivity) hle_prod
                _ = Real.log ((j : ℝ) + 1) + Real.log (k0 : ℝ) :=
                    Real.log_mul (by positivity) (by positivity)
                _ = Real.log (k0 : ℝ) + Real.log ((j : ℝ) + 1) := add_comm _ _
            have hlgj : (Real.log ((j : ℝ) + 1)) ^ 2 ≤ (j : ℝ) := by
              have h := log_one_add_le_sqrt (j : ℝ) (by positivity)
              rw [add_comm] at h
              have hs := pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])) h 2
              rwa [Real.sq_sqrt (by positivity)] at hs
            have hsq1 : (Real.log (((j * k0 + i : ℕ) : ℝ) + 1)) ^ 2 ≤
                (Real.log (k0 : ℝ) + Real.log ((j : ℝ) + 1)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (j * k0 + i)])) hlg 2
            nlinarith [sq_nonneg (Real.log (k0 : ℝ) - Real.log ((j : ℝ) + 1))]
        _ = (∑ i ∈ Finset.range k0, wt (j * k0 + i)) * (2 * (Real.log (k0 : ℝ)) ^ 2 + 2 * (j : ℝ)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ Real.exp (-(j : ℝ)) * (2 * (Real.log (k0 : ℝ)) ^ 2 + 2 * (j : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_wt (by positivity)
  let B : ℝ := (1 + 2 * (Real.exp (-1) / (1 - Real.exp (-1)))) * (Real.log (k0 : ℝ)) ^ 2 +
    2 * (Real.exp (-1) / (1 - Real.exp (-1)) ^ 2)
  have hsum_le_B : ∀ n : ℕ, ∑ k ∈ Finset.range n, wt k * (Real.log ((k : ℝ) + 1)) ^ 2 ≤ B := by
    intro n
    have hsub : Finset.range n ⊆ Finset.range ((n + 1) * k0) :=
      Finset.range_mono (by nlinarith [hk0_pos])
    have h1 : ∑ k ∈ Finset.range n, wt k * (Real.log ((k : ℝ) + 1)) ^ 2 ≤
        ∑ k ∈ Finset.range ((n + 1) * k0), wt k * (Real.log ((k : ℝ) + 1)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => mul_nonneg (hwt_nn k) (sq_nonneg _))
    have hpart : ∀ M : ℕ,
        ∑ k ∈ Finset.range (M * k0), wt k * (Real.log ((k : ℝ) + 1)) ^ 2 =
        ∑ j ∈ Finset.range M,
          ∑ i ∈ Finset.range k0, wt (j * k0 + i) * (Real.log (((j * k0 + i : ℕ) : ℝ) + 1)) ^ 2 := by
      intro M
      induction M with
      | zero => simp
      | succ M ihM =>
        rw [show (M + 1) * k0 = M * k0 + k0 by ring, Finset.sum_range_add,
          Finset.sum_range_succ, ihM]
    rw [hpart (n + 1)] at h1
    have h3 : ∑ j ∈ Finset.range (n + 1),
        ∑ i ∈ Finset.range k0, wt (j * k0 + i) * (Real.log (((j * k0 + i : ℕ) : ℝ) + 1)) ^ 2 ≤
        (Real.log (k0 : ℝ)) ^ 2 +
        ∑ j ∈ Finset.range n,
          Real.exp (-((j : ℝ) + 1)) * (2 * (Real.log (k0 : ℝ)) ^ 2 + 2 * ((j : ℝ) + 1)) := by
      rw [Finset.sum_range_succ']
      rw [add_comm]
      simp only [zero_mul, zero_add]
      refine add_le_add (by simpa only [↓reduceIte, zero_mul, zero_add] using hblock_le 0)
        (Finset.sum_le_sum fun j _ => ?_)
      have hb := hblock_le (j + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hb
      simpa only [Nat.cast_add, Nat.cast_one] using hb
    have htail_bd : ∑ j ∈ Finset.range n,
        Real.exp (-((j : ℝ) + 1)) * (2 * (Real.log (k0 : ℝ)) ^ 2 + 2 * ((j : ℝ) + 1)) ≤
        2 * (Real.log (k0 : ℝ)) ^ 2 * (Real.exp (-1) / (1 - Real.exp (-1))) +
        2 * (Real.exp (-1) / (1 - Real.exp (-1)) ^ 2) := by
      have hrew : ∑ j ∈ Finset.range n,
          Real.exp (-((j : ℝ) + 1)) * (2 * (Real.log (k0 : ℝ)) ^ 2 + 2 * ((j : ℝ) + 1)) =
          2 * (Real.log (k0 : ℝ)) ^ 2 * (∑ j ∈ Finset.range n, Real.exp (-((j : ℝ) + 1))) +
          2 * (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * Real.exp (-((j : ℝ) + 1))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hrew]
      have hs0 := hs_tail0.summable.sum_le_tsum (Finset.range n) (fun j _ => (Real.exp_pos _).le)
      rw [hs_tail0.tsum_eq] at hs0
      have hs1 := hs_tail1.summable.sum_le_tsum (Finset.range n) (fun j _ => by positivity)
      rw [hs_tail1.tsum_eq] at hs1
      nlinarith [sq_nonneg (Real.log (k0 : ℝ))]
    dsimp only [B]; linarith
  exact hlog2_summ.tsum_le_of_sum_range_le hsum_le_B

private lemma log_three_le_11 : Real.log 3 ≤ 1.1 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.1) 6
  have hval : (3 : ℝ) ≤ ∑ i ∈ Finset.range 6, (1.1 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc Real.log 3 ≤ Real.log (Real.exp 1.1) := Real.log_le_log (by norm_num) (le_trans hval hsum)
    _ = 1.1 := Real.log_exp 1.1

private lemma part4_combine {κ τ α : ℝ} {wt : ℕ → ℝ} {k0 : ℕ}
    (hκ : 0 ≤ κ) (hα_pos : 0 < α) (hα_lt1 : α < 1)
    (hwt_nn : ∀ k : ℕ, 0 ≤ wt k) (hwt_sum : HasSum wt 1)
    (hwt_tail : ∀ N : ℕ, ∑' j : ℕ, wt (N + j) ≤ α ^ N)
    (hwt_le_α : ∀ k : ℕ, wt k ≤ α ^ (k + 1))
    (hk0_pos : 1 ≤ k0) (hα_pow_k0 : α ^ k0 ≤ Real.exp (-1))
    (hlog_k0 : Real.log (k0 : ℝ) ≤ 1.1 * (1 + κ)) :
    Summable (fun k : ℕ => τ ^ 2 * wt k * (harmonic (k + 1) : ℝ) ^ 2) ∧
    ∑' k : ℕ, τ ^ 2 * wt k * (harmonic (k + 1) : ℝ) ^ 2 ≤ 13 * τ ^ 2 * (1 + κ) ^ 2 := by
  have hlog2_dom : ∀ k : ℕ,
      wt k * (harmonic (k + 1) : ℝ) ^ 2 ≤ 2 * wt k + 2 * (wt k * (Real.log ((k : ℝ) + 1)) ^ 2) := by
    intro k
    have hh := harmonic_le_one_add_log (k + 1) (by omega)
    have hnn : 0 ≤ (harmonic (k + 1) : ℝ) := by rw [harmonic_cast_eq]; positivity
    push_cast at hh
    have hsq : (harmonic (k + 1) : ℝ) ^ 2 ≤ 2 + 2 * (Real.log ((k : ℝ) + 1)) ^ 2 := by
      nlinarith [sq_nonneg (1 - Real.log ((k : ℝ) + 1))]
    calc wt k * (harmonic (k + 1) : ℝ) ^ 2
        ≤ wt k * (2 + 2 * (Real.log ((k : ℝ) + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hwt_nn k)
      _ = 2 * wt k + 2 * (wt k * (Real.log ((k : ℝ) + 1)) ^ 2) := by ring
  have hlog2_summ : Summable (fun k : ℕ => wt k * (Real.log ((k : ℝ) + 1)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hwt_nn k) (sq_nonneg _)) (fun k => ?_)
      ((summable_poly_geom 1 hα_pos.le hα_lt1).mul_left α)
    have hlog_sq : (Real.log ((k : ℝ) + 1)) ^ 2 ≤ (k : ℝ) + 1 := by
      have h := log_one_add_le_sqrt (k : ℝ) (by positivity)
      rw [add_comm] at h
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) h 2
      rw [Real.sq_sqrt (by positivity)] at hsq; linarith
    calc wt k * (Real.log ((k : ℝ) + 1)) ^ 2
        ≤ α ^ (k + 1) * ((k : ℝ) + 1) :=
          mul_le_mul (hwt_le_α k) hlog_sq (sq_nonneg _) (by positivity)
      _ = α * (((k : ℝ) + 1) ^ 1 * α ^ k) := by rw [pow_succ, pow_one]; ring
  have hmaj_summ : Summable (fun k : ℕ => 2 * wt k + 2 * (wt k * (Real.log ((k : ℝ) + 1)) ^ 2)) :=
    (hwt_sum.summable.mul_left 2).add (hlog2_summ.mul_left 2)
  have hmain_summ : Summable (fun k : ℕ => wt k * (harmonic (k + 1) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hwt_nn k) (sq_nonneg _)) hlog2_dom hmaj_summ
  refine ⟨(hmain_summ.mul_left (τ ^ 2)).congr (fun k => by ring), ?_⟩
  have hlog2_bd := logistic_log2_bound hwt_nn hwt_sum hwt_tail hα_pos hk0_pos hα_pow_k0 hlog2_summ
  obtain ⟨hcoef1, hcoef2⟩ := exp_neg_one_coeffs
  have hts_eq : ∑' k : ℕ, τ ^ 2 * wt k * (harmonic (k + 1) : ℝ) ^ 2 =
      τ ^ 2 * ∑' k : ℕ, wt k * (harmonic (k + 1) : ℝ) ^ 2 := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  rw [hts_eq]
  have hstep1 : ∑' k : ℕ, wt k * (harmonic (k + 1) : ℝ) ^ 2 ≤
      2 + 2 * ∑' k : ℕ, wt k * (Real.log ((k : ℝ) + 1)) ^ 2 := by
    calc ∑' k : ℕ, wt k * (harmonic (k + 1) : ℝ) ^ 2
        ≤ ∑' k : ℕ, (2 * wt k + 2 * (wt k * (Real.log ((k : ℝ) + 1)) ^ 2)) :=
          hmain_summ.tsum_le_tsum hlog2_dom hmaj_summ
      _ = (∑' k : ℕ, 2 * wt k) + ∑' k : ℕ, 2 * (wt k * (Real.log ((k : ℝ) + 1)) ^ 2) :=
          (hwt_sum.summable.mul_left 2).tsum_add (hlog2_summ.mul_left 2)
      _ = 2 * (∑' k : ℕ, wt k) + 2 * ∑' k : ℕ, wt k * (Real.log ((k : ℝ) + 1)) ^ 2 := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = 2 + 2 * ∑' k : ℕ, wt k * (Real.log ((k : ℝ) + 1)) ^ 2 := by
          rw [hwt_sum.tsum_eq, mul_one]
  have hlog2_sq : (Real.log (k0 : ℝ)) ^ 2 ≤ 1.21 * (1 + κ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hk0_pos)) hlog_k0 2
    linarith [show (1.1 * (1 + κ)) ^ 2 = 1.21 * (1 + κ) ^ 2 by ring]
  have hlog2_num : ∑' k : ℕ, wt k * (Real.log ((k : ℝ) + 1)) ^ 2 ≤
      2.2 * (1.21 * (1 + κ) ^ 2) + 1.9 := by
    calc ∑' k : ℕ, wt k * (Real.log ((k : ℝ) + 1)) ^ 2
        ≤ (1 + 2 * (Real.exp (-1) / (1 - Real.exp (-1)))) * (Real.log (k0 : ℝ)) ^ 2 +
            2 * (Real.exp (-1) / (1 - Real.exp (-1)) ^ 2) := hlog2_bd
      _ ≤ 2.2 * (1.21 * (1 + κ) ^ 2) + 1.9 :=
          add_le_add (mul_le_mul hcoef1 hlog2_sq (sq_nonneg _) (by norm_num)) hcoef2
  have hinner : 2 + 2 * ∑' k : ℕ, wt k * (Real.log ((k : ℝ) + 1)) ^ 2 ≤ 13 * (1 + κ) ^ 2 := by
    linarith [hstep1, hlog2_num, show 1 ≤ (1 + κ) ^ 2 by nlinarith]
  calc τ ^ 2 * ∑' k : ℕ, wt k * (harmonic (k + 1) : ℝ) ^ 2
      ≤ τ ^ 2 * (13 * (1 + κ) ^ 2) := mul_le_mul_of_nonneg_left (le_trans hstep1 hinner) (sq_nonneg τ)
    _ = 13 * τ ^ 2 * (1 + κ) ^ 2 := by ring

-- Part 4: Logistic Theorem 3.6(iii) with explicit bound 13 τ^2 (1 + κ)^2
lemma part4_logistic_m2 :
    ∀ (κ p τ : ℝ), 0 ≤ κ →
      let α := logistic κ
      1 - α ≤ p → p ≤ α → 0 < τ →
      Summable (fun k : ℕ =>
        τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (harmonic (k + 1) : ℝ) ^ 2) ∧
      ∑' k : ℕ,
        τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (harmonic (k + 1) : ℝ) ^ 2 ≤
        13 * τ ^ 2 * (1 + κ) ^ 2 := by
  intro κ p τ hκ α hpl hpu _hτ
  have hα_pos : 0 < α := by unfold α logistic; positivity
  have hα_lt1 : α < 1 := by
    unfold α logistic
    rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-κ)]
  have hp0 : 0 ≤ p := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  have hp1 : p < 1 := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have h1p_le : 1 - p ≤ α := by linarith
  let wt : ℕ → ℝ := fun k => p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p
  have hwt_nn : ∀ k : ℕ, 0 ≤ wt k := fun k => by dsimp only [wt]; positivity
  have hwt_sum : HasSum wt 1 := by
    have h1 := (hasSum_geom_tail hp0 hp1 0).mul_left 1
    have h2 := (hasSum_geom_tail hq0 hq1 0).mul_left 1
    simp only [zero_add, pow_one, one_mul] at h1 h2
    have ha := h1.add h2
    rw [show p + (1 - p) = 1 by ring] at ha
    refine ha.congr_fun fun k => ?_
    dsimp only [wt]; ring
  have hwt_tail : ∀ N : ℕ, ∑' j : ℕ, wt (N + j) ≤ α ^ N := by
    intro N
    have h1 := hasSum_geom_tail hp0 hp1 N
    have h2 : HasSum (fun j : ℕ => (1 - p) ^ (N + j + 1) * p) ((1 - p) ^ (N + 1)) := by
      simpa [show 1 - (1 - p) = p by ring] using hasSum_geom_tail hq0 hq1 N
    have ha := h1.add h2
    have hts : ∑' j : ℕ, wt (N + j) = p ^ (N + 1) + (1 - p) ^ (N + 1) := by
      refine (ha.congr_fun fun j => ?_).tsum_eq
      dsimp only [wt]
    rw [hts]
    calc p ^ (N + 1) + (1 - p) ^ (N + 1)
        = p ^ N * p + (1 - p) ^ N * (1 - p) := by rw [pow_succ, pow_succ]
      _ ≤ α ^ N * p + α ^ N * (1 - p) :=
          add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0 hpu N) hp0)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 h1p_le N) hq0)
      _ = α ^ N := by ring
  have hwt_le_α : ∀ k : ℕ, wt k ≤ α ^ (k + 1) := by
    intro k; dsimp only [wt]
    calc p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p
        ≤ α ^ (k + 1) * (1 - p) + α ^ (k + 1) * p :=
          add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0 hpu _) hq0)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 h1p_le _) hp0)
      _ = α ^ (k + 1) := by ring
  have hk0_ge : 1 / (1 - α) ≤ (⌈1 / (1 - α)⌉₊ : ℝ) := Nat.le_ceil _
  have h1α_eq : 1 / (1 - α) = 1 + Real.exp κ := by
    unfold α logistic
    rw [Real.exp_neg κ]; field_simp [(Real.exp_pos κ).ne']; ring
  have hk0_pos : 1 ≤ ⌈1 / (1 - α)⌉₊ := by
    have : (1 : ℝ) < (⌈1 / (1 - α)⌉₊ : ℝ) := by linarith [Real.exp_pos κ, h1α_eq, hk0_ge]
    exact_mod_cast this.le
  have hα_pow_k0 : α ^ ⌈1 / (1 - α)⌉₊ ≤ Real.exp (-1) := by
    have h1 : α ≤ Real.exp (-(1 - α)) := by linarith [Real.add_one_le_exp (-(1 - α))]
    calc α ^ ⌈1 / (1 - α)⌉₊ ≤ (Real.exp (-(1 - α))) ^ ⌈1 / (1 - α)⌉₊ :=
          pow_le_pow_left₀ hα_pos.le h1 _
      _ = Real.exp (-((⌈1 / (1 - α)⌉₊ : ℝ)) * (1 - α)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          have := (div_le_iff₀ (show 0 < 1 - α by linarith)).mp hk0_ge
          linarith
  have hlog_k0 : Real.log (⌈1 / (1 - α)⌉₊ : ℝ) ≤ 1.1 * (1 + κ) := by
    have hk0_le : (⌈1 / (1 - α)⌉₊ : ℝ) ≤ 3 * Real.exp κ := by
      linarith [h1α_eq, Nat.ceil_lt_add_one (show 0 ≤ 1 / (1 - α) by positivity), Real.one_le_exp hκ]
    calc Real.log (⌈1 / (1 - α)⌉₊ : ℝ) ≤ Real.log (3 * Real.exp κ) :=
          Real.log_le_log (by positivity) hk0_le
      _ = Real.log 3 + κ := by rw [Real.log_mul (by norm_num) (Real.exp_pos κ).ne', Real.log_exp]
      _ ≤ 1.1 * (1 + κ) := by linarith [log_three_le_11, hκ]
  exact part4_combine (τ := τ) (wt := wt) (k0 := ⌈1 / (1 - α)⌉₊)
    hκ hα_pos hα_lt1 hwt_nn hwt_sum hwt_tail hwt_le_α hk0_pos hα_pow_k0 hlog_k0

-- Part 5: Theorem 3.6(iv) higher moments
lemma part5_moments :
    (∀ (c : ℕ → ℝ) (C ρc α p τ q : ℝ),
      0 ≤ C → 0 ≤ ρc → 0 < α → α < 1 → 0 ≤ q → α * (max 1 ρc) ^ q < 1 →
      1 - α ≤ p → p ≤ α → 0 < τ →
      (∀ m : ℕ, |c (m + 1)| ≤ C * ρc ^ (m + 1)) →
      Summable (fun k : ℕ =>
        (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * |τ * partialCoef c (k + 1)| ^ q)) ∧
    (∀ (p τ q : ℝ), 0 < p → p < 1 → 0 < τ → 0 ≤ q →
      Summable (fun k : ℕ =>
        (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * |τ * (harmonic (k + 1) : ℝ)| ^ q)) := by
  refine ⟨?_, ?_⟩
  · intro c C ρc α p τ q hC hρ hα0 hα1 hq0 hθ1 hpl hpu hτ hc
    have hp0 : 0 ≤ p := by linarith
    have hq_nn : 0 ≤ 1 - p := by linarith
    let θ := α * (max 1 ρc) ^ q
    have hθ0 : 0 ≤ θ := by positivity
    let N : ℕ := ⌈q⌉₊
    have hqN : q ≤ (N : ℝ) := Nat.le_ceil q
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_poly_geom N hθ0 hθ1).mul_left ((τ * C * max 1 ρc) ^ q * α * (max 1 ρc) ^ q))
    have hwt : p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p ≤ α ^ (k + 1) := by
      calc p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p
          ≤ α ^ (k + 1) * (1 - p) + α ^ (k + 1) * p := by gcongr; linarith
        _ = α ^ (k + 1) := by ring
    have hsk : |τ * partialCoef c (k + 1)| ≤
        (τ * C) * ((k : ℝ) + 1) * (max 1 ρc) ^ (k + 1) := by
      rw [abs_mul, abs_of_pos hτ]
      calc τ * |partialCoef c (k + 1)|
          ≤ τ * (C * ((k : ℝ) + 1) * (max 1 ρc) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left (partialCoef_abs_le hC hρ hc k) hτ.le
        _ = (τ * C) * ((k : ℝ) + 1) * (max 1 ρc) ^ (k + 1) := by ring
    have hpow : |τ * partialCoef c (k + 1)| ^ q ≤
        (τ * C) ^ q * ((k : ℝ) + 1) ^ N * ((max 1 ρc) ^ q) ^ (k + 1) := by
      have h1 := Real.rpow_le_rpow (abs_nonneg _) hsk hq0
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at h1
      have hkpow : ((k : ℝ) + 1) ^ q ≤ ((k : ℝ) + 1) ^ N := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) ≤ k by positivity]) hqN
      have hrpow : ((max 1 ρc) ^ (k + 1)) ^ q = ((max 1 ρc) ^ q) ^ (k + 1) := by
        rw [← Real.rpow_natCast (max 1 ρc), ← Real.rpow_mul (le_trans zero_le_one (le_max_left 1 ρc)),
          mul_comm, Real.rpow_mul (le_trans zero_le_one (le_max_left 1 ρc)), Real.rpow_natCast]
      rw [hrpow] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkpow (by positivity)) (by positivity))
    have hge1 : (1 : ℝ) ≤ max 1 ρc := le_max_left 1 ρc
    have hfac_ge1 : (1 : ℝ) ≤ (max 1 ρc) ^ q := Real.one_le_rpow hge1 hq0
    calc (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * |τ * partialCoef c (k + 1)| ^ q
        ≤ α ^ (k + 1) * ((τ * C) ^ q * ((k : ℝ) + 1) ^ N * ((max 1 ρc) ^ q) ^ (k + 1)) :=
          mul_le_mul hwt hpow (by positivity) (by positivity)
      _ = (τ * C) ^ q * θ * (((k : ℝ) + 1) ^ N * θ ^ k) := by
          dsimp only [θ]; rw [pow_succ, pow_succ, mul_pow]; ring
      _ ≤ (τ * C * max 1 ρc) ^ q * α * (max 1 ρc) ^ q * (((k : ℝ) + 1) ^ N * θ ^ k) := by
          rw [Real.mul_rpow (show 0 ≤ τ * C by positivity) (show 0 ≤ max 1 ρc by positivity)]
          have h1 : (τ * C) ^ q ≤ (τ * C) ^ q * (max 1 ρc) ^ q :=
            le_mul_of_one_le_right (by positivity) hfac_ge1
          have h2 : (τ * C) ^ q * θ ≤ (τ * C) ^ q * (max 1 ρc) ^ q * α * (max 1 ρc) ^ q := by
            dsimp only [θ]; nlinarith [hα0, hfac_ge1, show (0 : ℝ) ≤ (τ * C) ^ q by positivity]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · intro p τ q hp0 hp1 hτ hq0
    let α : ℝ := max p (1 - p)
    have hα0 : 0 < α := lt_of_lt_of_le hp0 (le_max_left _ _)
    have hα1 : α < 1 := max_lt hp1 (by linarith)
    let N : ℕ := ⌈q⌉₊
    have hqN : q ≤ (N : ℝ) := Nat.le_ceil q
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_poly_geom N hα0.le hα1).mul_left (τ ^ q * α))
    have hwt : p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p ≤ α ^ (k + 1) := by
      calc p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p
          ≤ α ^ (k + 1) * (1 - p) + α ^ (k + 1) * p := by
            gcongr; exact le_max_left _ _; exact le_max_right _ _
        _ = α ^ (k + 1) := by ring
    have hh_le : (harmonic (k + 1) : ℝ) ≤ (k : ℝ) + 1 := by
      rw [harmonic_cast_eq]
      calc ∑ m ∈ Finset.range (k + 1), (1 : ℝ) / ((m : ℝ) + 1)
          ≤ ∑ _m ∈ Finset.range (k + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun m _ =>
              div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ m by positivity]) (by positivity)
        _ = (k : ℝ) + 1 := by simp [Nat.cast_add, Nat.cast_one]
    have hpow : |τ * (harmonic (k + 1) : ℝ)| ^ q ≤ τ ^ q * ((k : ℝ) + 1) ^ N := by
      have hhnn : 0 ≤ (harmonic (k + 1) : ℝ) := by rw [harmonic_cast_eq]; positivity
      rw [abs_mul, abs_of_pos hτ, abs_of_nonneg hhnn, Real.mul_rpow hτ.le hhnn]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (harmonic (k + 1) : ℝ) ^ q
          ≤ ((k : ℝ) + 1) ^ q := Real.rpow_le_rpow hhnn hh_le hq0
        _ ≤ ((k : ℝ) + 1) ^ N := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) ≤ k by positivity]) hqN
    calc (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * |τ * (harmonic (k + 1) : ℝ)| ^ q
        ≤ α ^ (k + 1) * (τ ^ q * ((k : ℝ) + 1) ^ N) :=
          mul_le_mul hwt hpow (by positivity) (by positivity)
      _ = τ ^ q * α * (((k : ℝ) + 1) ^ N * α ^ k) := by rw [pow_succ]; ring

-- Part 6: Prefix-product identity eq:prefixproduct and logistic smoothness constant c_σ ≤ e^2 / 4
lemma part6_prefix_and_logistic :
    (∀ (m n : ℕ) (p : ℝ), 1 ≤ m → 1 ≤ n →
      let L := max m n
      (∀ b : Fin L → Bool,
        (prefA L m b - prefB L m b) * (prefA L n b - prefB L n b) =
          prefA L L b + prefB L L b) ∧
      ∑ b : Fin L → Bool, bernWeight L p b *
          ((prefA L m b - prefB L m b) * (prefA L n b - prefB L n b)) =
        p ^ L + (1 - p) ^ L) ∧
    (∀ (t s : ℝ), |s - t| ≤ 1 →
      (deriv logistic s) ^ 2 / (logistic t * (1 - logistic t)) ≤ Real.exp 2 / 4) := by
  refine ⟨?_, ?_⟩
  · intro m n p hm hn L
    have hpt : ∀ b : Fin L → Bool,
        (prefA L m b - prefB L m b) * (prefA L n b - prefB L n b) =
          prefA L L b + prefB L L b := by
      intro b
      have h0L : (0 : ℕ) < L := lt_of_lt_of_le (by omega) (le_max_left m n)
      by_cases hA : ∀ i : Fin L, b i = true
      · have hAm : prefA L m b = 1 := by unfold prefA; rw [if_pos (fun i _ => hA i)]
        have hAn : prefA L n b = 1 := by unfold prefA; rw [if_pos (fun i _ => hA i)]
        have hAL : prefA L L b = 1 := by unfold prefA; rw [if_pos (fun i _ => hA i)]
        have hBm : prefB L m b = 0 := by
          unfold prefB; rw [if_neg]; push Not
          exact ⟨⟨0, h0L⟩, hm, by simp [hA ⟨0, h0L⟩]⟩
        have hBn : prefB L n b = 0 := by
          unfold prefB; rw [if_neg]; push Not
          exact ⟨⟨0, h0L⟩, hn, by simp [hA ⟨0, h0L⟩]⟩
        have hBL : prefB L L b = 0 := by
          unfold prefB; rw [if_neg]; push Not
          exact ⟨⟨0, h0L⟩, h0L, by simp [hA ⟨0, h0L⟩]⟩
        rw [hAm, hAn, hAL, hBm, hBn, hBL]; norm_num
      · by_cases hB : ∀ i : Fin L, b i = false
        · have hBm : prefB L m b = 1 := by unfold prefB; rw [if_pos (fun i _ => hB i)]
          have hBn : prefB L n b = 1 := by unfold prefB; rw [if_pos (fun i _ => hB i)]
          have hBL : prefB L L b = 1 := by unfold prefB; rw [if_pos (fun i _ => hB i)]
          have hAm : prefA L m b = 0 := by
            unfold prefA; rw [if_neg]; push Not
            exact ⟨⟨0, h0L⟩, hm, by simp [hB ⟨0, h0L⟩]⟩
          have hAn : prefA L n b = 0 := by
            unfold prefA; rw [if_neg]; push Not
            exact ⟨⟨0, h0L⟩, hn, by simp [hB ⟨0, h0L⟩]⟩
          have hAL : prefA L L b = 0 := by
            unfold prefA; rw [if_neg]; push Not
            exact ⟨⟨0, h0L⟩, h0L, by simp [hB ⟨0, h0L⟩]⟩
          rw [hAm, hAn, hAL, hBm, hBn, hBL]; norm_num
        · have hAL : prefA L L b = 0 := by
            unfold prefA; rw [if_neg]; intro h; exact hA (fun i => h i i.isLt)
          have hBL : prefB L L b = 0 := by
            unfold prefB; rw [if_neg]; intro h; exact hB (fun i => h i i.isLt)
          push Not at hA hB
          obtain ⟨iA, hiA⟩ := hA
          obtain ⟨iB, hiB⟩ := hB
          have hcases : (iA.val < m ∨ iA.val < n) ∧ (iB.val < m ∨ iB.val < n) :=
            ⟨lt_max_iff.mp iA.isLt, lt_max_iff.mp iB.isLt⟩
          rw [hAL, hBL, add_zero]
          have hAB : prefA L m b * prefA L n b = 0 := by
            rcases hcases.1 with h1 | h1
            · have : prefA L m b = 0 := by
                unfold prefA; rw [if_neg]; intro h; exact hiA (h iA h1)
              rw [this, zero_mul]
            · have : prefA L n b = 0 := by
                unfold prefA; rw [if_neg]; intro h; exact hiA (h iA h1)
              rw [this, mul_zero]
          have hBB : prefB L m b * prefB L n b = 0 := by
            rcases hcases.2 with h1 | h1
            · have : prefB L m b = 0 := by
                unfold prefB; rw [if_neg]; intro h; exact hiB (h iB h1)
              rw [this, zero_mul]
            · have : prefB L n b = 0 := by
                unfold prefB; rw [if_neg]; intro h; exact hiB (h iB h1)
              rw [this, mul_zero]
          have hA_B : prefA L m b * prefB L n b = 0 := by
            by_cases hm0 : b ⟨0, h0L⟩ = true
            · have : prefB L n b = 0 := by
                unfold prefB; rw [if_neg]; intro h; have := h ⟨0, h0L⟩ hn; simp [hm0] at this
              rw [this, mul_zero]
            · have : prefA L m b = 0 := by
                unfold prefA; rw [if_neg]; intro h; exact hm0 (h ⟨0, h0L⟩ hm)
              rw [this, zero_mul]
          have hB_A : prefB L m b * prefA L n b = 0 := by
            by_cases hm0 : b ⟨0, h0L⟩ = true
            · have : prefB L m b = 0 := by
                unfold prefB; rw [if_neg]; intro h; have := h ⟨0, h0L⟩ hm; simp [hm0] at this
              rw [this, zero_mul]
            · have : prefA L n b = 0 := by
                unfold prefA; rw [if_neg]; intro h; exact hm0 (h ⟨0, h0L⟩ hn)
              rw [this, mul_zero]
          linarith
    refine ⟨hpt, ?_⟩
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have hsumA : ∑ b : Fin L → Bool, bernWeight L p b * prefA L L b = p ^ L := by
      let bT : Fin L → Bool := fun _ => true
      have hsingle : ∑ b : Fin L → Bool, bernWeight L p b * prefA L L b = bernWeight L p bT := by
        rw [Finset.sum_eq_single bT]
        · have : prefA L L bT = 1 := by unfold prefA; rw [if_pos (fun _ _ => rfl)]
          rw [this, mul_one]
        · intro b _ hb
          have : prefA L L b = 0 := by
            unfold prefA; rw [if_neg]; intro h
            exact hb (funext fun i => h i i.isLt)
          rw [this, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsingle]; unfold bernWeight; simp [bT]
    have hsumB : ∑ b : Fin L → Bool, bernWeight L p b * prefB L L b = (1 - p) ^ L := by
      let bF : Fin L → Bool := fun _ => false
      have hsingle : ∑ b : Fin L → Bool, bernWeight L p b * prefB L L b = bernWeight L p bF := by
        rw [Finset.sum_eq_single bF]
        · have : prefB L L bF = 1 := by unfold prefB; rw [if_pos (fun _ _ => rfl)]
          rw [this, mul_one]
        · intro b _ hb
          have : prefB L L b = 0 := by
            unfold prefB; rw [if_neg]; intro h
            exact hb (funext fun i => h i i.isLt)
          rw [this, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsingle]; unfold bernWeight; simp [bF]
    rw [hsumA, hsumB]
  · intro t s hst
    have hderiv_log : deriv logistic s = logistic s * (1 - logistic s) := by
      have hd : HasDerivAt logistic (logistic s * (1 - logistic s)) s := by
        unfold logistic
        have he : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-s)) s := by
          have hl : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
          simpa using hl.exp.const_add 1
        have hinv := (hasDerivAt_const s (1 : ℝ)).div he (by positivity)
        refine hinv.congr_deriv ?_
        have hd_pos : 0 < 1 + Real.exp (-s) := by positivity
        field_simp [hd_pos.ne']; ring
      exact hd.deriv
    rw [hderiv_log]
    have hls_pos : 0 < logistic s := by unfold logistic; positivity
    have hls_lt1 : logistic s < 1 := by
      unfold logistic; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-s)]
    have hlt_pos : 0 < logistic t := by unfold logistic; positivity
    have hlt_lt1 : logistic t < 1 := by
      unfold logistic; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-t)]
    have h1ms : logistic s * (1 - logistic s) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (logistic s - 1 / 2)]
    have hr1 : logistic s / logistic t ≤ Real.exp 1 := by
      unfold logistic
      have hst_hi : s - t ≤ 1 := (abs_le.mp hst).2
      rw [show (1 / (1 + Real.exp (-s))) / (1 / (1 + Real.exp (-t))) =
          (1 + Real.exp (-t)) / (1 + Real.exp (-s)) by
        field_simp [show 0 < 1 + Real.exp (-s) by positivity |>.ne',
          show 0 < 1 + Real.exp (-t) by positivity |>.ne']]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have h2 : Real.exp (-t) ≤ Real.exp 1 * Real.exp (-s) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [hst_hi]
      linarith
    have hr2 : (1 - logistic s) / (1 - logistic t) ≤ Real.exp 1 := by
      unfold logistic
      have hst_hi : t - s ≤ 1 := by linarith [(abs_le.mp hst).1]
      have h1_s : 1 - 1 / (1 + Real.exp (-s)) = Real.exp (-s) / (1 + Real.exp (-s)) := by
        field_simp [show 0 < 1 + Real.exp (-s) by positivity |>.ne']; ring
      have h1_t : 1 - 1 / (1 + Real.exp (-t)) = Real.exp (-t) / (1 + Real.exp (-t)) := by
        field_simp [show 0 < 1 + Real.exp (-t) by positivity |>.ne']; ring
      rw [h1_s, h1_t, show (Real.exp (-s) / (1 + Real.exp (-s))) / (Real.exp (-t) / (1 + Real.exp (-t))) =
          (1 + Real.exp t) / (1 + Real.exp s) by
        rw [Real.exp_neg, Real.exp_neg]
        field_simp [(Real.exp_pos s).ne', (Real.exp_pos t).ne',
          show 0 < 1 + (Real.exp s)⁻¹ by positivity |>.ne',
          show 0 < 1 + (Real.exp t)⁻¹ by positivity |>.ne']; ring]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have h2 : Real.exp t ≤ Real.exp 1 * Real.exp s := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [hst_hi]
      linarith
    have hsplit : (logistic s * (1 - logistic s)) ^ 2 / (logistic t * (1 - logistic t)) =
        (logistic s * (1 - logistic s)) * (logistic s / logistic t) *
        ((1 - logistic s) / (1 - logistic t)) := by
      field_simp [hlt_pos.ne', show 1 - logistic t ≠ 0 by linarith]
    rw [hsplit]
    calc (logistic s * (1 - logistic s)) * (logistic s / logistic t) *
          ((1 - logistic s) / (1 - logistic t))
        ≤ (1 / 4) * Real.exp 1 * Real.exp 1 := by
          have hr1_nn : 0 ≤ logistic s / logistic t := div_nonneg hls_pos.le hlt_pos.le
          have hr2_nn : 0 ≤ (1 - logistic s) / (1 - logistic t) := div_nonneg (by linarith) (by linarith)
          gcongr
      _ = Real.exp 2 / 4 := by
          rw [mul_assoc, ← Real.exp_add]; norm_num; ring

end
end OMA.P_arxiv_2602_05622_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622_c2.main :=
  ⟨OMA.P_arxiv_2602_05622_c2.part1_parent,
   OMA.P_arxiv_2602_05622_c2.part2_general_unbiased,
   OMA.P_arxiv_2602_05622_c2.part3_general_m2,
   OMA.P_arxiv_2602_05622_c2.part4_logistic_m2,
   OMA.P_arxiv_2602_05622_c2.part5_moments,
   OMA.P_arxiv_2602_05622_c2.part6_prefix_and_logistic⟩
