import OMAStatements.S_arxiv_2512_18121_c2

open scoped BigOperators ENNReal
open Complex Filter Topology MeasureTheory

namespace OMA.P_arxiv_2512_18121_c2

open OMA.S_arxiv_2512_18121_c2

/-! ### Common central-binomial bounds -/

lemma centralBinom_succ_real (n : ℕ) :
    ((n + 1).centralBinom : ℝ) / 4 ^ (n + 1) =
      ((n.centralBinom : ℝ) / 4 ^ n) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) := by
  have hnat : (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
    have h1 := Nat.succ_mul_centralBinom_succ n
    linarith
  have hr : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by exact_mod_cast hnat
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpos2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hpos, hpos2]
  linarith

lemma centralBinom_div_four_pow_le_inv_sqrt (n : ℕ) :
    ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    rw [centralBinom_succ_real, mul_pow]
    have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
    have hpos3 : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    calc ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2
        ≤ (1 / (2 * (n : ℝ) + 1)) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) ^ 2 := by field_simp [hpos1.ne', hpos2.ne']
      _ ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hpos2) hpos3]
          push_cast; nlinarith

lemma centralBinom_div_four_pow_le_one (n : ℕ) :
    (n.centralBinom : ℝ) / 4 ^ n ≤ 1 := by
  have hsq := centralBinom_div_four_pow_le_inv_sqrt n
  have h1 : 1 / (2 * (n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  nlinarith [show (0 : ℝ) ≤ (n.centralBinom : ℝ) / 4 ^ n by positivity]

lemma centralBinom_div_four_pow_le_rpow (n : ℕ) :
    (n.centralBinom : ℝ) / 4 ^ n ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ 1 / ((n : ℝ) + 1) :=
    le_trans (centralBinom_div_four_pow_le_inv_sqrt n)
      (one_div_le_one_div_of_le hpos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hsqrt : (n.centralBinom : ℝ) / 4 ^ n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
    have hrhs : (1 / Real.sqrt ((n : ℝ) + 1)) ^ 2 = 1 / ((n : ℝ) + 1) := by
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    nlinarith [show (0 : ℝ) ≤ (n.centralBinom : ℝ) / 4 ^ n by positivity,
      show (0 : ℝ) ≤ 1 / Real.sqrt ((n : ℝ) + 1) by positivity]
  simpa [Real.rpow_neg hpos.le, Real.sqrt_eq_rpow, one_div] using hsqrt

lemma summable_rpow_neg_three_halves :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  have h1 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ((summable_nat_add_iff 1).mpr h1).congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), one_div]

lemma summable_cb_div_add_pow (a : ℝ) (ha : 0 < a) (q : ℕ) (hq : 1 ≤ q) :
    Summable (fun n : ℕ => (n.centralBinom : ℝ) / (((n : ℝ) + a) ^ q * 4 ^ n)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_rpow_neg_three_halves.mul_left (max 1 a⁻¹ ^ q))
  have hpos : 0 < (n : ℝ) + a := by positivity
  have hge : ((n : ℝ) + 1) / max 1 a⁻¹ ≤ (n : ℝ) + a := by
    have hm1 : 1 ≤ max 1 a⁻¹ := le_max_left _ _
    have hma : a⁻¹ ≤ max 1 a⁻¹ := le_max_right _ _
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ a * max 1 a⁻¹ := by
      calc 1 = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
        _ ≤ a * max 1 a⁻¹ := mul_le_mul_of_nonneg_left hma ha.le
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv : 1 / ((n : ℝ) + a) ≤ max 1 a⁻¹ / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    have hm : 0 < max (1 : ℝ) a⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right hge hm.le
    field_simp [hm.ne'] at this; rw [one_div] at this; linarith
  have hpow : 1 / ((n : ℝ) + a) ^ q ≤ max 1 a⁻¹ ^ q * ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by
    calc 1 / ((n : ℝ) + a) ^ q
        = (1 / ((n : ℝ) + a)) ^ q := (one_div_pow _ _).symm
      _ ≤ (max 1 a⁻¹ / ((n : ℝ) + 1)) ^ q := pow_le_pow_left₀ (by positivity) hinv q
      _ = max 1 a⁻¹ ^ q * (1 / ((n : ℝ) + 1)) ^ q := by rw [div_pow, one_div_pow]; ring
      _ ≤ max 1 a⁻¹ ^ q * (1 / ((n : ℝ) + 1)) ^ 1 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity)
              (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)) hq)
            (by positivity)
      _ = max 1 a⁻¹ ^ q * ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by
          rw [pow_one, Real.rpow_neg_one, one_div]
  calc (n.centralBinom : ℝ) / (((n : ℝ) + a) ^ q * 4 ^ n)
      = ((n.centralBinom : ℝ) / 4 ^ n) * (1 / ((n : ℝ) + a) ^ q) := by ring
    _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (max 1 a⁻¹ ^ q * ((n : ℝ) + 1) ^ (-(1 : ℝ))) :=
        mul_le_mul (centralBinom_div_four_pow_le_rpow n) hpow (by positivity) (by positivity)
    _ = max 1 a⁻¹ ^ q * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [show ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (max 1 a⁻¹ ^ q * ((n : ℝ) + 1) ^ (-(1 : ℝ))) =
          max 1 a⁻¹ ^ q * (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 : ℝ))) by ring,
          ← Real.rpow_add (by positivity)]
        norm_num

lemma summable_inv_add_pow (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + a) ^ k) := by
  have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ k) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (h1.mul_left (max 1 a⁻¹ ^ k))
  have hpos : 0 < (n : ℝ) + a := by positivity
  have hge : ((n + 1 : ℕ) : ℝ) / max 1 a⁻¹ ≤ (n : ℝ) + a := by
    have hm1 : 1 ≤ max 1 a⁻¹ := le_max_left _ _
    have hma : a⁻¹ ≤ max 1 a⁻¹ := le_max_right _ _
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ a * max 1 a⁻¹ := by
      calc 1 = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
        _ ≤ a * max 1 a⁻¹ := mul_le_mul_of_nonneg_left hma ha.le
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := pow_le_pow_left₀ (by positivity) hge k
  rw [div_pow] at hp
  rw [mul_one_div, div_le_div_iff₀ (pow_pos hpos k) (pow_pos (by positivity) k)]
  have hpos_m : 0 < max (1 : ℝ) a⁻¹ ^ k := by positivity
  have := mul_le_mul_of_nonneg_right hp hpos_m.le
  field_simp [hpos_m.ne'] at this
  rw [one_div] at this
  linarith

lemma hasDerivAt_const_on_Ioo {f : ℝ → ℝ} {a b x y : ℝ}
    (hd : ∀ z ∈ Set.Ioo a b, HasDerivAt f 0 z)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) : f x = f y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hx hy

lemma tendsto_tsum_of_abs_le {f : ℕ → ℝ} {u : ℕ → ℝ} {t₀ : ℝ} {s : Set ℝ}
    (hu : Summable u) (hb : ∀ n, |f n| ≤ u n) :
    Tendsto (fun x : ℝ => ∑' n : ℕ, f n * x ^ n) (𝓝[s ∩ Set.Icc (-1) 1] t₀)
      (𝓝 (∑' n : ℕ, f n * t₀ ^ n)) := by
  refine tendsto_tsum_of_dominated_convergence hu (fun n => ?_) ?_
  · exact ((tendsto_id.pow n).const_mul (f n)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hx1 : |x| ≤ 1 := abs_le.mpr hx.2
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx1)) (hb n)

/-! ### Part 0: Parent hypergeometric theorem verbatim -/

lemma aperyCoeff_eq_mul_reg (a : ℂ) (q n : ℕ) (ha : ∀ k : ℕ, a ≠ -(k : ℂ)) :
    aperyCoefficient a q n =
      Gamma a ^ q * regularizedHGFunCoeff
        ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) n := by
  induction n with
  | zero =>
    unfold aperyCoefficient regularizedHGFunCoeff
    simp only [Nat.centralBinom_zero, Nat.cast_one, pow_zero, mul_one,
      ascPochhammer_zero, Polynomial.eval_one, Multiset.map_const', Multiset.card_cons,
      Multiset.card_replicate, Multiset.prod_replicate, Nat.factorial_zero,
      one_mul, one_pow]
    have hga : Gamma (a + 1) = a * Gamma a := Gamma_add_one a (by simpa using ha 0)
    have hgan : Gamma a ≠ 0 := Gamma_ne_zero ha
    have ha0 : a ≠ 0 := by simpa using ha 0
    have hmp : (Multiset.map (fun x : ℂ => Gamma (x + (0 : ℕ))) (Multiset.replicate q (a + 1))).prod =
        Gamma (a + 1) ^ q := by simp [Multiset.map_replicate, Multiset.prod_replicate]
    rw [hmp, hga, mul_pow]
    simp only [Nat.cast_zero, zero_add]
    field_simp [hgan, ha0]
  | succ n ih =>
    have hb : ∀ k ∈ Multiset.replicate q (a + 1), k ≠ -(n : ℂ) := by
      intro k hk
      rw [Multiset.eq_of_mem_replicate hk]
      intro heq
      exact ha (n + 1) (by push_cast; linear_combination heq)
    rw [regularizedHGFunCoeff_add_one hb, ← mul_assoc, ← ih]
    have hcb : ((n + 1).centralBinom : ℂ) / 4 ^ (n + 1) =
        ((n.centralBinom : ℂ) / 4 ^ n) * ((1 / 2 : ℂ) + (n : ℂ)) / ((n : ℂ) + 1) := by
      have hreal := centralBinom_succ_real n
      have hc : (((n + 1).centralBinom : ℝ) / 4 ^ (n + 1) : ℂ) =
          (((n.centralBinom : ℝ) / 4 ^ n) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) : ℂ) := by
        exact_mod_cast hreal
      push_cast at hc
      rw [hc]
      have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hn2 : 2 * (n : ℂ) + 2 ≠ 0 := by
        have : (2 : ℂ) * ((n : ℂ) + 1) = 2 * (n : ℂ) + 2 := by ring
        rw [← this]; exact mul_ne_zero (by norm_num) hn1
      field_simp [hn1, hn2]; ring
    have hnum : (((1 / 2 : ℂ) ::ₘ Multiset.replicate q a).map (· + (n : ℂ))).prod =
        ((1 / 2 : ℂ) + (n : ℂ)) * (a + (n : ℂ)) ^ q := by
      simp [Multiset.map_cons, Multiset.map_replicate, Multiset.prod_replicate]
    have hden : ((Multiset.replicate q (a + 1)).map (· + (n : ℂ))).prod =
        (a + 1 + (n : ℂ)) ^ q := by
      simp [Multiset.map_replicate, Multiset.prod_replicate]
    rw [hnum, hden]
    unfold aperyCoefficient
    have hn_ne : (n : ℂ) + a ≠ 0 := fun h => ha n (by linear_combination h)
    have hn1_ne : ((n + 1 : ℕ) : ℂ) + a ≠ 0 := fun h => ha (n + 1) (by linear_combination h)
    have h1 : a + (n : ℂ) = (n : ℂ) + a := add_comm _ _
    have h2 : a + 1 + (n : ℂ) = ((n + 1 : ℕ) : ℂ) + a := by push_cast; ring
    rw [h1, h2]
    have hcb' : ((n + 1).centralBinom : ℂ) / (((n + 1 : ℕ) : ℂ) + a) ^ q / 4 ^ (n + 1) =
        (((n.centralBinom : ℂ) / 4 ^ n) * ((1 / 2 : ℂ) + (n : ℂ)) / ((n : ℂ) + 1)) /
          (((n + 1 : ℕ) : ℂ) + a) ^ q := by
      rw [← hcb]; ring
    calc ((n + 1).centralBinom : ℂ) / ((((n + 1 : ℕ) : ℂ) + a) ^ q * 4 ^ (n + 1))
        = ((n + 1).centralBinom : ℂ) / (((n + 1 : ℕ) : ℂ) + a) ^ q / 4 ^ (n + 1) := by ring
      _ = (((n.centralBinom : ℂ) / 4 ^ n) * ((1 / 2 : ℂ) + (n : ℂ)) / ((n : ℂ) + 1)) /
            (((n + 1 : ℕ) : ℂ) + a) ^ q := hcb'
      _ = ((n.centralBinom : ℂ) / (((n : ℂ) + a) ^ q * 4 ^ n)) *
            (((1 / 2 : ℂ) + (n : ℂ)) * ((n : ℂ) + a) ^ q /
              ((((n + 1 : ℕ) : ℂ) + a) ^ q * ((n : ℂ) + 1))) := by
            field_simp [hn_ne, hn1_ne, show (n : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n]

lemma summable_aperyCoefficient (a x : ℂ) (q : ℕ) (hq : 0 < q) (hx : ‖x‖ ≤ 1) :
    Summable (fun n : ℕ => aperyCoefficient a q n * x ^ n) := by
  let N : ℕ := Nat.ceil (2 * ‖a‖) + 1
  have hsum_tail : Summable (fun n : ℕ => (2 : ℝ) ^ q * ((n + N : ℕ) + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
    ((summable_nat_add_iff N).mpr summable_rpow_neg_three_halves).mul_left ((2 : ℝ) ^ q)
  rw [← summable_nat_add_iff N]
  refine Summable.of_norm_bounded hsum_tail fun n => ?_
  set k := n + N
  have hk_ge_p1 : 2 * ‖a‖ + 1 ≤ (k : ℝ) := by
    have hceil : 2 * ‖a‖ ≤ (Nat.ceil (2 * ‖a‖) : ℝ) := Nat.le_ceil _
    simp only [k, N, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm_add : ((k : ℝ) + 1) / 2 ≤ ‖(k : ℂ) + a‖ := by
    have htri := norm_sub_norm_le (k : ℂ) (-a)
    simp only [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at htri
    linarith
  have hnorm_pos : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
  have hcb_le := centralBinom_div_four_pow_le_rpow k
  have hx_le : ‖x ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  calc ‖aperyCoefficient a q k * x ^ k‖
      = ‖aperyCoefficient a q k‖ * ‖x ^ k‖ := norm_mul _ _
    _ ≤ ‖aperyCoefficient a q k‖ * 1 := mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
    _ = ((k.centralBinom : ℝ) / 4 ^ k) / ‖(k : ℂ) + a‖ ^ q := by
        simp only [aperyCoefficient, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
        have : ‖(4 : ℂ)‖ = 4 := by norm_num
        rw [this]; ring
    _ ≤ ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / (((k : ℝ) + 1) / 2) ^ q :=
        div_le_div₀ (by positivity) hcb_le (pow_pos hnorm_pos q)
          (pow_le_pow_left₀ hnorm_pos.le hnorm_add q)
    _ = (2 : ℝ) ^ q * (((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((k : ℝ) + 1) ^ q) := by
        rw [div_pow]; field_simp
    _ ≤ (2 : ℝ) ^ q * (((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((k : ℝ) + 1) ^ 1) := by
        have h1k : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h1k hq))
          (by positivity)
    _ = (2 : ℝ) ^ q * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [pow_one, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
        norm_num

lemma part0_parent :
    ∀ (a x : ℂ) (q : ℕ), (∀ n : ℕ, a ≠ -(n : ℂ)) → 0 < q → ‖x‖ ≤ 1 →
      HasSum (fun n : ℕ => aperyCoefficient a q n * x ^ n)
        (Gamma a ^ q * regularizedHGFun
          ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) x) := by
  intro a x q ha hq hx
  have hsum := summable_aperyCoefficient a x q hq hx
  have heq : (fun n : ℕ => aperyCoefficient a q n * x ^ n) =
      fun n : ℕ => Gamma a ^ q * (regularizedHGFunCoeff
        ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) n * x ^ n) := by
    ext n; rw [aperyCoeff_eq_mul_reg a q n ha, mul_assoc]
  have hreg : regularizedHGFun
      ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) x =
      ∑' n : ℕ, regularizedHGFunCoeff
        ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) n * x ^ n := by
    unfold regularizedHGFun regularizedHGFunSeries
    rw [FormalMultilinearSeries.sum]
    congr 1; ext n
    simp [smul_eq_mul, mul_comm]
  rw [heq, hreg, ← tsum_mul_left]
  rw [heq] at hsum
  exact hsum.hasSum

/-! ### Real central binomial generating function `1 / √(1 - t)` -/

lemma summable_cb_mul_pow (t : ℝ) (ht : |t| < 1) :
    Summable (fun n : ℕ => (n.centralBinom : ℝ) / 4 ^ n * t ^ n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg t) ht) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.centralBinom : ℝ) / 4 ^ n),
    abs_pow]
  exact le_trans (mul_le_of_le_one_left (by positivity) (centralBinom_div_four_pow_le_one n)) le_rfl

lemma summable_nat_mul_rpow_pred (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ (n - 1)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa [Real.norm_eq_abs, abs_of_pos hr0] using
      summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr0])
  rw [← summable_nat_add_iff 1]
  refine (((summable_nat_add_iff 1).mpr h1).mul_left r⁻¹).congr fun n => ?_
  simp [pow_succ]
  field_simp [hr0.ne']

lemma hasDerivAt_cb_gf (t : ℝ) (ht : |t| < 1) :
    HasDerivAt (fun x : ℝ => ∑' n : ℕ, (n.centralBinom : ℝ) / 4 ^ n * x ^ n)
      ((1 / (2 * (1 - t))) * ∑' n : ℕ, (n.centralBinom : ℝ) / 4 ^ n * t ^ n) t := by
  set r : ℝ := (|t| + 1) / 2
  have htr : |t| < r := by simp only [r]; linarith
  have hr1 : r < 1 := by simp only [r]; linarith
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg t) htr
  let f : ℕ → ℝ → ℝ := fun n x => (n.centralBinom : ℝ) / 4 ^ n * x ^ n
  let f' : ℕ → ℝ → ℝ := fun n x => (n : ℝ) * ((n.centralBinom : ℝ) / 4 ^ n) * x ^ (n - 1)
  have hsum_f' : Summable (fun n : ℕ => (n : ℝ) * r ^ (n - 1)) :=
    summable_nat_mul_rpow_pred r hrpos hr1
  have hderiv := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (g := f) (g' := f')
    (t := Metric.ball (0 : ℝ) r) (y := t) (y₀ := 0) (u := fun (n : ℕ) => (n : ℝ) * r ^ (n - 1))
    hsum_f' Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun (n : ℕ) x _ => by
      refine ((hasDerivAt_pow n x).const_mul ((n.centralBinom : ℝ) / 4 ^ n)).congr_deriv ?_
      dsimp only [f']; ring)
    (fun (n : ℕ) x hx => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.centralBinom : ℝ) / 4 ^ n), abs_pow]
      calc (n : ℝ) * ((n.centralBinom : ℝ) / 4 ^ n) * |x| ^ (n - 1)
          ≤ (n : ℝ) * 1 * r ^ (n - 1) := by gcongr; exact centralBinom_div_four_pow_le_one n
        _ = (n : ℝ) * r ^ (n - 1) := by ring)
    (by simpa [Metric.mem_ball, Real.dist_eq] using hrpos)
    (summable_cb_mul_pow 0 (by norm_num))
    (by simpa [Metric.mem_ball, Real.dist_eq] using htr)
  have hsum_d : Summable (fun n : ℕ => f' n t) := by
    refine Summable.of_norm_bounded hsum_f' fun n => ?_
    rw [Real.norm_eq_abs]; dsimp only [f']
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.centralBinom : ℝ) / 4 ^ n), abs_pow]
    calc (n : ℝ) * ((n.centralBinom : ℝ) / 4 ^ n) * |t| ^ (n - 1)
        ≤ (n : ℝ) * 1 * r ^ (n - 1) := by gcongr; exact centralBinom_div_four_pow_le_one n
      _ = (n : ℝ) * r ^ (n - 1) := by ring
  have hsum_d_shift : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) * (((n + 1).centralBinom : ℝ) / 4 ^ (n + 1)) * t ^ n) :=
    (summable_nat_add_iff 1).mpr hsum_d
  have hd_eq : ∑' n : ℕ, f' n t =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (((n + 1).centralBinom : ℝ) / 4 ^ (n + 1)) * t ^ n := by
    rw [hsum_d.tsum_eq_zero_add]; simp [f']
  have hrel : (1 - t) * ∑' n : ℕ, f' n t = (1 / 2 : ℝ) * ∑' n : ℕ, f n t := by
    rw [hd_eq, sub_mul, one_mul, ← tsum_mul_left]
    have ht_shift : Summable (fun n : ℕ =>
        t * (((n + 1 : ℕ) : ℝ) * (((n + 1).centralBinom : ℝ) / 4 ^ (n + 1)) * t ^ n)) :=
      hsum_d_shift.mul_left t
    have hsplit : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (((n + 1).centralBinom : ℝ) / 4 ^ (n + 1)) * t ^ n =
        (1 / 2 : ℝ) + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * (((n + 2).centralBinom : ℝ) / 4 ^ (n + 2)) * t ^ (n + 1) := by
      rw [hsum_d_shift.tsum_eq_zero_add]; norm_num [Nat.centralBinom]
      exact congrArg tsum (funext fun b => by rw [show b + 1 + 1 = b + 2 by omega]; ring)
    have hsum_d2 := (summable_nat_add_iff 1).mpr hsum_d_shift
    have hsum_f := summable_cb_mul_pow t ht
    rw [hsplit, add_sub_assoc, ← hsum_d2.tsum_sub ht_shift, hsum_f.tsum_eq_zero_add]
    have h0 : ((0 : ℕ).centralBinom : ℝ) / 4 ^ 0 * t ^ 0 = 1 := by norm_num [Nat.centralBinom]
    rw [h0, mul_add, mul_one, ← tsum_mul_left]
    congr 1; refine tsum_congr fun n => ?_
    have hc := centralBinom_succ_real (n + 1)
    have hn1 : (2 * ((n : ℝ) + 1) + 2) ≠ 0 := by positivity
    rw [hc]; push_cast; field_simp [hn1]; ring
  have h1t : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
  have hderiv_val : ∑' n : ℕ, f' n t = (1 / (2 * (1 - t))) * ∑' n : ℕ, f n t := by
    have h2 : 2 * (1 - t) ≠ 0 := mul_ne_zero (by norm_num) h1t
    field_simp [h2]; linarith
  rwa [hderiv_val] at hderiv

lemma hasSum_cb_gf (t : ℝ) (ht : |t| < 1) :
    HasSum (fun n : ℕ => (n.centralBinom : ℝ) / 4 ^ n * t ^ n) (1 / Real.sqrt (1 - t)) := by
  let g : ℝ → ℝ := fun x => (∑' n : ℕ, (n.centralBinom : ℝ) / 4 ^ n * x ^ n) * Real.sqrt (1 - x)
  have hgd : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 x := fun x hx => by
    have hxa : |x| < 1 := abs_lt.mpr hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hf := hasDerivAt_cb_gf x hxa
    have hs : HasDerivAt (fun y => Real.sqrt (1 - y)) (-1 / (2 * Real.sqrt (1 - x))) x := by
      refine ((Real.hasDerivAt_sqrt h1x.ne').comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv ?_
      ring
    refine (hf.mul hs).congr_deriv ?_
    have hsq : Real.sqrt (1 - x) * Real.sqrt (1 - x) = 1 - x := Real.mul_self_sqrt h1x.le
    have hsn : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
    have h1ne : 1 - x ≠ 0 := h1x.ne'
    field_simp [hsn, h1ne]
    rw [sq, hsq]; ring
  have hconst : g t = g 0 :=
    hasDerivAt_const_on_Ioo hgd (abs_lt.mp ht) (by norm_num)
  have hg0 : g 0 = 1 := by
    simp only [g, sub_zero, Real.sqrt_one, mul_one]
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    norm_num [Nat.centralBinom]
  have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have heq : ∑' n : ℕ, (n.centralBinom : ℝ) / 4 ^ n * t ^ n = 1 / Real.sqrt (1 - t) :=
    (eq_div_iff (Real.sqrt_pos.mpr h1t).ne').mpr (hconst.trans hg0)
  rw [← heq]
  exact (summable_cb_mul_pow t ht).hasSum

/-! ### Part 1: Question 4.2 exact `x = 1` closed form and all-`q` recurrence -/

lemma realAperySum_one_eq_gamma (a : ℝ) (ha : 0 < a) :
    HasSum (fun n : ℕ => (n.centralBinom : ℝ) / (((n : ℝ) + a) * 4 ^ n))
      (Real.Gamma a ^ 2 * 4 ^ a / (2 * Real.Gamma (2 * a))) ∧
    Real.Gamma a ^ 2 * 4 ^ a / (2 * Real.Gamma (2 * a)) =
      Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) := by
  have hdup : Real.Gamma a ^ 2 * 4 ^ a / (2 * Real.Gamma (2 * a)) =
      Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) := by
    have h := Real.Gamma_mul_Gamma_add_half a
    have hga : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    have hgh : 0 < Real.Gamma (a + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hg2 : 0 < Real.Gamma (2 * a) := Real.Gamma_pos_of_pos (by linarith)
    have h4 : (4 : ℝ) ^ a = (2 : ℝ) ^ (2 * a) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    have h2 : (2 : ℝ) ^ (1 - 2 * a) = 2 / (2 : ℝ) ^ (2 * a) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h4, div_eq_div_iff (by positivity) hgh.ne']
    have h' : Real.Gamma a * Real.Gamma (a + 1 / 2) =
        Real.Gamma (2 * a) * (2 / (2 : ℝ) ^ (2 * a)) * Real.sqrt Real.pi := by
      rwa [h2] at h
    have hpow_ne : (2 : ℝ) ^ (2 * a) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h'' : Real.Gamma a * Real.Gamma (a + 1 / 2) * (2 : ℝ) ^ (2 * a) =
        2 * Real.Gamma (2 * a) * Real.sqrt Real.pi := by
      have := congrArg (· * (2 : ℝ) ^ (2 * a)) h'
      field_simp [hpow_ne] at this
      have harg : (a * 2 + 1) / 2 = a + 1 / 2 := by ring
      rw [harg, show a * 2 = 2 * a by ring] at this
      linarith
    calc Real.Gamma a ^ 2 * (2 : ℝ) ^ (2 * a) * Real.Gamma (a + 1 / 2)
        = Real.Gamma a * (Real.Gamma a * Real.Gamma (a + 1 / 2) * (2 : ℝ) ^ (2 * a)) := by ring
      _ = Real.Gamma a * (2 * Real.Gamma (2 * a) * Real.sqrt Real.pi) := by rw [h'']
      _ = Real.sqrt Real.pi * Real.Gamma a * (2 * Real.Gamma (2 * a)) := by ring
  refine ⟨?_, hdup⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hterm_meas : ∀ n : ℕ, Measurable (fun t : ℝ =>
      ENNReal.ofReal ((n.centralBinom : ℝ) / 4 ^ n * t ^ ((n : ℝ) + a - 1))) := fun n =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  have hterm_int : ∀ n : ℕ,
      ∫⁻ t, ENNReal.ofReal ((n.centralBinom : ℝ) / 4 ^ n * t ^ ((n : ℝ) + a - 1)) ∂μ =
      ENNReal.ofReal ((n.centralBinom : ℝ) / (((n : ℝ) + a) * 4 ^ n)) := fun n => by
    have hpos : (0 : ℝ) < (n : ℝ) + a := by positivity
    have hnonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ (n.centralBinom : ℝ) / 4 ^ n * t ^ ((n : ℝ) + a - 1) := fun t ht =>
      mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
    have hint : IntegrableOn (fun t : ℝ => (n.centralBinom : ℝ) / 4 ^ n * t ^ ((n : ℝ) + a - 1))
        (Set.Ioo 0 1) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < (n : ℝ) + a - 1)).const_mul _).1.mono_set
        Set.Ioo_subset_Ioc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (n : ℝ) + a - 1))]
    rw [show (n : ℝ) + a - 1 + 1 = (n : ℝ) + a by ring, Real.one_rpow,
      Real.zero_rpow hpos.ne', sub_zero]
    field_simp [hpos.ne', (show (4 : ℝ) ^ n ≠ 0 by positivity)]
  have hpointwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∑' n : ℕ, ENNReal.ofReal ((n.centralBinom : ℝ) / 4 ^ n * t ^ ((n : ℝ) + a - 1)) =
      ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) := fun t ht => by
    have hts := hasSum_cb_gf t (by rw [abs_of_pos ht.1]; exact ht.2)
    have hmul : HasSum (fun n : ℕ => (n.centralBinom : ℝ) / 4 ^ n * t ^ ((n : ℝ) + a - 1))
        (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
      have h1 := hts.mul_left (t ^ (a - 1))
      have heq_s : t ^ (a - 1) * (1 / Real.sqrt (1 - t)) =
          t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by linarith [ht.2]), Real.sqrt_eq_rpow, one_div]
      rw [heq_s] at h1
      refine h1.congr_fun fun n => ?_
      rw [show (n : ℝ) + a - 1 = (a - 1) + (n : ℝ) by ring, Real.rpow_add ht.1, Real.rpow_natCast]
      ring
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)) hmul.summable, hmul.tsum_eq]
  have hlint : ∫⁻ t, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) ∂μ =
      ∑' n : ℕ, ENNReal.ofReal ((n.centralBinom : ℝ) / (((n : ℝ) + a) * 4 ^ n)) := by
    calc ∫⁻ t, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) ∂μ
        = ∫⁻ t, ∑' n : ℕ, ENNReal.ofReal ((n.centralBinom : ℝ) / 4 ^ n * t ^ ((n : ℝ) + a - 1)) ∂μ :=
          setLIntegral_congr_fun measurableSet_Ioo (fun t ht => (hpointwise t ht).symm)
      _ = ∑' n : ℕ, ∫⁻ t, ENNReal.ofReal ((n.centralBinom : ℝ) / 4 ^ n * t ^ ((n : ℝ) + a - 1)) ∂μ :=
          lintegral_tsum (fun n => (hterm_meas n).aemeasurable)
      _ = ∑' n : ℕ, ENNReal.ofReal ((n.centralBinom : ℝ) / (((n : ℝ) + a) * 4 ^ n)) :=
          tsum_congr hterm_int
  have hcongr_c : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1) =
        ((x ^ (a - 1) * (1 - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := fun x hx => by
    have h1 : (x : ℂ) ^ ((a : ℂ) - 1) = ((x ^ (a - 1) : ℝ) : ℂ) := by
      rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hx.1.le]
    have h2 : (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1) = (((1 - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; norm_num,
        Complex.ofReal_cpow (by linarith [hx.2])]
    rw [h1, h2, Complex.ofReal_mul]
  have hbeta_c := betaIntegral_eq_Gamma_mul_div (a : ℂ) (1 / 2 : ℂ) (by simpa using ha) (by norm_num)
  have hbeta_val : betaIntegral (a : ℂ) (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) : ℝ) : ℂ) := by
    rw [hbeta_c, Gamma_one_half_eq, Complex.ofReal_div, Complex.ofReal_mul,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    push_cast
    rw [show (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow Real.pi_nonneg]]
    ring
  have hconv := (betaIntegral_convergent (u := (a : ℂ)) (v := (1 / 2 : ℂ))
    (by simpa using ha) (by norm_num)).1.mono_set Set.Ioo_subset_Ioc_self
  have hbeta_int_eq : (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) =
      Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) := by
    have hre : (betaIntegral (a : ℂ) (1 / 2 : ℂ)).re =
        Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) := by
      rw [hbeta_val, Complex.ofReal_re]
    rw [← hre, betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    have hre_int := Complex.reCLM.integral_comp_comm hconv
    have hre_eq : (∫ x in Set.Ioo (0 : ℝ) 1,
        (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)).re =
        ∫ x in Set.Ioo (0 : ℝ) 1,
          ((x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)).re := by
      simpa [Complex.reCLM_apply] using hre_int.symm
    symm
    rw [hre_eq]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [hcongr_c x hx, Complex.ofReal_re]
  have hbeta_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
    fun t ht => mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by linarith [ht.2]) _)
  have hbeta_integrable :
      IntegrableOn (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) :=
    IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hconv)
      (fun x hx => by simp only [Complex.reCLM_apply, hcongr_c x hx, Complex.ofReal_re])
      measurableSet_Ioo
  have htsum_enn : ∑' n : ℕ, ENNReal.ofReal ((n.centralBinom : ℝ) / (((n : ℝ) + a) * 4 ^ n)) =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2)) := by
    rw [← hlint, ← hbeta_int_eq,
      ofReal_integral_eq_lintegral_ofReal hbeta_integrable
        (ae_restrict_of_forall_mem measurableSet_Ioo hbeta_nonneg)]
  have hsum_real : Summable (fun n : ℕ => (n.centralBinom : ℝ) / (((n : ℝ) + a) * 4 ^ n)) := by
    simpa [pow_one] using summable_cb_div_add_pow a ha 1 le_rfl
  have htsum_real : ∑' n : ℕ, (n.centralBinom : ℝ) / (((n : ℝ) + a) * 4 ^ n) =
      Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) := by
    have := congrArg ENNReal.toReal htsum_enn
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real,
      ENNReal.toReal_ofReal (tsum_nonneg fun n => by positivity),
      ENNReal.toReal_ofReal (by
        have := Real.Gamma_pos_of_pos ha
        have := Real.Gamma_pos_of_pos (by linarith : 0 < a + 1 / 2)
        positivity)] at this
    exact this
  rw [hdup, ← htsum_real]
  exact hsum_real.hasSum

lemma hurwitz_term_bound (x : ℝ) (hx : 0 < x) (j n : ℕ) :
    0 ≤ 1 / ((n : ℝ) + x) ^ (j + 1) - 1 / ((n : ℝ) + x + 1 / 2) ^ (j + 1) ∧
    1 / ((n : ℝ) + x) ^ (j + 1) - 1 / ((n : ℝ) + x + 1 / 2) ^ (j + 1) ≤
      ((j : ℝ) + 1) / (2 * ((n : ℝ) + x) ^ (j + 2)) := by
  set u : ℝ := (n : ℝ) + x
  set v : ℝ := (n : ℝ) + x + 1 / 2
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have huv : u ≤ v := by dsimp only [u, v]; linarith
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hu _) (pow_le_pow_left₀ hu.le huv _))
  · have hdiff : v ^ (j + 1) - u ^ (j + 1) =
        (v - u) * ∑ r ∈ Finset.range (j + 1), v ^ r * u ^ (j - r) := by
      have hgm := geom_sum₂_mul v u (j + 1)
      have hsub : ∑ r ∈ Finset.range (j + 1), v ^ r * u ^ (j + 1 - 1 - r) =
          ∑ r ∈ Finset.range (j + 1), v ^ r * u ^ (j - r) := rfl
      rw [hsub] at hgm; linarith
    have hvu : v - u = 1 / 2 := by ring
    have hsum_le : ∑ r ∈ Finset.range (j + 1), v ^ r * u ^ (j - r) ≤ ((j : ℝ) + 1) * v ^ j := by
      calc ∑ r ∈ Finset.range (j + 1), v ^ r * u ^ (j - r)
          ≤ ∑ r ∈ Finset.range (j + 1), v ^ r * v ^ (j - r) :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le huv _) (by positivity)
        _ = ∑ _r ∈ Finset.range (j + 1), v ^ j :=
            Finset.sum_congr rfl fun r hr => by
              rw [← pow_add, show r + (j - r) = j by have := Finset.mem_range.mp hr; omega]
        _ = ((j : ℝ) + 1) * v ^ j := by simp [Finset.sum_const, Finset.card_range]
    rw [div_sub_div 1 1 (pow_pos hu _).ne' (pow_pos hv _).ne', one_mul, mul_one, hdiff, hvu]
    calc (1 / 2 * ∑ r ∈ Finset.range (j + 1), v ^ r * u ^ (j - r)) / (u ^ (j + 1) * v ^ (j + 1))
        ≤ (1 / 2 * (((j : ℝ) + 1) * v ^ j)) / (u ^ (j + 1) * v ^ (j + 1)) := by gcongr
      _ = ((j : ℝ) + 1) / (2 * u ^ (j + 1) * v) := by
          field_simp [hu.ne', hv.ne']; ring
      _ ≤ ((j : ℝ) + 1) / (2 * u ^ (j + 2)) := by
          have : 2 * u ^ (j + 2) ≤ 2 * u ^ (j + 1) * v := by
            rw [pow_succ]; nlinarith [pow_pos hu (j + 1)]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) this

lemma summable_hurwitzZetaDiff (a : ℝ) (ha : 0 < a) (j : ℕ) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + a) ^ (j + 1) - 1 / ((n : ℝ) + a + 1 / 2) ^ (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun n => (hurwitz_term_bound a ha j n).1)
    (fun n => (hurwitz_term_bound a ha j n).2.trans (le_of_eq (by
      rw [mul_one_div, div_div])))
    ((summable_inv_add_pow a ha (j + 2) (by omega)).mul_left (((j : ℝ) + 1) / 2))

lemma hasDerivAt_hurwitzZetaDiff (a : ℝ) (ha : 0 < a) (j : ℕ) :
    HasDerivAt (fun x : ℝ => hurwitzZetaDiff x j)
      (-((j : ℝ) + 1) * hurwitzZetaDiff a (j + 1)) a := by
  let f : ℕ → ℝ → ℝ := fun n x => 1 / ((n : ℝ) + x) ^ (j + 1) - 1 / ((n : ℝ) + x + 1 / 2) ^ (j + 1)
  let f' : ℕ → ℝ → ℝ := fun n x =>
    -((j : ℝ) + 1) * (1 / ((n : ℝ) + x) ^ (j + 2) - 1 / ((n : ℝ) + x + 1 / 2) ^ (j + 2))
  have hmaj : Summable (fun n : ℕ =>
      ((j : ℝ) + 1) * (((j : ℝ) + 2) / 2 * (1 / ((n : ℝ) + a / 2) ^ (j + 3)))) :=
    ((summable_inv_add_pow (a / 2) (by linarith) (j + 3) (by omega)).mul_left
      (((j : ℝ) + 2) / 2)).mul_left ((j : ℝ) + 1)
  have hderiv := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (g := f) (g' := f')
    (t := Set.Ioi (a / 2)) (y := a) (y₀ := a)
    hmaj isOpen_Ioi isPreconnected_Ioi
    (fun n x hx => by
      have h1 : (n : ℝ) + x ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n, Set.mem_Ioi.mp hx]
      have h2 : (n : ℝ) + x + 1 / 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n, Set.mem_Ioi.mp hx]
      have d1 : HasDerivAt (fun y : ℝ => (((n : ℝ) + y) ^ (j + 1))⁻¹)
          (-((j : ℝ) + 1) * (((n : ℝ) + x) ^ (j + 2))⁻¹) x := by
        have hp := (hasDerivAt_pow (j + 1) ((n : ℝ) + x)).comp x ((hasDerivAt_id x).const_add (n : ℝ))
        have hi := hp.inv (pow_ne_zero _ h1)
        refine hi.congr_deriv ?_
        simp only [Function.comp_apply, Nat.add_sub_cancel]
        push_cast; field_simp [h1]; ring
      have d2 : HasDerivAt (fun y : ℝ => (((n : ℝ) + y + 1 / 2) ^ (j + 1))⁻¹)
          (-((j : ℝ) + 1) * (((n : ℝ) + x + 1 / 2) ^ (j + 2))⁻¹) x := by
        have hp := (hasDerivAt_pow (j + 1) ((n : ℝ) + x + 1 / 2)).comp x
          (((hasDerivAt_id x).const_add (n : ℝ)).add_const (1 / 2 : ℝ))
        have hi := hp.inv (pow_ne_zero _ h2)
        refine hi.congr_deriv ?_
        simp only [Function.comp_apply, id_eq, Nat.add_sub_cancel]
        change -(↑(j + 1) * ((↑n + x + 1 / 2) ^ j) * 1) / (((↑n + x + 1 / 2) ^ (j + 1)) ^ 2) =
          -(↑j + 1) * ((↑n + x + 1 / 2) ^ (j + 2))⁻¹
        have hden : (((n : ℝ) + x + 1 / 2) ^ (j + 1)) ^ 2 =
            ((n : ℝ) + x + 1 / 2) ^ (j + 2) * ((n : ℝ) + x + 1 / 2) ^ j := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have hpn : ((n : ℝ) + x + 1 / 2) ^ j ≠ 0 := pow_ne_zero j h2
        rw [hden, mul_one, mul_comm (((n : ℝ) + x + 1 / 2) ^ (j + 2)),
          ← div_div, neg_div, mul_div_cancel_right₀ _ hpn, neg_div, div_eq_mul_inv,
          Nat.cast_add, Nat.cast_one, neg_mul]
      refine (d1.sub d2).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [f, one_div])
        |>.congr_deriv (by dsimp only [f']; simp only [one_div]; ring))
    (fun n x hx => by
      have hx' : a / 2 < x := hx
      have hb := hurwitz_term_bound x (by linarith) (j + 1) n
      rw [Real.norm_eq_abs]; dsimp only [f']
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1), abs_of_nonneg hb.1]
      refine mul_le_mul_of_nonneg_left (hb.2.trans ?_) (by positivity)
      have hmono : ((n : ℝ) + a / 2) ^ (j + 3) ≤ ((n : ℝ) + x) ^ (j + 3) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring,
        show j + 1 + 2 = j + 3 by omega,
        show ((j : ℝ) + 2) / 2 * (1 / ((n : ℝ) + a / 2) ^ (j + 3)) =
          ((j : ℝ) + 2) / (2 * ((n : ℝ) + a / 2) ^ (j + 3)) by field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    (Set.mem_Ioi.mpr (by linarith))
    (summable_hurwitzZetaDiff a ha j)
    (Set.mem_Ioi.mpr (by linarith))
  have hval : ∑' n : ℕ, f' n a = -((j : ℝ) + 1) * hurwitzZetaDiff a (j + 1) := by
    dsimp only [f', hurwitzZetaDiff]; rw [tsum_mul_left]
  exact hval ▸ hderiv

lemma hasDerivAt_log_Gamma_diff (a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun x : ℝ => Real.log (Real.Gamma (x + 1 / 2)) - Real.log (Real.Gamma x))
      (hurwitzZetaDiff a 0) a := by
  let g : ℕ → ℝ → ℝ := fun N x =>
    (1 / 2 : ℝ) * Real.log (N : ℝ) +
      ∑ k ∈ Finset.range (N + 1), (Real.log (x + k) - Real.log (x + k + 1 / 2))
  let g' : ℕ → ℝ → ℝ := fun N x =>
    ∑ k ∈ Finset.range (N + 1), (1 / ((k : ℝ) + x) - 1 / ((k : ℝ) + x + 1 / 2))
  have hpt : ∀ x ∈ Set.Ioi (a / 2), Tendsto (fun N => g N x) atTop
      (𝓝 (Real.log (Real.Gamma (x + 1 / 2)) - Real.log (Real.Gamma x))) := fun x hx => by
    have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have h1 := Real.GammaSeq_tendsto_Gamma x
    have h2 := Real.GammaSeq_tendsto_Gamma (x + 1 / 2)
    have hdiv : Tendsto (fun N : ℕ => Real.GammaSeq (x + 1 / 2) N / Real.GammaSeq x N) atTop
        (𝓝 (Real.Gamma (x + 1 / 2) / Real.Gamma x)) :=
      h2.div h1 (Real.Gamma_pos_of_pos hxpos).ne'
    have hlog := hdiv.log (div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos hxpos).ne')
    rw [Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos hxpos).ne'] at hlog
    refine hlog.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hprod_pos : ∀ y : ℝ, 0 < y → 0 < ∏ k ∈ Finset.range (N + 1), (y + k) :=
      fun y hy => Finset.prod_pos fun k _ => by positivity
    have hGeq : Real.GammaSeq (x + 1 / 2) N / Real.GammaSeq x N =
        (N : ℝ) ^ (1 / 2 : ℝ) * ∏ k ∈ Finset.range (N + 1), ((x + k) / (x + k + 1 / 2)) := by
      unfold Real.GammaSeq
      have hfac : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
      have hNx : (N : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos hNpos x).ne'
      have hpow : (N : ℝ) ^ (x + 1 / 2) = (N : ℝ) ^ x * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_add hNpos x (1 / 2)
      rw [hpow, Finset.prod_div_distrib]
      have hp1 : (∏ k ∈ Finset.range (N + 1), (x + (k : ℝ))) ≠ 0 := (hprod_pos x hxpos).ne'
      have hp2 : (∏ k ∈ Finset.range (N + 1), (x + 1 / 2 + (k : ℝ))) ≠ 0 :=
        (hprod_pos (x + 1 / 2) (by linarith)).ne'
      have hp2_eq : ∏ k ∈ Finset.range (N + 1), (x + (k : ℝ) + 1 / 2) =
          ∏ k ∈ Finset.range (N + 1), (x + 1 / 2 + (k : ℝ)) :=
        Finset.prod_congr rfl fun k _ => by ring
      rw [hp2_eq]; field_simp [hfac, hNx, hp1, hp2]
    rw [hGeq, Real.log_mul (Real.rpow_pos_of_pos hNpos _).ne'
      (Finset.prod_pos fun k _ => by positivity).ne',
      Real.log_rpow hNpos,
      Real.log_prod (fun k _ => by positivity)]
    dsimp only [g]; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_div (by positivity) (by positivity)]
  have hgd : ∀ N : ℕ, ∀ x ∈ Set.Ioi (a / 2), HasDerivAt (g N) (g' N x) x := fun N x hx => by
    have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hsum_d : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range (N + 1),
        (Real.log (y + k) - Real.log (y + k + 1 / 2))) (g' N x) x := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have d1 : HasDerivAt (fun y : ℝ => Real.log (y + k)) (1 / ((k : ℝ) + x)) x := by
        refine ((Real.hasDerivAt_log (by positivity : x + (k : ℝ) ≠ 0)).comp x
          ((hasDerivAt_id x).add_const (k : ℝ))).congr_deriv ?_
        field_simp [(show (k : ℝ) + x ≠ 0 by positivity)]; ring
      have d2 : HasDerivAt (fun y : ℝ => Real.log (y + k + 1 / 2)) (1 / ((k : ℝ) + x + 1 / 2)) x := by
        refine ((Real.hasDerivAt_log (by positivity : x + (k : ℝ) + 1 / 2 ≠ 0)).comp x
          (((hasDerivAt_id x).add_const (k : ℝ)).add_const (1 / 2 : ℝ))).congr_deriv ?_
        field_simp [(show (k : ℝ) + x + 1 / 2 ≠ 0 by positivity)]; ring
      exact d1.sub d2
    simpa [g] using hsum_d.const_add ((1 / 2 : ℝ) * Real.log (N : ℝ))
  have hunif : TendstoUniformlyOn g' (fun x => hurwitzZetaDiff x 0) atTop (Set.Ioi (a / 2)) := by
    have hu := tendstoUniformlyOn_tsum_nat
      (f := fun k x => 1 / ((k : ℝ) + x) - 1 / ((k : ℝ) + x + 1 / 2))
      (u := fun k => (1 / 2 : ℝ) * (1 / ((k : ℝ) + a / 2) ^ 2))
      (s := Set.Ioi (a / 2))
      ((summable_inv_add_pow (a / 2) (by linarith) 2 (by omega)).mul_left (1 / 2))
      (fun k x hx => by
        have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
        have hb := hurwitz_term_bound x hxpos 0 k
        rw [Real.norm_eq_abs, abs_of_nonneg (by simpa using hb.1)]
        have hmono : ((k : ℝ) + a / 2) ^ 2 ≤ ((k : ℝ) + x) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Set.mem_Ioi.mp hx]) 2
        have hb2 : 1 / ((k : ℝ) + x) - 1 / ((k : ℝ) + x + 1 / 2) ≤ 1 / (2 * ((k : ℝ) + x) ^ 2) := by
          simpa using hb.2
        exact hb2.trans (by
          rw [show (1 / 2 : ℝ) * (1 / ((k : ℝ) + a / 2) ^ 2) = 1 / (2 * ((k : ℝ) + a / 2) ^ 2) by
            rw [one_div_mul_one_div]]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)))
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually (hu ε hε)] with N hN x hx
    simpa [g', hurwitzZetaDiff] using hN x hx
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi hunif
    (Eventually.of_forall hgd) hpt (Set.mem_Ioi.mpr (by linarith))

lemma hurwitzZetaDiff_zero_eq_digamma (a : ℝ) (ha : 0 < a) :
    hurwitzZetaDiff a 0 = (digamma ((a : ℂ) + 1 / 2) - digamma (a : ℂ)).re := by
  have hd_log : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y : ℝ => Real.log (Real.Gamma y)) (digamma (x : ℂ)).re x := fun x hx => by
    have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
      (Complex.differentiableAt_Gamma _ hne).hasDerivAt
    have hr : HasDerivAt (fun y : ℝ => Complex.Gamma (y : ℂ)) (deriv Complex.Gamma (x : ℂ)) x := by
      simpa using hc.comp_ofReal
    have hrr : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hr
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [Complex.Gamma_ofReal]
    have hl := hrr.log (Real.Gamma_pos_of_pos hx).ne'
    convert hl using 1
    rw [digamma_def, logDeriv_apply, Complex.Gamma_ofReal, div_eq_mul_inv,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have d1 : HasDerivAt (fun y : ℝ => Real.log (Real.Gamma (y + 1 / 2)))
      (digamma ((a : ℂ) + 1 / 2)).re a := by
    refine ((hd_log (a + 1 / 2) (by linarith)).comp a ((hasDerivAt_id a).add_const (1 / 2 : ℝ))).congr_deriv ?_
    simp [Complex.ofReal_add]
  have d2 := hd_log a ha
  simpa [Complex.sub_re] using (hasDerivAt_log_Gamma_diff a ha).unique (d1.sub d2)

lemma hasDerivAt_realAperySum (a : ℝ) (ha : 0 < a) (q : ℕ) (hq : 1 ≤ q) :
    HasDerivAt (fun x : ℝ => realAperySum x q)
      (-(q : ℝ) * realAperySum a (q + 1)) a := by
  let f : ℕ → ℝ → ℝ := fun n x => (n.centralBinom : ℝ) / (((n : ℝ) + x) ^ q * 4 ^ n)
  let f' : ℕ → ℝ → ℝ := fun n x => -(q : ℝ) * ((n.centralBinom : ℝ) / (((n : ℝ) + x) ^ (q + 1) * 4 ^ n))
  have hmaj : Summable (fun n : ℕ =>
      (q : ℝ) * ((n.centralBinom : ℝ) / (((n : ℝ) + a / 2) ^ (q + 1) * 4 ^ n))) :=
    (summable_cb_div_add_pow (a / 2) (by linarith) (q + 1) (by omega)).mul_left (q : ℝ)
  have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (g := f) (g' := f')
    (t := Set.Ioi (a / 2)) (y := a) (y₀ := a)
    hmaj isOpen_Ioi isPreconnected_Ioi
    (fun n x hx => by
      have hpos : (n : ℝ) + x ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n, Set.mem_Ioi.mp hx]
      have hp := (hasDerivAt_pow q ((n : ℝ) + x)).comp x ((hasDerivAt_id x).const_add (n : ℝ))
      have hi := (hp.inv (pow_ne_zero q hpos)).const_mul ((n.centralBinom : ℝ) / 4 ^ n)
      refine (hi.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        dsimp only [f, Pi.inv_apply, Function.comp_apply]; ring)).congr_deriv ?_
      dsimp only [f', Function.comp_apply]
      have hx_ne : (n : ℝ) + x ≠ 0 := hpos
      cases q with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; push_cast; field_simp [hx_ne]; ring)
    (fun n x hx => by
      have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      rw [Real.norm_eq_abs]; dsimp only [f']
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < q), abs_of_nonneg (by positivity)]
      have hmono : ((n : ℝ) + a / 2) ^ (q + 1) ≤ ((n : ℝ) + x) ^ (q + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith [Set.mem_Ioi.mp hx]) _
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)) (by positivity))
    (Set.mem_Ioi.mpr (by linarith))
    (summable_cb_div_add_pow a ha q hq)
    (Set.mem_Ioi.mpr (by linarith))
  have hval : ∑' n : ℕ, f' n a = -(q : ℝ) * realAperySum a (q + 1) := by
    dsimp only [f', realAperySum]; rw [tsum_mul_left]
  exact hval ▸ hd

lemma realAperySum_recurrence (a : ℝ) (ha : 0 < a) (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) * realAperySum a (q + 1) =
      ∑ j ∈ Finset.range q, hurwitzZetaDiff a j * realAperySum a (q - j) := by
  have hrec : ∀ m : ℕ, ∀ x : ℝ, 0 < x →
      ((m + 1 : ℕ) : ℝ) * realAperySum x (m + 2) =
        ∑ j ∈ Finset.range (m + 1), hurwitzZetaDiff x j * realAperySum x (m + 1 - j) := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have hd_eq : HasDerivAt (fun y => realAperySum y 1) (-hurwitzZetaDiff x 0 * realAperySum x 1) x := by
        have hg : HasDerivAt (fun y => Real.sqrt Real.pi *
            Real.exp (-(Real.log (Real.Gamma (y + 1 / 2)) - Real.log (Real.Gamma y))))
            (-hurwitzZetaDiff x 0 * (Real.sqrt Real.pi *
              Real.exp (-(Real.log (Real.Gamma (x + 1 / 2)) - Real.log (Real.Gamma x))))) x := by
          refine ((hasDerivAt_log_Gamma_diff x hx).neg.exp).const_mul (Real.sqrt Real.pi) |>.congr_deriv ?_
          simp only [Pi.neg_apply]; ring
        have hcongr : (fun y => realAperySum y 1) =ᶠ[𝓝 x]
            (fun y => Real.sqrt Real.pi *
              Real.exp (-(Real.log (Real.Gamma (y + 1 / 2)) - Real.log (Real.Gamma y)))) := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
          have hypos : 0 < y := hy
          have h1 := realAperySum_one_eq_gamma y hypos
          have hs : realAperySum y 1 = Real.sqrt Real.pi * Real.Gamma y / Real.Gamma (y + 1 / 2) := by
            unfold realAperySum; simpa [pow_one, h1.2] using h1.1.tsum_eq
          rw [hs, neg_sub, Real.exp_sub,
            Real.exp_log (Real.Gamma_pos_of_pos hypos),
            Real.exp_log (Real.Gamma_pos_of_pos (by linarith))]
          ring
        exact (hg.congr_of_eventuallyEq hcongr).congr_deriv (by
          have hs := hcongr.self_of_nhds; dsimp only at hs; rw [← hs])
      have := (hasDerivAt_realAperySum x hx 1 le_rfl).unique hd_eq
      simp only [zero_add, Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      rw [Nat.cast_one, show (1 : ℕ) + 1 = 2 from rfl] at this
      linarith
    | succ m ih =>
      intro x hx
      have hfun : (fun y => ((m + 1 : ℕ) : ℝ) * realAperySum y (m + 2)) =ᶠ[𝓝 x]
          (fun y => ∑ j ∈ Finset.range (m + 1), hurwitzZetaDiff y j * realAperySum y (m + 1 - j)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact ih y hy
      have hdL : HasDerivAt (fun y => ((m + 1 : ℕ) : ℝ) * realAperySum y (m + 2))
          (-(((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * realAperySum x (m + 3))) x := by
        refine ((hasDerivAt_realAperySum x hx (m + 2) (by omega)).const_mul ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
        push_cast; ring
      have hdR : HasDerivAt
          (fun y => ∑ j ∈ Finset.range (m + 1), hurwitzZetaDiff y j * realAperySum y (m + 1 - j))
          (∑ j ∈ Finset.range (m + 1),
            (-((j : ℝ) + 1) * hurwitzZetaDiff x (j + 1) * realAperySum x (m + 1 - j) -
             ((m + 1 - j : ℕ) : ℝ) * hurwitzZetaDiff x j * realAperySum x (m + 2 - j))) x := by
        refine HasDerivAt.fun_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have d1 := hasDerivAt_hurwitzZetaDiff x hx j
        have d2 := hasDerivAt_realAperySum x hx (m + 1 - j) (by omega)
        refine (d1.mul d2).congr_deriv ?_
        rw [show m + 1 - j + 1 = m + 2 - j by omega]; ring
      have heq := (hdL.congr_of_eventuallyEq hfun.symm).unique hdR
      have hsum_id : (∑ j ∈ Finset.range (m + 1),
          (-((j : ℝ) + 1) * hurwitzZetaDiff x (j + 1) * realAperySum x (m + 1 - j) -
           ((m + 1 - j : ℕ) : ℝ) * hurwitzZetaDiff x j * realAperySum x (m + 2 - j))) =
          -((m + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (m + 2),
            hurwitzZetaDiff x j * realAperySum x (m + 2 - j) := by
        have h1 : (∑ j ∈ Finset.range (m + 1),
            ((j : ℝ) + 1) * hurwitzZetaDiff x (j + 1) * realAperySum x (m + 1 - j)) =
            ∑ j ∈ Finset.range (m + 2),
              (j : ℝ) * hurwitzZetaDiff x j * realAperySum x (m + 2 - j) := by
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show m + 2 - (j + 1) = m + 1 - j by omega]; push_cast; ring
        have h2 : (∑ j ∈ Finset.range (m + 1),
            ((m + 1 - j : ℕ) : ℝ) * hurwitzZetaDiff x j * realAperySum x (m + 2 - j)) =
            ∑ j ∈ Finset.range (m + 2),
              ((m + 1 - j : ℕ) : ℝ) * hurwitzZetaDiff x j * realAperySum x (m + 2 - j) := by
          conv_rhs => rw [Finset.sum_range_succ]
          simp
        have hsplit : (∑ j ∈ Finset.range (m + 1),
            (-((j : ℝ) + 1) * hurwitzZetaDiff x (j + 1) * realAperySum x (m + 1 - j) -
             ((m + 1 - j : ℕ) : ℝ) * hurwitzZetaDiff x j * realAperySum x (m + 2 - j))) =
            -((∑ j ∈ Finset.range (m + 1),
                ((j : ℝ) + 1) * hurwitzZetaDiff x (j + 1) * realAperySum x (m + 1 - j)) +
              (∑ j ∈ Finset.range (m + 1),
                ((m + 1 - j : ℕ) : ℝ) * hurwitzZetaDiff x j * realAperySum x (m + 2 - j))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, h1, h2, ← Finset.sum_add_distrib, neg_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have hadd : (j : ℝ) + ((m + 1 - j : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j + (m + 1 - j) = m + 1)
        rw [← add_mul, ← add_mul, hadd]; ring
      rw [hsum_id] at heq
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have := mul_left_cancel₀ (neg_ne_zero.mpr hm1) (by linarith :
        -(((m + 1 : ℕ) : ℝ)) * (((m + 2 : ℕ) : ℝ) * realAperySum x (m + 3)) =
        -(((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m + 2),
          hurwitzZetaDiff x j * realAperySum x (m + 2 - j))
      simpa [Nat.add_assoc] using this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact hrec m a ha

lemma part1_x_eq_one (a : ℝ) (ha : 0 < a) :
    HasSum (fun n : ℕ => (n.centralBinom : ℝ) / (((n : ℝ) + a) * 4 ^ n))
      (Real.Gamma a ^ 2 * 4 ^ a / (2 * Real.Gamma (2 * a))) ∧
    Real.Gamma a ^ 2 * 4 ^ a / (2 * Real.Gamma (2 * a)) =
      Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) ∧
    HasDerivAt (fun x : ℝ => Real.log (Real.Gamma (x + 1 / 2)) - Real.log (Real.Gamma x))
      (hurwitzZetaDiff a 0) a ∧
    hurwitzZetaDiff a 0 = (digamma ((a : ℂ) + 1 / 2) - digamma (a : ℂ)).re ∧
    (∀ j : ℕ, Summable (fun n : ℕ =>
      1 / ((n : ℝ) + a) ^ (j + 1) - 1 / ((n : ℝ) + a + 1 / 2) ^ (j + 1))) ∧
    (∀ q : ℕ, 1 ≤ q →
      Summable (fun n : ℕ => (n.centralBinom : ℝ) / (((n : ℝ) + a) ^ q * 4 ^ n)) ∧
      (q : ℝ) * realAperySum a (q + 1) =
        ∑ j ∈ Finset.range q, hurwitzZetaDiff a j * realAperySum a (q - j)) ∧
    realAperySum a 2 = realAperySum a 1 * hurwitzZetaDiff a 0 ∧
    realAperySum a 3 =
      realAperySum a 1 * (hurwitzZetaDiff a 0 ^ 2 + hurwitzZetaDiff a 1) / 2 := by
  have h1 := realAperySum_one_eq_gamma a ha
  have h2 := realAperySum_recurrence a ha 1 le_rfl
  have h3 := realAperySum_recurrence a ha 2 (by omega)
  have hs2 : realAperySum a 2 = realAperySum a 1 * hurwitzZetaDiff a 0 := by
    simp only [Nat.cast_one, one_mul, Finset.range_one, Finset.sum_singleton, Nat.sub_zero] at h2
    linarith
  have hs3 : realAperySum a 3 =
      realAperySum a 1 * (hurwitzZetaDiff a 0 ^ 2 + hurwitzZetaDiff a 1) / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h3
    norm_num at h3
    rw [hs2] at h3
    linarith
  exact ⟨h1.1, h1.2, hasDerivAt_log_Gamma_diff a ha, hurwitzZetaDiff_zero_eq_digamma a ha,
    fun j => summable_hurwitzZetaDiff a ha j,
    fun q hq => ⟨summable_cb_div_add_pow a ha q hq, realAperySum_recurrence a ha q hq⟩,
    hs2, hs3⟩

/-! ### Part 2: Closed forms in `x` at `a = 1/2` and `a = 1` -/

lemma part2_half (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    HasSum (fun n : ℕ => (n.centralBinom : ℝ) * x ^ n / (((n : ℝ) + 1 / 2) * 4 ^ n))
      (2 * Real.arcsin (Real.sqrt x) / Real.sqrt x) := by
  let c : ℕ → ℝ := fun n => (n.centralBinom : ℝ) / ((2 * (n : ℝ) + 1) * 4 ^ n)
  have hcsum : Summable c := by
    refine ((summable_cb_div_add_pow (1 / 2) (by norm_num) 1 le_rfl).mul_left (1 / 2 : ℝ)).congr
      fun n => by dsimp only [c]; field_simp
  let F : ℝ → ℝ := fun u => ∑' n : ℕ, c n * u ^ (2 * n + 1)
  have hF_eq : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, F u = Real.arcsin u := fun u hu => by
    have hFd : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (1 / Real.sqrt (1 - y ^ 2)) y := fun y hy => by
      have hya : |y| < 1 := abs_lt.mpr hy
      set r : ℝ := (|y| + 1) / 2
      have hyr : |y| < r := by simp only [r]; linarith
      have hr1 : r < 1 := by simp only [r]; linarith
      have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg y) hyr
      have hmaj : Summable (fun n : ℕ => r ^ (2 * n)) := by
        simpa [pow_mul] using summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith : r ^ 2 < 1)
      have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
        (g := fun n z => c n * z ^ (2 * n + 1))
        (g' := fun n z => (n.centralBinom : ℝ) / 4 ^ n * z ^ (2 * n))
        (t := Metric.ball (0 : ℝ) r) (y := y) (y₀ := 0)
        hmaj Metric.isOpen_ball (convex_ball 0 r).isPreconnected
        (fun n z _ => by
          refine ((hasDerivAt_pow (2 * n + 1) z).const_mul (c n)).congr_deriv ?_
          dsimp only [c]; push_cast; field_simp)
        (fun n z hz => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
          calc (n.centralBinom : ℝ) / 4 ^ n * |z| ^ (2 * n)
              ≤ 1 * r ^ (2 * n) := by gcongr; exact centralBinom_div_four_pow_le_one n
            _ = r ^ (2 * n) := one_mul _)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hrpos)
        (by simp)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hyr)
      have hval := hasSum_cb_gf (y ^ 2) (by rw [abs_of_nonneg (sq_nonneg y)]; nlinarith [hy.1, hy.2])
      have heq : ∑' n : ℕ, (n.centralBinom : ℝ) / 4 ^ n * y ^ (2 * n) = 1 / Real.sqrt (1 - y ^ 2) := by
        rw [← hval.tsum_eq]; refine tsum_congr fun n => by rw [pow_mul]
      exact heq ▸ hd
    have hc := hasDerivAt_const_on_Ioo (fun y hy => by
      refine ((hFd y hy).sub (Real.hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2]))).congr_deriv ?_
      ring) hu (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
    dsimp only [Pi.sub_apply, F] at hc
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, Real.arcsin_zero, sub_self] at hc
    linarith
  have hF_sum : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasSum (fun n : ℕ => c n * u ^ (2 * n + 1)) (Real.arcsin u) :=
    fun u hu => by
      have hsum_u : Summable (fun n : ℕ => c n * u ^ (2 * n + 1)) :=
        Summable.of_nonneg_of_le (fun _ => mul_nonneg (by dsimp only [c]; positivity) (pow_nonneg hu.1 _))
          (fun n => mul_le_of_le_one_right (by dsimp only [c]; positivity) (pow_le_one₀ hu.1 hu.2)) hcsum
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · have hL : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) := by
          refine tendsto_tsum_of_dominated_convergence hcsum (fun n => ?_) ?_
          · exact ((tendsto_id.pow (2 * n + 1)).const_mul (c n)).mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with y hy n
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_of_pos hy.1]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy.1.le hy.2.le)
        have hR : Tendsto Real.arcsin (𝓝[<] 1) (𝓝 (Real.arcsin 1)) :=
          Real.continuous_arcsin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hcongr : F =ᶠ[𝓝[<] 1] Real.arcsin := by
          filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with y hy
          exact hF_eq y ⟨by linarith [hy.1], hy.2⟩
        have heq := tendsto_nhds_unique (hL.congr' hcongr) hR
        rw [← heq]; exact hsum_u.hasSum
      · rw [← hF_eq u ⟨by linarith [hu.1], hlt⟩]; exact hsum_u.hasSum
  have hsq : Real.sqrt x ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.mpr hx1⟩
  have hsr : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  rw [← div_mul_eq_mul_div]
  refine ((hF_sum (Real.sqrt x) hsq).mul_left (2 / Real.sqrt x)).congr_fun fun n => ?_
  dsimp only [c]; rw [pow_succ, pow_mul, Real.sq_sqrt hx0.le]; field_simp [hsr]

lemma part2_one_q1_tsum (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ => (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * x ^ (n + 1))
      (2 * (1 - Real.sqrt (1 - x))) := by
  let c : ℕ → ℝ := fun n => (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n)
  have hcsum : Summable c := by simpa [c, pow_one] using summable_cb_div_add_pow 1 zero_lt_one 1 le_rfl
  let G : ℝ → ℝ := fun y => ∑' n : ℕ, c n * y ^ (n + 1)
  have hG_eq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, G y = 2 * (1 - Real.sqrt (1 - y)) := fun y hy => by
    have hGd : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G (1 / Real.sqrt (1 - z)) z := fun z hz => by
      have hza : |z| < 1 := abs_lt.mpr hz
      set r : ℝ := (|z| + 1) / 2
      have hzr : |z| < r := by simp only [r]; linarith
      have hr1 : r < 1 := by simp only [r]; linarith
      have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg z) hzr
      have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
        (g := fun n w => c n * w ^ (n + 1))
        (g' := fun n w => (n.centralBinom : ℝ) / 4 ^ n * w ^ n)
        (t := Metric.ball (0 : ℝ) r) (y := z) (y₀ := 0)
        (summable_geometric_of_lt_one hrpos.le hr1)
        Metric.isOpen_ball (convex_ball 0 r).isPreconnected
        (fun n w _ => by
          refine ((hasDerivAt_pow (n + 1) w).const_mul (c n)).congr_deriv ?_
          dsimp only [c]; push_cast; field_simp)
        (fun n w hw => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
          calc (n.centralBinom : ℝ) / 4 ^ n * |w| ^ n
              ≤ 1 * r ^ n := by gcongr; exact centralBinom_div_four_pow_le_one n
            _ = r ^ n := one_mul _)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hrpos)
        (by simp)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hzr)
      exact (hasSum_cb_gf z hza).tsum_eq ▸ hd
    have hc := hasDerivAt_const_on_Ioo (fun z hz => by
      have h1z : 0 < 1 - z := by linarith [hz.2]
      have hs : HasDerivAt (fun w => 2 * (1 - Real.sqrt (1 - w))) (1 / Real.sqrt (1 - z)) z := by
        refine (((Real.hasDerivAt_sqrt h1z.ne').comp z ((hasDerivAt_id z).const_sub 1)).const_sub 1 |>.const_mul 2).congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr h1z).ne']
      refine ((hGd z hz).sub hs).congr_deriv ?_; ring) hy (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
    dsimp only [Pi.sub_apply, G] at hc
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, tsum_zero, sub_zero, Real.sqrt_one,
      sub_self] at hc
    linarith
  have hG_cont : ContinuousOn G (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := c) (fun n => by fun_prop) hcsum fun n y hy => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hy))
  have hR_cont : ContinuousOn (fun y : ℝ => 2 * (1 - Real.sqrt (1 - y))) (Set.Icc (-1 : ℝ) 1) := by
    fun_prop
  have heq_Icc : ∀ y ∈ Set.Icc (-1 : ℝ) 1, G y = 2 * (1 - Real.sqrt (1 - y)) := by
    have hcl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
    intro y hy
    have hmem : y ∈ closure (Set.Ioo (-1 : ℝ) 1) := hcl ▸ hy
    have hseq := mem_closure_iff_seq_limit.mp hmem
    obtain ⟨u, hu_mem, hu_lim⟩ := hseq
    have h1 := (hG_cont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hu_mem n)))
    have h2 := (hR_cont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hu_mem n)))
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hG_eq (u n) (hu_mem n)).symm)
  have hsum_x : Summable (fun n : ℕ => c n * x ^ (n + 1)) :=
    Summable.of_norm_bounded hcsum fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))
  rw [← heq_Icc x hx]
  exact hsum_x.hasSum

lemma part2_one_q2_tsum (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ => (n.centralBinom : ℝ) / (((n : ℝ) + 1) ^ 2 * 4 ^ n) * x ^ (n + 1))
      (4 * (1 - Real.sqrt (1 - x) + Real.log ((1 + Real.sqrt (1 - x)) / 2))) := by
  let c : ℕ → ℝ := fun n => (n.centralBinom : ℝ) / (((n : ℝ) + 1) ^ 2 * 4 ^ n)
  have hcsum : Summable c := by simpa [c] using summable_cb_div_add_pow 1 zero_lt_one 2 (by omega)
  let H : ℝ → ℝ := fun y => ∑' n : ℕ, c n * y ^ (n + 1)
  let rhs : ℝ → ℝ := fun y => 4 * (1 - Real.sqrt (1 - y) + Real.log ((1 + Real.sqrt (1 - y)) / 2))
  have hH_eq_pos : ∀ y ∈ Set.Ioo (0 : ℝ) 1, H y = rhs y := fun y hy => by
    have hHd : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (2 * (1 - Real.sqrt (1 - z)) / z) z := fun z hz => by
      set r : ℝ := (z + 1) / 2
      have hzr : z < r := by simp only [r]; linarith [hz.2]
      have hr1 : r < 1 := by simp only [r]; linarith [hz.2]
      have hrpos : 0 < r := by linarith [hz.1]
      have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
        (g := fun n w => c n * w ^ (n + 1))
        (g' := fun n w => (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * w ^ n)
        (t := Metric.ball (0 : ℝ) r) (y := z) (y₀ := 0)
        (summable_geometric_of_lt_one hrpos.le hr1)
        Metric.isOpen_ball (convex_ball 0 r).isPreconnected
        (fun n w _ => by
          refine ((hasDerivAt_pow (n + 1) w).const_mul (c n)).congr_deriv ?_
          dsimp only [c]; push_cast; field_simp)
        (fun n w hw => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
          have hle1 : (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) ≤ 1 := by
            rw [show (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) =
              ((n.centralBinom : ℝ) / 4 ^ n) / ((n : ℝ) + 1) by field_simp]
            exact div_le_one_of_le₀ (le_trans (centralBinom_div_four_pow_le_one n)
              (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
          calc (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * |w| ^ n
              ≤ 1 * r ^ n := by gcongr
            _ = r ^ n := one_mul _)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hrpos)
        (by simp)
        (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hz.1] using hzr)
      have hg := part2_one_q1_tsum z ⟨by linarith [hz.1], hz.2.le⟩
      have heq : ∑' n : ℕ, (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * z ^ n =
          2 * (1 - Real.sqrt (1 - z)) / z := by
        have hmul := hg.tsum_eq
        rw [show (∑' n : ℕ, (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * z ^ (n + 1)) =
          z * ∑' n : ℕ, (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * z ^ n by
            rw [← tsum_mul_left]; refine tsum_congr fun n => by rw [pow_succ]; ring] at hmul
        exact (eq_div_iff hz.1.ne').mpr (by linarith)
      exact heq ▸ hd
    have hRd : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt rhs (2 * (1 - Real.sqrt (1 - z)) / z) z := fun z hz => by
      have h1z : 0 < 1 - z := by linarith [hz.2]
      set s := Real.sqrt (1 - z)
      have hspos : 0 < s := Real.sqrt_pos.mpr h1z
      have hsq : s * s = 1 - z := Real.mul_self_sqrt h1z.le
      have ds : HasDerivAt (fun w => Real.sqrt (1 - w)) (-1 / (2 * s)) z := by
        refine ((Real.hasDerivAt_sqrt h1z.ne').comp z ((hasDerivAt_id z).const_sub 1)).congr_deriv ?_
        ring
      have dl : HasDerivAt (fun w => Real.log ((1 + Real.sqrt (1 - w)) / 2))
          (-1 / (2 * s * (1 + s))) z := by
        refine ((Real.hasDerivAt_log (by positivity : (1 + s) / 2 ≠ 0)).comp z
          (((ds.const_add 1).div_const 2))).congr_deriv ?_
        field_simp [hspos.ne', (show 1 + s ≠ 0 by positivity)]
      refine (((ds.const_sub 1).add dl).const_mul 4).congr_deriv ?_
      field_simp [hspos.ne', (show 1 + s ≠ 0 by positivity), hz.1.ne']
      nlinarith [hsq]
    have hconst : ∀ z ∈ Set.Ioo (0 : ℝ) 1, H z - rhs z = H y - rhs y := fun z hz =>
      hasDerivAt_const_on_Ioo (fun w hw => by simpa using (hHd w hw).sub (hRd w hw)) hz hy
    have hH0 : Tendsto (fun z => H z - rhs z) (𝓝[>] 0) (𝓝 0) := by
      have hHc : ContinuousOn H (Set.Icc (-1 : ℝ) 1) := by
        refine continuousOn_tsum (u := c) (fun n => by fun_prop) hcsum fun n w hw => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hw))
      have hRc : ContinuousOn rhs (Set.Icc (-1 : ℝ) 1) := by
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.add (by fun_prop) ?_)
        refine ContinuousOn.log (by fun_prop) fun w hw => ?_
        have : 0 ≤ Real.sqrt (1 - w) := Real.sqrt_nonneg _
        positivity
      have h0mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
      have hsub : Tendsto (fun z => H z - rhs z) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (H 0 - rhs 0)) :=
        ((hHc.sub hRc) 0 h0mem).tendsto.mono_left
          (nhdsWithin_mono 0 fun w hw => ⟨by linarith [Set.mem_Ioo.mp hw |>.1],
            Set.mem_Ioo.mp hw |>.2.le⟩ : 𝓝[Set.Ioo (0 : ℝ) 1] 0 ≤ 𝓝[Set.Icc (-1 : ℝ) 1] 0)
      have hv0 : H 0 - rhs 0 = 0 := by simp [H, rhs]
      rw [hv0] at hsub
      exact hsub.mono_left (nhdsWithin_le_iff.mpr (by
        exact Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)))
    have hconst_tend : Tendsto (fun z => H z - rhs z) (𝓝[>] 0) (𝓝 (H y - rhs y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with z hz
      exact (hconst z hz).symm
    linarith [tendsto_nhds_unique hconst_tend hH0]
  have hH_eq_neg : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, H y = rhs y := fun y hy => by
    have hHd : ∀ z ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt H (2 * (1 - Real.sqrt (1 - z)) / z) z := fun z hz => by
      have hza : |z| < 1 := by rw [abs_of_neg hz.2]; linarith [hz.1]
      set r : ℝ := (|z| + 1) / 2
      have hzr : |z| < r := by simp only [r]; linarith
      have hr1 : r < 1 := by simp only [r]; linarith
      have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg z) hzr
      have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
        (g := fun n w => c n * w ^ (n + 1))
        (g' := fun n w => (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * w ^ n)
        (t := Metric.ball (0 : ℝ) r) (y := z) (y₀ := 0)
        (summable_geometric_of_lt_one hrpos.le hr1)
        Metric.isOpen_ball (convex_ball 0 r).isPreconnected
        (fun n w _ => by
          refine ((hasDerivAt_pow (n + 1) w).const_mul (c n)).congr_deriv ?_
          dsimp only [c]; push_cast; field_simp)
        (fun n w hw => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
          have hle1 : (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) ≤ 1 := by
            rw [show (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) =
              ((n.centralBinom : ℝ) / 4 ^ n) / ((n : ℝ) + 1) by field_simp]
            exact div_le_one_of_le₀ (le_trans (centralBinom_div_four_pow_le_one n)
              (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
          calc (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * |w| ^ n
              ≤ 1 * r ^ n := by gcongr
            _ = r ^ n := one_mul _)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hrpos)
        (by simp)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hzr)
      have hg := part2_one_q1_tsum z ⟨hz.1.le, by linarith [hz.2]⟩
      have heq : ∑' n : ℕ, (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * z ^ n =
          2 * (1 - Real.sqrt (1 - z)) / z := by
        have hmul := hg.tsum_eq
        rw [show (∑' n : ℕ, (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * z ^ (n + 1)) =
          z * ∑' n : ℕ, (n.centralBinom : ℝ) / (((n : ℝ) + 1) * 4 ^ n) * z ^ n by
            rw [← tsum_mul_left]; refine tsum_congr fun n => by rw [pow_succ]; ring] at hmul
        exact (eq_div_iff hz.2.ne).mpr (by linarith)
      exact heq ▸ hd
    have hRd : ∀ z ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt rhs (2 * (1 - Real.sqrt (1 - z)) / z) z := fun z hz => by
      have h1z : 0 < 1 - z := by linarith [hz.2]
      set s := Real.sqrt (1 - z)
      have hspos : 0 < s := Real.sqrt_pos.mpr h1z
      have hsq : s * s = 1 - z := Real.mul_self_sqrt h1z.le
      have ds : HasDerivAt (fun w => Real.sqrt (1 - w)) (-1 / (2 * s)) z := by
        refine ((Real.hasDerivAt_sqrt h1z.ne').comp z ((hasDerivAt_id z).const_sub 1)).congr_deriv ?_
        ring
      have dl : HasDerivAt (fun w => Real.log ((1 + Real.sqrt (1 - w)) / 2))
          (-1 / (2 * s * (1 + s))) z := by
        refine ((Real.hasDerivAt_log (by positivity : (1 + s) / 2 ≠ 0)).comp z
          (((ds.const_add 1).div_const 2))).congr_deriv ?_
        field_simp [hspos.ne', (show 1 + s ≠ 0 by positivity)]
      refine (((ds.const_sub 1).add dl).const_mul 4).congr_deriv ?_
      field_simp [hspos.ne', (show 1 + s ≠ 0 by positivity), hz.2.ne]
      nlinarith [hsq]
    have hconst : ∀ z ∈ Set.Ioo (-1 : ℝ) 0, H z - rhs z = H y - rhs y := fun z hz =>
      hasDerivAt_const_on_Ioo (fun w hw => by simpa using (hHd w hw).sub (hRd w hw)) hz hy
    have hHc : ContinuousOn H (Set.Icc (-1 : ℝ) 1) := by
      refine continuousOn_tsum (u := c) (fun n => by fun_prop) hcsum fun n w hw => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hw))
    have hRc : ContinuousOn rhs (Set.Icc (-1 : ℝ) 1) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.add (by fun_prop) ?_)
      refine ContinuousOn.log (by fun_prop) fun w hw => ?_
      have : 0 ≤ Real.sqrt (1 - w) := Real.sqrt_nonneg _
      positivity
    have hH0 : Tendsto (fun z => H z - rhs z) (𝓝[<] 0) (𝓝 0) := by
      have hsub : Tendsto (fun z => H z - rhs z) (𝓝[Set.Ioo (-1 : ℝ) 0] 0) (𝓝 (H 0 - rhs 0)) :=
        ((hHc.sub hRc) 0 (by norm_num)).tendsto.mono_left
          (nhdsWithin_mono 0 fun w hw => ⟨(Set.mem_Ioo.mp hw).1.le, by linarith [(Set.mem_Ioo.mp hw).2]⟩ :
            𝓝[Set.Ioo (-1 : ℝ) 0] 0 ≤ 𝓝[Set.Icc (-1 : ℝ) 1] 0)
      have hv0 : H 0 - rhs 0 = 0 := by simp [H, rhs]
      rw [hv0] at hsub
      exact hsub.mono_left (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)))
    have hconst_tend : Tendsto (fun z => H z - rhs z) (𝓝[<] 0) (𝓝 (H y - rhs y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with z hz
      exact (hconst z hz).symm
    linarith [tendsto_nhds_unique hconst_tend hH0]
  have hHc : ContinuousOn H (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := c) (fun n => by fun_prop) hcsum fun n w hw => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hw))
  have hRc : ContinuousOn rhs (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.add (by fun_prop) ?_)
    refine ContinuousOn.log (by fun_prop) fun w hw => ?_
    have : 0 ≤ Real.sqrt (1 - w) := Real.sqrt_nonneg _
    positivity
  have hEq : H x = rhs x := by
    have hdense : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, H y = rhs y := fun y hy => by
      rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · exact hH_eq_neg y ⟨hy.1, hlt⟩
      · simp [H, rhs]
      · exact hH_eq_pos y ⟨hgt, hy.2⟩
    have hcl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 := closure_Ioo (by norm_num)
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hcl ▸ hx)
    have h1 := (hHc x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hu_mem n)))
    have h2 := (hRc x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hu_mem n)))
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hdense (u n) (hu_mem n)).symm)
  have hsum_x : Summable (fun n : ℕ => c n * x ^ (n + 1)) :=
    Summable.of_norm_bounded hcsum fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))
  change HasSum (fun n : ℕ => c n * x ^ (n + 1)) (rhs x)
  rw [← hEq]; exact hsum_x.hasSum

lemma part2_one (x : ℝ) (hxm : -1 ≤ x) (hxp : x ≤ 1) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ => (n.centralBinom : ℝ) * x ^ n / (((n : ℝ) + 1) * 4 ^ n))
      (2 * (1 - Real.sqrt (1 - x)) / x) ∧
    HasSum (fun n : ℕ => (n.centralBinom : ℝ) * x ^ n / (((n : ℝ) + 1) ^ 2 * 4 ^ n))
      (4 * (1 - Real.sqrt (1 - x) + Real.log ((1 + Real.sqrt (1 - x)) / 2)) / x) := by
  constructor
  · rw [div_eq_inv_mul]
    refine ((part2_one_q1_tsum x ⟨hxm, hxp⟩).mul_left x⁻¹).congr_fun fun n => ?_
    rw [pow_succ]; field_simp [hx0]
  · rw [div_eq_inv_mul]
    refine ((part2_one_q2_tsum x ⟨hxm, hxp⟩).mul_left x⁻¹).congr_fun fun n => ?_
    rw [pow_succ]; field_simp [hx0]; rw [mul_assoc, ← pow_succ]

/-! ### Part 3a: Raney's Lemma, Fuss-Catalan convolution, and Rothe-Hagen identity -/

def prefSum (L : List ℤ) (i : ℕ) : ℤ := (L.take i).sum

def IsGoodWord (L : List ℤ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ L.length → 0 < prefSum L j

instance (L : List ℤ) : Decidable (IsGoodWord L) :=
  decidable_of_iff (∀ j : Fin (L.length + 1), 1 ≤ j.val → 0 < prefSum L j.val)
    ⟨fun h j hj1 hj2 => h ⟨j, by omega⟩ hj1, fun h j hj1 => h j.val hj1 (by omega)⟩

def rotWord (L : List ℤ) (i : ℕ) : List ℤ := L.drop i ++ L.take i

lemma prefSum_succ (L : List ℤ) (i : ℕ) (hi : i < L.length) :
    prefSum L (i + 1) = prefSum L i + L[i] := by
  unfold prefSum
  rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]

lemma exists_prefSum_eq {L : List ℤ} (hstep : ∀ x ∈ L, x ≤ 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L.length) {v : ℤ}
    (hlo : prefSum L i ≤ v) (hhi : v ≤ prefSum L j) :
    ∃ r : ℕ, i ≤ r ∧ r ≤ j ∧ prefSum L r = v := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact ⟨0, le_rfl, le_rfl, le_antisymm hlo hhi⟩
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨j + 1, le_rfl, le_rfl, le_antisymm hlo hhi⟩
    · rcases eq_or_lt_of_le hhi with rfl | hlt_v
      · exact ⟨j + 1, hij, le_rfl, rfl⟩
      · have hs := prefSum_succ L j (by omega)
        have hle1 : L[j] ≤ 1 := hstep _ (List.getElem_mem (by omega))
        have hv' : v ≤ prefSum L j := by omega
        obtain ⟨r, hr1, hr2, hreq⟩ := ih (by omega) (by omega) hv'
        exact ⟨r, hr1, by omega, hreq⟩

lemma rotWord_length (L : List ℤ) (i : ℕ) : (rotWord L i).length = L.length := by
  simp [rotWord]; omega

lemma rotWord_sum (L : List ℤ) (i : ℕ) : (rotWord L i).sum = L.sum := by
  rw [rotWord, List.sum_append, add_comm, ← List.sum_append, List.take_append_drop]

lemma rotWord_step {L : List ℤ} (hstep : ∀ x ∈ L, x ≤ 1) (i : ℕ) :
    ∀ x ∈ rotWord L i, x ≤ 1 := fun x hx => by
  rw [rotWord, List.mem_append] at hx
  rcases hx with h | h
  · exact hstep x (List.mem_of_mem_drop h)
  · exact hstep x (List.mem_of_mem_take h)

lemma rotWord_rotWord (L : List ℤ) {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    rotWord (rotWord L i) j = rotWord L ((i + j) % L.length) := by
  have hlen : 0 < L.length := by omega
  by_cases hsum : i + j < L.length
  · rw [Nat.mod_eq_of_lt hsum]
    simp only [rotWord]
    have hd : (L.drop i ++ L.take i).drop j = L.drop (i + j) ++ L.take i := by
      rw [List.drop_append]
      have h1 : (L.drop i).length = L.length - i := List.length_drop
      rw [h1, show j - (L.length - i) = 0 by omega, List.drop_zero, List.drop_drop]
    have ht : (L.drop i ++ L.take i).take j = (L.drop i).take j := by
      rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    have htk : L.take i ++ (L.drop i).take j = L.take (i + j) := by
      rw [← List.take_append_drop i (L.take (i + j))]
      congr 1
      · rw [List.take_take, min_eq_left (by omega)]
      · rw [List.drop_take]; simp
    rw [hd, ht, List.append_assoc, htk]
  · have hmod : (i + j) % L.length = i + j - L.length := by
      have := Nat.mod_eq_sub_mod (by omega : L.length ≤ i + j)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    simp only [rotWord]
    have h1 : (L.drop i).length = L.length - i := List.length_drop
    have hd : (L.drop i ++ L.take i).drop j = (L.take i).drop (i + j - L.length) := by
      rw [List.drop_append, h1, List.drop_eq_nil_of_le (by omega), List.nil_append]
      congr 1; omega
    have ht : (L.drop i ++ L.take i).take j = L.drop i ++ (L.take i).take (i + j - L.length) := by
      rw [List.take_append, h1, List.take_of_length_le (by omega)]
      congr 2; omega
    rw [hd, ht, List.take_take, min_eq_left (by omega), ← List.append_assoc]
    have hsp : L.drop (i + j - L.length) = (L.take i).drop (i + j - L.length) ++ L.drop i := by
      have htmp : L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
      conv_lhs => arg 2; rw [htmp]
      rw [List.drop_append, List.length_take, min_eq_left hi.le,
        show i + j - L.length - i = 0 by omega, List.drop_zero]
    rw [← hsp]

lemma prefSum_rotWord_le (L : List ℤ) {i r : ℕ} (h : i + r ≤ L.length) :
    prefSum (rotWord L i) r = prefSum L (i + r) - prefSum L i := by
  unfold prefSum rotWord
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have hsp : L.take (i + r) = L.take i ++ (L.drop i).take r := by
    rw [← List.take_append_drop i (L.take (i + r))]
    congr 1
    · rw [List.take_take, min_eq_left (by omega)]
    · rw [List.drop_take]; simp
  rw [hsp, List.sum_append]; omega

lemma prefSum_rotWord_gt (L : List ℤ) {i r : ℕ} (hi : i ≤ L.length) (hr : r ≤ L.length)
    (hgt : L.length < i + r) :
    prefSum (rotWord L i) r = L.sum + prefSum L (i + r - L.length) - prefSum L i := by
  unfold prefSum rotWord
  have h1 : (L.drop i).length = L.length - i := List.length_drop
  rw [List.take_append, h1, List.take_of_length_le (by omega), List.take_take,
    min_eq_left (by omega), List.sum_append]
  have hL : L.sum = (L.take i).sum + (L.drop i).sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hr' : r - (L.length - i) = i + r - L.length := by omega
  rw [hr']; omega

lemma card_good_rotWord {L : List ℤ} (hstep : ∀ x ∈ L, x ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (hsum : L.sum = (k : ℤ)) :
    ((Finset.range L.length).filter (fun i => IsGoodWord (rotWord L i))).card = k := by
  have hlen_pos : 0 < L.length := by
    by_contra h0; push Not at h0
    have := List.eq_nil_of_length_eq_zero (by omega : L.length = 0)
    subst this; simp at hsum; omega
  -- First find a good rotation M = rotWord L i₀ using the last minimum of prefSum L
  let vals := (Finset.range L.length).image (prefSum L)
  have hvals_ne : vals.Nonempty := ⟨prefSum L 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlen_pos)⟩
  let μ := vals.min' hvals_ne
  let mins := (Finset.range L.length).filter (fun i => prefSum L i = μ)
  have hmins_ne : mins.Nonempty := by
    obtain ⟨i, hi, hμ⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hμ⟩⟩
  let i₀ := mins.max' hmins_ne
  have hi₀_lt : i₀ < L.length := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem mins hmins_ne)).1
  have hi₀_eq : prefSum L i₀ = μ := (Finset.mem_filter.mp (Finset.max'_mem mins hmins_ne)).2
  have hμ_le0 : μ ≤ 0 := by
    have := Finset.min'_le vals (prefSum L 0) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlen_pos))
    simpa [prefSum] using this
  have hgood0 : IsGoodWord (rotWord L i₀) := fun r hr1 hr2 => by
    rw [rotWord_length] at hr2
    by_cases hle : i₀ + r ≤ L.length
    · rw [prefSum_rotWord_le L hle, hi₀_eq]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, show prefSum L L.length = L.sum by simp [prefSum], hsum]; omega
      · have hge : μ ≤ prefSum L (i₀ + r) :=
          Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt))
        have hne : prefSum L (i₀ + r) ≠ μ := fun he => by
          have := Finset.le_max' mins (i₀ + r) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, he⟩)
          omega
        omega
    · rw [prefSum_rotWord_gt L hi₀_lt.le hr2 (by omega), hsum, hi₀_eq]
      have hge : μ ≤ prefSum L (i₀ + r - L.length) :=
        Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      omega
  set M := rotWord L i₀
  have hMlen : M.length = L.length := rotWord_length L i₀
  have hMsum : M.sum = (k : ℤ) := by rw [rotWord_sum, hsum]
  have hMstep : ∀ x ∈ M, x ≤ 1 := rotWord_step hstep i₀
  have hrot_card :
      ((Finset.range L.length).filter (fun i => IsGoodWord (rotWord L i))).card =
      ((Finset.range M.length).filter (fun j => IsGoodWord (rotWord M j))).card := by
    refine Finset.card_bij (fun i hi => (i + L.length - i₀) % L.length) ?_ ?_ ?_
    · intro i hi
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hgi := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hMlen]; exact Nat.mod_lt _ hlen_pos), ?_⟩
      have heq : rotWord M ((i + L.length - i₀) % L.length) = rotWord L i := by
        rw [rotWord_rotWord L hi₀_lt (Nat.mod_lt _ hlen_pos)]
        congr 1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i₀ + (i + L.length - i₀) = i + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi']
      rwa [heq]
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
      have hm1 : (i₁ + L.length - i₀) % L.length = (i₂ + L.length - i₀) % L.length := heq
      by_cases c1 : i₁ < i₀ <;> by_cases c2 : i₂ < i₀
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm1; omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show i₂ + L.length - i₀ = (i₂ - i₀) + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm1; omega
      · rw [show i₁ + L.length - i₀ = (i₁ - i₀) + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hm1; omega
      · rw [show i₁ + L.length - i₀ = (i₁ - i₀) + L.length by omega,
          show i₂ + L.length - i₀ = (i₂ - i₀) + L.length by omega,
          Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm1; omega
    · intro j hj
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      rw [hMlen] at hj'
      have hgj := (Finset.mem_filter.mp hj).2
      refine ⟨(i₀ + j) % L.length, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hlen_pos), ?_⟩, ?_⟩
      · rwa [← rotWord_rotWord L hi₀_lt hj']
      · have hmod : ((i₀ + j) % L.length + L.length - i₀) % L.length = j := by
          by_cases hs : i₀ + j < L.length
          · rw [Nat.mod_eq_of_lt hs, show i₀ + j + L.length - i₀ = j + L.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj']
          · have hsub : (i₀ + j) % L.length = i₀ + j - L.length := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub, show i₀ + j - L.length + L.length - i₀ = j by omega, Nat.mod_eq_of_lt hj']
        exact hmod
  rw [hrot_card]
  -- Bijection between good rotations of M and Finset.range k via v ↦ last index j with prefSum M j = v
  let G := (Finset.range M.length).filter (fun j => IsGoodWord (rotWord M j))
  have hbij : G.card = (Finset.range k).card := by
    refine Finset.card_bij (fun j _ => (prefSum M j).toNat) ?_ ?_ ?_
    · intro j hj
      have hj_lt : j < M.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hgj := (Finset.mem_filter.mp hj).2
      have hv_nn : 0 ≤ prefSum M j := by
        rcases eq_or_ne j 0 with rfl | hne
        · simp [prefSum]
        · exact (hgood0 j (by omega) hj_lt.le).le
      have hv_lt : prefSum M j < (k : ℤ) := by
        have hpos := hgj (M.length - j) (by omega) (by simp only [rotWord_length, hMlen]; exact Nat.sub_le _ _)
        rw [prefSum_rotWord_le M (by omega), show j + (M.length - j) = M.length by omega,
          show prefSum M M.length = M.sum by simp [prefSum], hMsum] at hpos
        omega
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1_lt : j₁ < M.length := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2_lt : j₂ < M.length := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hg1 := (Finset.mem_filter.mp hj₁).2
      have hg2 := (Finset.mem_filter.mp hj₂).2
      have hnn1 : 0 ≤ prefSum M j₁ := by
        rcases eq_or_ne j₁ 0 with rfl | _
        · simp [prefSum]
        · exact (hgood0 j₁ (by omega) h1_lt.le).le
      have hnn2 : 0 ≤ prefSum M j₂ := by
        rcases eq_or_ne j₂ 0 with rfl | _
        · simp [prefSum]
        · exact (hgood0 j₂ (by omega) h2_lt.le).le
      have hp_eq : prefSum M j₁ = prefSum M j₂ := by omega
      rcases lt_trichotomy j₁ j₂ with hlt | he | hgt
      · have hpos := hg1 (j₂ - j₁) (by omega) (by rw [rotWord_length]; omega)
        rw [prefSum_rotWord_le M (by omega), show j₁ + (j₂ - j₁) = j₂ by omega] at hpos
        omega
      · exact he
      · have hpos := hg2 (j₁ - j₂) (by omega) (by rw [rotWord_length]; omega)
        rw [prefSum_rotWord_le M (by omega), show j₂ + (j₁ - j₂) = j₁ by omega] at hpos
        omega
    · intro v hv
      have hv_lt : v < k := Finset.mem_range.mp hv
      have hS_ne : ((Finset.range M.length).filter (fun j => prefSum M j = (v : ℤ))).Nonempty := by
        obtain ⟨r, _, hr2, hreq⟩ := exists_prefSum_eq hMstep (Nat.zero_le M.length) le_rfl
          (v := (v : ℤ)) (by simp [prefSum]) (by simp [prefSum, hMsum]; omega)
        have hlt : r < M.length := by
          rcases eq_or_lt_of_le hr2 with rfl | hlt
          · simp [prefSum, hMsum] at hreq; omega
          · exact hlt
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hreq⟩⟩
      let j := ((Finset.range M.length).filter (fun r => prefSum M r = (v : ℤ))).max' hS_ne
      have hj_lt : j < M.length := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).1
      have hj_eq : prefSum M j = (v : ℤ) := (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, fun r hr1 hr2 => ?_⟩, by omega⟩
      rw [rotWord_length] at hr2
      by_cases hle : j + r ≤ M.length
      · rw [prefSum_rotWord_le M hle, hj_eq]
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, show prefSum M M.length = M.sum by simp [prefSum], hMsum]; omega
        · by_contra hle_v; push Not at hle_v
          obtain ⟨r', hr'1, hr'2, hreq'⟩ := exists_prefSum_eq hMstep (show j + r ≤ M.length by omega) le_rfl
            (v := (v : ℤ)) (by omega) (by simp [prefSum, hMsum]; omega)
          have hr'_lt : r' < M.length := by
            rcases eq_or_lt_of_le hr'2 with rfl | hlt'
            · simp [prefSum, hMsum] at hreq'; omega
            · exact hlt'
          have := Finset.le_max' ((Finset.range M.length).filter (fun r => prefSum M r = (v : ℤ)))
            r' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr'_lt, hreq'⟩)
          omega
      · rw [prefSum_rotWord_gt M hj_lt.le hr2 (by omega), hMsum, hj_eq]
        have hnn : 0 ≤ prefSum M (j + r - M.length) :=
          (hgood0 (j + r - M.length) (by omega) (by rw [hMlen]; omega)).le
        omega
  simpa using hbij


/-! ### Part 3b: Fuss-Catalan counts, ballot convolution, Rothe-Hagen, and `G_m(t)` -/

def wordOf (m : ℕ) {L : ℕ} (S : Finset (Fin L)) : List ℤ :=
  List.ofFn (fun i : Fin L => if i ∈ S then (1 - (m : ℤ)) else 1)

def rotSet {L : ℕ} (i : ℕ) (S : Finset (Fin L)) : Finset (Fin L) :=
  if hL : 0 < L then
    let r := i % L
    have hr : r < L := Nat.mod_lt _ hL
    S.map ⟨fun k => ⟨(k.val + L - r) % L, Nat.mod_lt _ hL⟩, fun a b hab => by
      have h1 : (a.val + L - r) % L = (b.val + L - r) % L := Fin.mk.inj hab
      have ha : a.val < L := a.isLt
      have hb : b.val < L := b.isLt
      apply Fin.ext
      by_cases ca : a.val < r <;> by_cases cb : b.val < r
      · rw [Nat.mod_eq_of_lt (a := a.val + L - r) (by omega),
          Nat.mod_eq_of_lt (a := b.val + L - r) (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (a := a.val + L - r) (by omega),
          show b.val + L - r = (b.val - r) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (a := b.val - r) (by omega)] at h1; omega
      · rw [show a.val + L - r = (a.val - r) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (a := a.val - r) (by omega),
          Nat.mod_eq_of_lt (a := b.val + L - r) (by omega)] at h1; omega
      · rw [show a.val + L - r = (a.val - r) + L by omega,
          show b.val + L - r = (b.val - r) + L by omega,
          Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (a := a.val - r) (by omega),
          Nat.mod_eq_of_lt (a := b.val - r) (by omega)] at h1; omega⟩
  else S

lemma mem_rotSet {L : ℕ} (hL : 0 < L) (i : ℕ) (hi : i < L) (S : Finset (Fin L)) (j : Fin L) :
    j ∈ rotSet i S ↔ (⟨(i + j.val) % L, Nat.mod_lt _ hL⟩ : Fin L) ∈ S := by
  simp only [rotSet, dif_pos hL, Finset.mem_map, Function.Embedding.coeFn_mk, Nat.mod_eq_of_lt hi]
  constructor
  · rintro ⟨k, hk, hkj⟩
    have hkj' : (k.val + L - i) % L = j.val := congrArg Fin.val hkj
    have heq : (⟨(i + j.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = k := by
      apply Fin.ext; dsimp only
      rw [← hkj', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i + (k.val + L - i) = k.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    rwa [heq]
  · intro hmem
    refine ⟨⟨(i + j.val) % L, Nat.mod_lt _ hL⟩, hmem, ?_⟩
    apply Fin.ext; dsimp only
    by_cases hs : i + j.val < L
    · rw [Nat.mod_eq_of_lt hs, show i + j.val + L - i = j.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have hsub : (i + j.val) % L = i + j.val - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub, show i + j.val - L + L - i = j.val by omega, Nat.mod_eq_of_lt j.isLt]

lemma rotSet_card {L : ℕ} (i : ℕ) (S : Finset (Fin L)) : (rotSet i S).card = S.card := by
  unfold rotSet
  split_ifs with hL
  · exact Finset.card_map _
  · rfl

lemma rotSet_rotSet_cancel {L : ℕ} (hL : 0 < L) (i : ℕ) (hi : i < L) (S : Finset (Fin L)) :
    rotSet ((L - i) % L) (rotSet i S) = S := by
  ext j
  rw [mem_rotSet hL ((L - i) % L) (Nat.mod_lt _ hL), mem_rotSet hL i hi]
  have heq : (⟨(i + ((L - i) % L + j.val) % L) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := by
    apply Fin.ext; dsimp only
    rw [show (i + ((L - i) % L + j.val) % L) % L = (i + (L - i + j.val)) % L by
      simp [Nat.add_mod],
      show i + (L - i + j.val) = j.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  rw [heq]

lemma wordOf_length (m : ℕ) {L : ℕ} (S : Finset (Fin L)) : (wordOf m S).length = L := by
  simp [wordOf]

lemma wordOf_step (m : ℕ) {L : ℕ} (S : Finset (Fin L)) : ∀ x ∈ wordOf m S, x ≤ 1 := by
  intro x hx
  simp only [wordOf, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  split_ifs <;> omega

lemma wordOf_getElem (m : ℕ) {L : ℕ} (S : Finset (Fin L)) (i : ℕ) (hi : i < L) :
    (wordOf m S)[i]'(by rw [wordOf_length]; exact hi) =
      if (⟨i, hi⟩ : Fin L) ∈ S then (1 - (m : ℤ)) else 1 := by
  simp [wordOf]

lemma prefSum_wordOf (m : ℕ) {L : ℕ} (S : Finset (Fin L)) (r : ℕ) (hr : r ≤ L) :
    prefSum (wordOf m S) r =
      (r : ℤ) - (m : ℤ) * ((S.filter (fun k : Fin L => k.val < r)).card : ℤ) := by
  induction r with
  | zero => simp [prefSum]
  | succ r ih =>
    rw [prefSum_succ (wordOf m S) r (by rw [wordOf_length]; omega),
      ih (by omega), wordOf_getElem m S r (by omega)]
    have hsplit : (S.filter (fun k : Fin L => k.val < r + 1)).card =
        (S.filter (fun k : Fin L => k.val < r)).card +
          if (⟨r, by omega⟩ : Fin L) ∈ S then 1 else 0 := by
      by_cases hmem : (⟨r, by omega⟩ : Fin L) ∈ S
      · rw [if_pos hmem]
        have heq : S.filter (fun k : Fin L => k.val < r + 1) =
            insert ⟨r, by omega⟩ (S.filter (fun k : Fin L => k.val < r)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hk, hlt⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with he | hlt'
            · left; exact he
            · right; exact ⟨hk, hlt'⟩
          · rintro (he | ⟨hk, hlt⟩)
            · subst he; exact ⟨hmem, Nat.lt_succ_self _⟩
            · exact ⟨hk, Nat.lt_succ_of_lt hlt⟩
        rw [heq, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg hmem, add_zero]
        congr 1; ext k; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hk, hlt⟩
          refine ⟨hk, ?_⟩
          by_contra hge
          have he : k = ⟨r, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact hmem (he ▸ hk)
        · rintro ⟨hk, hlt⟩; exact ⟨hk, Nat.lt_succ_of_lt hlt⟩
    rw [hsplit]
    split_ifs <;> push_cast <;> ring

lemma wordOf_sum (m : ℕ) {L : ℕ} (S : Finset (Fin L)) :
    (wordOf m S).sum = (L : ℤ) - (m : ℤ) * (S.card : ℤ) := by
  have := prefSum_wordOf m S L le_rfl
  have h1 : prefSum (wordOf m S) L = (wordOf m S).sum := by
    unfold prefSum; rw [List.take_of_length_le (by rw [wordOf_length])]
  rw [h1] at this
  have hfilt : S.filter (fun k : Fin L => k.val < L) = S :=
    Finset.filter_true_of_mem fun k _ => k.isLt
  rwa [hfilt] at this

lemma rotWord_wordOf (m : ℕ) {L : ℕ} (hL : 0 < L) (S : Finset (Fin L)) (i : ℕ) (hi : i < L) :
    rotWord (wordOf m S) i = wordOf m (rotSet i S) := by
  apply List.ext_getElem
  · rw [rotWord_length, wordOf_length, wordOf_length]
  · intro j h1 h2
    have hj : j < L := by rwa [wordOf_length] at h2
    rw [wordOf_getElem m (rotSet i S) j hj]
    have hmem := mem_rotSet hL i hi S ⟨j, hj⟩
    rw [if_congr hmem rfl rfl]
    simp only [rotWord]
    by_cases hlt : j < L - i
    · rw [List.getElem_append_left (by rw [List.length_drop, wordOf_length]; omega),
        List.getElem_drop, wordOf_getElem m S (i + j) (by omega)]
      simp only [Nat.mod_eq_of_lt (by omega : i + j < L)]
    · rw [List.getElem_append_right (by rw [List.length_drop, wordOf_length]; omega),
        List.getElem_take]
      have hlen : (L - i) = ((wordOf m S).drop i).length := by rw [List.length_drop, wordOf_length]
      have hget : (wordOf m S)[j - ((wordOf m S).drop i).length]'(by rw [← hlen, wordOf_length]; omega) =
          (wordOf m S)[j - (L - i)]'(by rw [wordOf_length]; omega) := by
        congr 1; rw [← hlen]
      rw [hget, wordOf_getElem m S (j - (L - i)) (by omega)]
      have hm : (i + j) % L = j - (L - i) := by
        have := Nat.mod_eq_sub_mod (by omega : L ≤ i + j)
        rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hm]

def goodSets (m n p : ℕ) : Finset (Finset (Fin (m * n + p))) :=
  (Finset.powersetCard n (Finset.univ : Finset (Fin (m * n + p)))).filter
    (fun S => IsGoodWord (wordOf m S))

def goodCount (m p n : ℕ) : ℕ := (goodSets m n p).card

lemma goodCount_raney (m p n : ℕ) (hp : 1 ≤ p) :
    (m * n + p) * goodCount m p n = p * (m * n + p).choose n := by
  set L := m * n + p
  have hL : 0 < L := by omega
  let P := Finset.powersetCard n (Finset.univ : Finset (Fin L))
  let R := (P ×ˢ Finset.range L).filter (fun pair => IsGoodWord (rotWord (wordOf m pair.1) pair.2))
  have hcard1 : R.card = p * L.choose n := by
    have hsum : R.card = ∑ S ∈ P, ((Finset.range L).filter (fun i => IsGoodWord (rotWord (wordOf m S) i))).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hconst : ∀ S ∈ P,
        ((Finset.range L).filter (fun i => IsGoodWord (rotWord (wordOf m S) i))).card = p := by
      intro S hS
      have hScard : S.card = n := (Finset.mem_powersetCard.mp hS).2
      have hsumS : (wordOf m S).sum = (p : ℤ) := by
        rw [wordOf_sum, hScard]; dsimp only [L]; push_cast; ring
      have hlen : (wordOf m S).length = L := wordOf_length m S
      simpa [hlen] using card_good_rotWord (wordOf_step m S) hp hsumS
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcard2 : R.card = L * goodCount m p n := by
    have hsum : R.card = ∑ i ∈ Finset.range L,
        (P.filter (fun S => IsGoodWord (rotWord (wordOf m S) i))).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]
    rw [hsum]
    have hconst : ∀ i ∈ Finset.range L,
        (P.filter (fun S => IsGoodWord (rotWord (wordOf m S) i))).card = goodCount m p n := by
      intro i hi
      have hi_lt : i < L := Finset.mem_range.mp hi
      unfold goodCount goodSets
      refine Finset.card_bij (fun S _ => rotSet i S) ?_ ?_ ?_
      · intro S hS
        have ⟨hSP, hSg⟩ := Finset.mem_filter.mp hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [rotSet_card, (Finset.mem_powersetCard.mp hSP).2]⟩, ?_⟩
        rwa [← rotWord_wordOf m hL S i hi_lt]
      · intro S₁ _ S₂ _ heq
        have := congrArg (rotSet ((L - i) % L)) heq
        rwa [rotSet_rotSet_cancel hL i hi_lt, rotSet_rotSet_cancel hL i hi_lt] at this
      · intro T hT
        have ⟨hTP, hTg⟩ := Finset.mem_filter.mp hT
        refine ⟨rotSet ((L - i) % L) T, ?_, ?_⟩
        · have hback : rotSet i (rotSet ((L - i) % L) T) = T := by
            ext j
            rw [mem_rotSet hL i hi_lt, mem_rotSet hL ((L - i) % L) (Nat.mod_lt _ hL)]
            have heq : (⟨((L - i) % L + (i + j.val) % L) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := by
              apply Fin.ext; dsimp only
              rw [Nat.add_mod ((L - i) % L) ((i + j.val) % L), Nat.mod_mod, Nat.mod_mod,
                ← Nat.add_mod, show L - i + (i + j.val) = j.val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            rw [heq]
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by rw [rotSet_card, (Finset.mem_powersetCard.mp hTP).2]⟩, ?_⟩
          rwa [rotWord_wordOf m hL _ i hi_lt, hback]
        · ext j
          rw [mem_rotSet hL i hi_lt, mem_rotSet hL ((L - i) % L) (Nat.mod_lt _ hL)]
          have heq : (⟨((L - i) % L + (i + j.val) % L) % L, Nat.mod_lt _ hL⟩ : Fin L) = j := by
            apply Fin.ext; dsimp only
            rw [Nat.add_mod ((L - i) % L) ((i + j.val) % L), Nat.mod_mod, Nat.mod_mod,
              ← Nat.add_mod, show L - i + (i + j.val) = j.val + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          rw [heq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_range]
  linarith

lemma goodCount_zero (m p : ℕ) (hp : 1 ≤ p) : goodCount m p 0 = 1 := by
  have h := goodCount_raney m p 0 hp
  simp only [mul_zero, zero_add, Nat.choose_zero_right, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by linarith)

lemma goodCount_one_real (m n : ℕ) :
    (goodCount m 1 n : ℝ) = ((m * n + 1).choose n : ℝ) / ((m : ℝ) * (n : ℝ) + 1) := by
  have h := goodCount_raney m 1 n le_rfl
  have hr : ((m : ℝ) * (n : ℝ) + 1) * (goodCount m 1 n : ℝ) = ((m * n + 1).choose n : ℝ) := by
    exact_mod_cast (by simpa using h : (m * n + 1) * goodCount m 1 n = (m * n + 1).choose n)
  exact (eq_div_iff (by positivity : (m : ℝ) * (n : ℝ) + 1 ≠ 0)).mpr (by linarith)

lemma goodCount_add (m p q n : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    goodCount m (p + q) n =
      ∑ a ∈ Finset.range (n + 1), goodCount m p a * goodCount m q (n - a) := by
  set L := m * n + (p + q)
  have hgood_split : ∀ (S : Finset (Fin L)), S ∈ goodSets m n (p + q) →
      ∃! r : ℕ, r ≤ L ∧ prefSum (wordOf m S) r = (p : ℤ) ∧
        (∀ j : ℕ, r < j → j ≤ L → (p : ℤ) < prefSum (wordOf m S) j) := by
    intro S hS
    have ⟨hSP, hSg⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = n := (Finset.mem_powersetCard.mp hSP).2
    have hsum : prefSum (wordOf m S) L = (p : ℤ) + (q : ℤ) := by
      rw [show prefSum (wordOf m S) L = (wordOf m S).sum by
        unfold prefSum; rw [List.take_of_length_le (by rw [wordOf_length])],
        wordOf_sum, hScard]
      dsimp only [L]; push_cast; ring
    let Z := (Finset.range (L + 1)).filter (fun r => prefSum (wordOf m S) r = (p : ℤ))
    have hZne : Z.Nonempty := by
      obtain ⟨r, _, hr2, hreq⟩ := exists_prefSum_eq (wordOf_step m S) (Nat.zero_le L)
        (by rw [wordOf_length]) (v := (p : ℤ)) (by simp [prefSum]) (by omega)
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hreq⟩⟩
    let r₀ := Z.max' hZne
    have hr₀_mem := Finset.mem_filter.mp (Finset.max'_mem Z hZne)
    have hr₀_le : r₀ ≤ L := by have := Finset.mem_range.mp hr₀_mem.1; omega
    have hr₀_eq : prefSum (wordOf m S) r₀ = (p : ℤ) := hr₀_mem.2
    have hr₀_gt : ∀ j : ℕ, r₀ < j → j ≤ L → (p : ℤ) < prefSum (wordOf m S) j := by
      intro j hj1 hj2
      by_contra hle; push Not at hle
      obtain ⟨r'', hr''1, hr''2, hreq''⟩ := exists_prefSum_eq (wordOf_step m S) hj2
        (by rw [wordOf_length]) (v := (p : ℤ)) hle (by omega)
      have := Finset.le_max' Z r'' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hreq''⟩)
      omega
    refine ⟨r₀, ⟨hr₀_le, hr₀_eq, hr₀_gt⟩, fun r ⟨hr1, hreq, hrgt⟩ => ?_⟩
    rcases lt_trichotomy r r₀ with hlt | he | hgt
    · have := hrgt r₀ hlt hr₀_le; omega
    · exact he
    · have := hr₀_gt r hgt hr1; omega
  let T := (Finset.range (n + 1)).sigma (fun a => goodSets m a p ×ˢ goodSets m (n - a) q)
  have hTcard : T.card = ∑ a ∈ Finset.range (n + 1), goodCount m p a * goodCount m q (n - a) := by
    simp [T, Finset.card_sigma, Finset.card_product, goodCount]
  rw [← hTcard]; unfold goodCount
  have hjoin_len : ∀ a : ℕ, a ≤ n → (m * a + p) + (m * (n - a) + q) = L := fun a ha => by
    dsimp only [L]
    have : m * a + m * (n - a) = m * n := by rw [← mul_add, show a + (n - a) = n by omega]
    omega
  let joinSet : (a : ℕ) → Finset (Fin (m * a + p)) → Finset (Fin (m * (n - a) + q)) → Finset (Fin L) :=
    fun a S₁ S₂ =>
      (Finset.univ : Finset (Fin L)).filter fun k =>
        if hk : k.val < m * a + p then (⟨k.val, hk⟩ : Fin (m * a + p)) ∈ S₁
        else if hk2 : k.val - (m * a + p) < m * (n - a) + q then
          (⟨k.val - (m * a + p), hk2⟩ : Fin (m * (n - a) + q)) ∈ S₂
        else False
  have hword_join : ∀ (a : ℕ) (ha : a ≤ n) (S₁ : Finset (Fin (m * a + p))) (S₂ : Finset (Fin (m * (n - a) + q))),
      wordOf m (joinSet a S₁ S₂) = wordOf m S₁ ++ wordOf m S₂ := by
    intro a ha S₁ S₂
    apply List.ext_getElem
    · rw [wordOf_length, List.length_append, wordOf_length, wordOf_length, hjoin_len a ha]
    · intro i h1 h2
      have hi : i < L := by rwa [wordOf_length] at h1
      rw [wordOf_getElem m (joinSet a S₁ S₂) i hi]
      by_cases hlt : i < m * a + p
      · rw [List.getElem_append_left (by rw [wordOf_length]; exact hlt),
          wordOf_getElem m S₁ i hlt]
        simp [joinSet, hlt]
      · have hlt2 : i - (m * a + p) < m * (n - a) + q := by have := hjoin_len a ha; omega
        rw [List.getElem_append_right (by rw [wordOf_length]; omega)]
        have hlen1 : (wordOf m S₁).length = m * a + p := wordOf_length m S₁
        have hidx : i - (wordOf m S₁).length = i - (m * a + p) := by rw [hlen1]
        simp only [hidx, wordOf_getElem m S₂ (i - (m * a + p)) hlt2, joinSet, Finset.mem_filter,
          Finset.mem_univ, true_and, dif_neg hlt, dif_pos hlt2]
  have hjoin_card : ∀ (a : ℕ) (ha : a ≤ n) (S₁ : Finset (Fin (m * a + p))) (S₂ : Finset (Fin (m * (n - a) + q))),
      (joinSet a S₁ S₂).card = S₁.card + S₂.card := by
    intro a ha S₁ S₂
    let f1 : Fin (m * a + p) ↪ Fin L := ⟨fun k => ⟨k.val, by have := hjoin_len a ha; omega⟩,
      fun x y h => Fin.ext (by simpa using h)⟩
    let f2 : Fin (m * (n - a) + q) ↪ Fin L := ⟨fun k => ⟨m * a + p + k.val, by have := hjoin_len a ha; omega⟩,
      fun x y h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
    have heq : joinSet a S₁ S₂ = S₁.map f1 ∪ S₂.map f2 := by
      ext k; simp only [joinSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · intro hk
        by_cases hlt : k.val < m * a + p
        · rw [dif_pos hlt] at hk; left; exact ⟨⟨k.val, hlt⟩, hk, rfl⟩
        · have hlt2 : k.val - (m * a + p) < m * (n - a) + q := by
            have := hjoin_len a ha; have := k.isLt; omega
          rw [dif_neg hlt, dif_pos hlt2] at hk
          right; exact ⟨⟨k.val - (m * a + p), hlt2⟩, hk, Fin.ext (by change m * a + p + (k.val - (m * a + p)) = k.val; omega)⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · change if h : x.val < m * a + p then (⟨x.val, h⟩ : Fin (m * a + p)) ∈ S₁ else _
          rw [dif_pos x.isLt]; exact hx
        · change if h : m * a + p + y.val < m * a + p then _ else _
          have hnot : ¬ (m * a + p + y.val < m * a + p) := by omega
          have hf2 : (f2 y).val = m * a + p + y.val := rfl
          rw [dif_neg hnot, dif_pos (by rw [hf2]; have := y.isLt; omega)]
          convert hy using 1
          exact Fin.ext (by change (f2 y).val - (m * a + p) = y.val; rw [hf2]; omega)
    have hdisj : Disjoint (S₁.map f1) (S₂.map f2) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hk1
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hk2
      have hv : m * a + p + y.val = x.val := congrArg Fin.val hy
      have := x.isLt; omega
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  symm
  refine Finset.card_bij (fun x _ => joinSet x.1 x.2.1 x.2.2) ?_ ?_ ?_
  · rintro ⟨a, S₁, S₂⟩ hx
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
    have ha : a ≤ n := by omega
    have ⟨hS₁P, hS₁g⟩ := Finset.mem_filter.mp hx.2.1
    have ⟨hS₂P, hS₂g⟩ := Finset.mem_filter.mp hx.2.2
    have hc1 : S₁.card = a := (Finset.mem_powersetCard.mp hS₁P).2
    have hc2 : S₂.card = n - a := (Finset.mem_powersetCard.mp hS₂P).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [hjoin_card a ha, hc1, hc2]; omega⟩, ?_⟩
    intro j hj1 hj2
    rw [wordOf_length] at hj2
    rw [hword_join a ha]
    have hlen1 : (wordOf m S₁).length = m * a + p := wordOf_length m S₁
    by_cases hle : j ≤ m * a + p
    · unfold prefSum
      rw [List.take_append_of_le_length (by rw [hlen1]; exact hle)]
      exact hS₁g j hj1 (by rw [hlen1]; exact hle)
    · unfold prefSum
      rw [List.take_append, hlen1, List.take_of_length_le (by rw [hlen1]; omega), List.sum_append]
      have hs1 : (wordOf m S₁).sum = (p : ℤ) := by rw [wordOf_sum, hc1]; push_cast; ring
      have hs2 : 0 < prefSum (wordOf m S₂) (j - (m * a + p)) :=
        hS₂g (j - (m * a + p)) (by omega) (by rw [wordOf_length]; have := hjoin_len a ha; omega)
      change 0 < (List.take (j - (m * a + p)) (wordOf m S₂)).sum at hs2
      change 0 < (wordOf m S₁).sum + (List.take (j - (m * a + p)) (wordOf m S₂)).sum
      rw [hs1]; omega
  · rintro ⟨a₁, S₁, S₂⟩ h1 ⟨a₂, T₁, T₂⟩ h2 heq
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at h1 h2
    have ha1 : a₁ ≤ n := by have := h1.1; omega
    have ha2 : a₂ ≤ n := by have := h2.1; omega
    have hw := congrArg (wordOf m) heq
    rw [hword_join a₁ ha1, hword_join a₂ ha2] at hw
    have hc1 : S₁.card = a₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1.2.1).1).2
    have hc2 : T₁.card = a₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2.2.1).1).2
    have hg1 : IsGoodWord (wordOf m S₂) := (Finset.mem_filter.mp h1.2.2).2
    have hg2 : IsGoodWord (wordOf m T₂) := (Finset.mem_filter.mp h2.2.2).2
    have hr1_eq : prefSum (wordOf m (joinSet a₁ S₁ S₂)) (m * a₁ + p) = (p : ℤ) := by
      rw [hword_join a₁ ha1]; unfold prefSum
      rw [List.take_append_of_le_length (by rw [wordOf_length]),
        List.take_of_length_le (by rw [wordOf_length]), wordOf_sum, hc1]
      push_cast; ring
    have hr2_eq : prefSum (wordOf m (joinSet a₂ T₁ T₂)) (m * a₂ + p) = (p : ℤ) := by
      rw [hword_join a₂ ha2]; unfold prefSum
      rw [List.take_append_of_le_length (by rw [wordOf_length]),
        List.take_of_length_le (by rw [wordOf_length]), wordOf_sum, hc2]
      push_cast; ring
    have hgt1 : ∀ j, m * a₁ + p < j → j ≤ L → (p : ℤ) < prefSum (wordOf m (joinSet a₁ S₁ S₂)) j := by
      intro j hj1 hj2
      rw [hword_join a₁ ha1]; unfold prefSum
      rw [List.take_append, wordOf_length, List.take_of_length_le (by rw [wordOf_length]; omega),
        List.sum_append, wordOf_sum, hc1]
      have hs2 := hg1 (j - (m * a₁ + p)) (by omega) (by rw [wordOf_length]; have := hjoin_len a₁ ha1; omega)
      unfold prefSum at hs2; push_cast; omega
    have hgt2 : ∀ j, m * a₂ + p < j → j ≤ L → (p : ℤ) < prefSum (wordOf m (joinSet a₂ T₁ T₂)) j := by
      intro j hj1 hj2
      rw [hword_join a₂ ha2]; unfold prefSum
      rw [List.take_append, wordOf_length, List.take_of_length_le (by rw [wordOf_length]; omega),
        List.sum_append, wordOf_sum, hc2]
      have hs2 := hg2 (j - (m * a₂ + p)) (by omega) (by rw [wordOf_length]; have := hjoin_len a₂ ha2; omega)
      unfold prefSum at hs2; push_cast; omega
    have hr_eq : m * a₁ + p = m * a₂ + p := by
      rcases lt_trichotomy (m * a₁ + p) (m * a₂ + p) with hlt | he | hgt
      · have := hgt1 (m * a₂ + p) hlt (by have := hjoin_len a₂ ha2; omega)
        rw [heq, hr2_eq] at this; omega
      · exact he
      · have := hgt2 (m * a₁ + p) hgt (by have := hjoin_len a₁ ha1; omega)
        rw [← heq, hr1_eq] at this; omega
    have ha_eq : a₁ = a₂ :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega)
    subst ha_eq
    have hS1_eq : S₁ = T₁ := by
      ext k
      have hmem := congrArg (fun S => (⟨k.val, by have := hjoin_len a₁ ha1; omega⟩ : Fin L) ∈ S) heq
      simpa [joinSet, k.isLt] using hmem
    have hS2_eq : S₂ = T₂ := by
      ext k
      have hmem := congrArg (fun S => (⟨m * a₁ + p + k.val, by have := hjoin_len a₁ ha1; omega⟩ : Fin L) ∈ S) heq
      have hnot : ¬ (m * a₁ + p + k.val < m * a₁ + p) := by omega
      simpa [joinSet, hnot, k.isLt] using hmem
    subst hS1_eq hS2_eq; rfl
  · intro S hS
    obtain ⟨r₀, ⟨hr₀_le, hr₀_eq, hr₀_gt⟩, _⟩ := hgood_split S hS
    have ⟨hSP, hSg⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = n := (Finset.mem_powersetCard.mp hSP).2
    let a := (S.filter (fun k : Fin L => k.val < r₀)).card
    have ha_le : a ≤ n := by
      calc a ≤ S.card := Finset.card_filter_le _ _
        _ = n := hScard
    have hr₀_form : r₀ = m * a + p := by
      have hp_eq := prefSum_wordOf m S r₀ hr₀_le
      rw [hr₀_eq] at hp_eq
      change (p : ℤ) = (r₀ : ℤ) - (m : ℤ) * (a : ℤ) at hp_eq
      omega
    let S₁ : Finset (Fin (m * a + p)) := (Finset.univ : Finset _).filter
      (fun k => (⟨k.val, by have := hjoin_len a ha_le; omega⟩ : Fin L) ∈ S)
    let S₂ : Finset (Fin (m * (n - a) + q)) := (Finset.univ : Finset _).filter
      (fun k => (⟨m * a + p + k.val, by have := hjoin_len a ha_le; omega⟩ : Fin L) ∈ S)
    have hS1_card : S₁.card = a := by
      dsimp only [a]
      refine Finset.card_bij (fun k _ => (⟨k.val, by
        have hkl : k.val < m * a + p := k.isLt
        have := hjoin_len a ha_le; omega⟩ : Fin L))
        (fun k hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, lt_of_lt_of_eq k.isLt hr₀_form.symm⟩)
        (fun x _ y _ h => Fin.ext (Fin.mk.inj h))
        (fun k hk => by
          have ⟨hkm, hklt⟩ := Finset.mem_filter.mp hk
          exact ⟨⟨k.val, by rw [← hr₀_form]; exact hklt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, Fin.ext rfl⟩)
    have hjoin_eq : joinSet a S₁ S₂ = S := by
      ext k; simp only [joinSet, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlt : k.val < m * a + p
      · simp [hlt]
      · have hlt2 : k.val - (m * a + p) < m * (n - a) + q := by
          have := hjoin_len a ha_le; have := k.isLt; omega
        simp only [dif_neg hlt, dif_pos hlt2]
        have hk_eq : (⟨m * a + p + (k.val - (m * a + p)), by have := hjoin_len a ha_le; omega⟩ : Fin L) = k :=
          Fin.ext (by dsimp only; omega)
        rw [hk_eq]
    have hS2_card : S₂.card = n - a := by
      have hc := hjoin_card a ha_le S₁ S₂
      rw [hjoin_eq, hScard, hS1_card] at hc
      omega
    have hS1_good : IsGoodWord (wordOf m S₁) := fun j hj1 hj2 => by
      rw [wordOf_length] at hj2
      have := hSg j hj1 (by rw [wordOf_length]; have := hjoin_len a ha_le; omega)
      rw [← hjoin_eq, hword_join a ha_le] at this
      unfold prefSum at this ⊢
      rwa [List.take_append_of_le_length (by rw [wordOf_length]; exact hj2)] at this
    have hS2_good : IsGoodWord (wordOf m S₂) := fun j hj1 hj2 => by
      rw [wordOf_length] at hj2
      have := hr₀_gt (m * a + p + j) (by omega) (by have := hjoin_len a ha_le; omega)
      rw [← hjoin_eq, hword_join a ha_le] at this
      unfold prefSum at this ⊢
      rw [List.take_append, wordOf_length, List.take_of_length_le (by rw [wordOf_length]; omega),
        List.sum_append, wordOf_sum, hS1_card, show m * a + p + j - (m * a + p) = j by omega] at this
      push_cast at this; omega
    refine ⟨⟨a, S₁, S₂⟩, ?_, hjoin_eq⟩
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
    exact ⟨by omega,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS1_card⟩, hS1_good⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS2_card⟩, hS2_good⟩⟩

lemma goodCount_one_succ (m N : ℕ) (hm : 1 ≤ m) :
    goodCount m 1 (N + 1) = goodCount m m N := by
  unfold goodCount goodSets
  have hlen : m * (N + 1) + 1 = (m * N + m) + 1 := by ring
  let lastFin : Fin (m * (N + 1) + 1) := ⟨m * N + m, by omega⟩
  refine Finset.card_bij (fun S _ =>
    (Finset.univ : Finset (Fin (m * N + m))).filter
      (fun k => (⟨k.val, by omega⟩ : Fin (m * (N + 1) + 1)) ∈ S)) ?_ ?_ ?_
  · intro S hS
    have ⟨hSP, hSg⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = N + 1 := (Finset.mem_powersetCard.mp hSP).2
    have hlast_mem : lastFin ∈ S := by
      have hpos := hSg (m * N + m) (by omega) (by rw [wordOf_length]; omega)
      have htot : prefSum (wordOf m S) (m * N + m + 1) = 1 := by
        rw [show m * N + m + 1 = m * (N + 1) + 1 by omega,
          show prefSum (wordOf m S) (m * (N + 1) + 1) = (wordOf m S).sum by
            unfold prefSum; rw [List.take_of_length_le (by rw [wordOf_length])],
          wordOf_sum, hScard]
        push_cast; ring
      rw [prefSum_succ (wordOf m S) (m * N + m) (by rw [wordOf_length]; omega)] at htot
      rw [wordOf_getElem m S (m * N + m) (by omega)] at htot
      by_contra hnot
      simp only [lastFin] at hnot
      rw [if_neg hnot] at htot
      omega
    let T : Finset (Fin (m * N + m)) :=
      (Finset.univ : Finset _).filter (fun k => (⟨k.val, by omega⟩ : Fin (m * (N + 1) + 1)) ∈ S)
    have hTcard : T.card = N := by
      have hbi : (S.erase lastFin).card = T.card := by
        refine Finset.card_bij (fun k hk => ⟨k.val, by
          have hne : k ≠ lastFin := (Finset.mem_erase.mp hk).1
          have hlt := k.isLt
          have : k.val ≠ m * N + m := fun h => hne (Fin.ext h)
          omega⟩)
          (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hk).2⟩)
          (fun a _ b _ h => Fin.ext (by simpa using h))
          (fun k hk => ⟨⟨k.val, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [lastFin] at this; omega,
              (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩)
      rw [← hbi, Finset.card_erase_of_mem hlast_mem, hScard]; omega
    have hTgood : IsGoodWord (wordOf m T) := fun j hj1 hj2 => by
      rw [wordOf_length] at hj2
      have hpref : prefSum (wordOf m T) j = prefSum (wordOf m S) j := by
        rw [prefSum_wordOf m T j hj2, prefSum_wordOf m S j (by omega)]
        congr 2
        exact_mod_cast (Finset.card_bij
          (s := T.filter (fun k : Fin (m * N + m) => k.val < j))
          (t := S.filter (fun k : Fin (m * (N + 1) + 1) => k.val < j))
          (fun k _ => (⟨k.val, by omega⟩ : Fin (m * (N + 1) + 1)))
          (fun k hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2,
            (Finset.mem_filter.mp hk).2⟩)
          (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
          (fun k hk => by
            have ⟨hkm, hklt⟩ := Finset.mem_filter.mp hk
            exact ⟨⟨k.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, hklt⟩,
              Fin.ext rfl⟩))
      rw [hpref]; exact hSg j hj1 (by rw [wordOf_length]; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, hTgood⟩
  · intro S₁ h1 S₂ h2 heq
    have hlast : ∀ S ∈ (Finset.powersetCard (N + 1) (Finset.univ : Finset (Fin (m * (N + 1) + 1)))).filter
        (fun S => IsGoodWord (wordOf m S)), lastFin ∈ S := fun S hS => by
      have ⟨hSP, hSg⟩ := Finset.mem_filter.mp hS
      have hScard : S.card = N + 1 := (Finset.mem_powersetCard.mp hSP).2
      have hpos := hSg (m * N + m) (by omega) (by rw [wordOf_length]; omega)
      have htot : prefSum (wordOf m S) (m * N + m + 1) = 1 := by
        rw [show m * N + m + 1 = m * (N + 1) + 1 by omega,
          show prefSum (wordOf m S) (m * (N + 1) + 1) = (wordOf m S).sum by
            unfold prefSum; rw [List.take_of_length_le (by rw [wordOf_length])],
          wordOf_sum, hScard]
        push_cast; ring
      rw [prefSum_succ (wordOf m S) (m * N + m) (by rw [wordOf_length]; omega),
        wordOf_getElem m S (m * N + m) (by omega)] at htot
      by_contra hnot; simp only [lastFin] at hnot; rw [if_neg hnot] at htot; omega
    ext k
    by_cases hk : k.val < m * N + m
    · have := congrArg (fun T => (⟨k.val, hk⟩ : Fin (m * N + m)) ∈ T) heq
      simpa using this
    · have hek : k = lastFin := Fin.ext (by dsimp [lastFin]; omega)
      subst hek; exact ⟨fun _ => hlast S₂ h2, fun _ => hlast S₁ h1⟩
  · intro T hT
    have ⟨hTP, hTg⟩ := Finset.mem_filter.mp hT
    have hTcard : T.card = N := (Finset.mem_powersetCard.mp hTP).2
    let f : Fin (m * N + m) ↪ Fin (m * (N + 1) + 1) :=
      ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
    let S : Finset (Fin (m * (N + 1) + 1)) := insert lastFin (T.map f)
    have hnot : lastFin ∉ T.map f := by
      intro hmem; obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmem
      have hv : k.val = m * N + m := congrArg Fin.val hk
      have := k.isLt; omega
    have hScard : S.card = N + 1 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hTcard]
    have hSgood : IsGoodWord (wordOf m S) := fun j hj1 hj2 => by
      rw [wordOf_length] at hj2
      by_cases hle : j ≤ m * N + m
      · have hpref : prefSum (wordOf m S) j = prefSum (wordOf m T) j := by
          rw [prefSum_wordOf m S j (by omega), prefSum_wordOf m T j hle]
          congr 2
          exact_mod_cast (Finset.card_bij
            (s := S.filter (fun k : Fin (m * (N + 1) + 1) => k.val < j))
            (t := T.filter (fun k : Fin (m * N + m) => k.val < j))
            (fun k hk => ⟨k.val, by
              have := (Finset.mem_filter.mp hk).2; omega⟩)
            (fun k hk => by
              have ⟨hkm, hklt⟩ := Finset.mem_filter.mp hk
              rcases Finset.mem_insert.mp hkm with he | hm'
              · subst he; dsimp [lastFin] at hklt; omega
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hm'
                exact Finset.mem_filter.mpr ⟨ha, hklt⟩)
            (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
            (fun k hk => by
              have ⟨hkm, hklt⟩ := Finset.mem_filter.mp hk
              exact ⟨f k, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_map_of_mem f hkm), hklt⟩,
                Fin.ext rfl⟩))
        rw [hpref]; exact hTg j hj1 (by rw [wordOf_length]; exact hle)
      · have he : j = m * (N + 1) + 1 := by omega
        subst he
        rw [show prefSum (wordOf m S) (m * (N + 1) + 1) = (wordOf m S).sum by
          unfold prefSum; rw [List.take_of_length_le (by rw [wordOf_length])], wordOf_sum, hScard]
        push_cast; omega
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hSgood⟩, ?_⟩
    ext k
    simp only [S, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Fin.ext_iff]
    constructor
    · rintro (he | ⟨a, ha, hka⟩)
      · dsimp [lastFin] at he; omega
      · exact (Fin.ext hka : a = k) ▸ ha
    · intro hk; right; exact ⟨k, hk, rfl⟩

lemma rothe_hagen_zero (m n : ℕ) (hm : 2 ≤ m) :
    (m * (n + 1)).choose (n + 1) =
      m * ∑ k ∈ Finset.range (n + 1), (m * k).choose k * goodCount m (m - 1) (n - k) := by
  have hstep1 : (m * (n + 1)).choose (n + 1) = m * (m * (n + 1) - 1).choose n := by
    have hmul := Nat.add_one_mul_choose_eq (m * (n + 1) - 1) n
    have hpos : 1 ≤ m * (n + 1) := by nlinarith
    rw [show m * (n + 1) - 1 + 1 = m * (n + 1) by omega] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n + 1) (by linarith)
  rw [hstep1]; congr 1
  set L := m * n + (m - 1)
  have hLeq : m * (n + 1) - 1 = L := by
    dsimp only [L]; have : m * (n + 1) = m * n + m := by ring
    omega
  rw [hLeq, show L.choose n = (Finset.powersetCard n (Finset.univ : Finset (Fin L))).card by
    simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  let T := (Finset.range (n + 1)).sigma (fun k =>
    Finset.powersetCard k (Finset.univ : Finset (Fin (m * k))) ×ˢ goodSets m (n - k) (m - 1))
  have hTcard : T.card = ∑ k ∈ Finset.range (n + 1), (m * k).choose k * goodCount m (m - 1) (n - k) := by
    simp [T, Finset.card_sigma, Finset.card_product, Finset.card_powersetCard, goodCount]
  rw [← hTcard]
  have hjoin_len : ∀ k : ℕ, k ≤ n → m * k + (m * (n - k) + (m - 1)) = L := fun k hk => by
    dsimp only [L]
    have : m * k + m * (n - k) = m * n := by rw [← mul_add, show k + (n - k) = n by omega]
    omega
  let joinSet : (k : ℕ) → Finset (Fin (m * k)) → Finset (Fin (m * (n - k) + (m - 1))) → Finset (Fin L) :=
    fun k S₁ S₂ =>
      (Finset.univ : Finset (Fin L)).filter fun j =>
        if hj : j.val < m * k then (⟨j.val, hj⟩ : Fin (m * k)) ∈ S₁
        else if hj2 : j.val - m * k < m * (n - k) + (m - 1) then
          (⟨j.val - m * k, hj2⟩ : Fin (m * (n - k) + (m - 1))) ∈ S₂
        else False
  have hword_join : ∀ (k : ℕ) (hk : k ≤ n) (S₁ : Finset (Fin (m * k)))
      (S₂ : Finset (Fin (m * (n - k) + (m - 1)))),
      wordOf m (joinSet k S₁ S₂) = wordOf m S₁ ++ wordOf m S₂ := by
    intro k hk S₁ S₂
    apply List.ext_getElem
    · rw [wordOf_length, List.length_append, wordOf_length, wordOf_length, hjoin_len k hk]
    · intro i h1 h2
      have hi : i < L := by rwa [wordOf_length] at h1
      rw [wordOf_getElem m (joinSet k S₁ S₂) i hi]
      by_cases hlt : i < m * k
      · rw [List.getElem_append_left (by rw [wordOf_length]; exact hlt), wordOf_getElem m S₁ i hlt]
        simp [joinSet, hlt]
      · have hlt2 : i - m * k < m * (n - k) + (m - 1) := by have := hjoin_len k hk; omega
        rw [List.getElem_append_right (by rw [wordOf_length]; omega)]
        have hlen1 : (wordOf m S₁).length = m * k := wordOf_length m S₁
        simp only [hlen1, wordOf_getElem m S₂ (i - m * k) hlt2, joinSet, Finset.mem_filter,
          Finset.mem_univ, true_and, dif_neg hlt, dif_pos hlt2]
  have hjoin_card : ∀ (k : ℕ) (hk : k ≤ n) (S₁ : Finset (Fin (m * k)))
      (S₂ : Finset (Fin (m * (n - k) + (m - 1)))),
      (joinSet k S₁ S₂).card = S₁.card + S₂.card := by
    intro k hk S₁ S₂
    let f1 : Fin (m * k) ↪ Fin L := ⟨fun a => ⟨a.val, by have := hjoin_len k hk; omega⟩,
      fun a b h => Fin.ext (by simpa using h)⟩
    let f2 : Fin (m * (n - k) + (m - 1)) ↪ Fin L := ⟨fun a => ⟨m * k + a.val, by have := hjoin_len k hk; omega⟩,
      fun a b h => Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
    have heq : joinSet k S₁ S₂ = S₁.map f1 ∪ S₂.map f2 := by
      ext j; simp only [joinSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · intro hj
        by_cases hlt : j.val < m * k
        · rw [dif_pos hlt] at hj; left; exact ⟨⟨j.val, hlt⟩, hj, rfl⟩
        · have hlt2 : j.val - m * k < m * (n - k) + (m - 1) := by
            have := hjoin_len k hk; have := j.isLt; omega
          rw [dif_neg hlt, dif_pos hlt2] at hj
          right; exact ⟨⟨j.val - m * k, hlt2⟩, hj, Fin.ext (by change m * k + (j.val - m * k) = j.val; omega)⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · change if h : a.val < m * k then (⟨a.val, h⟩ : Fin (m * k)) ∈ S₁ else _
          rw [dif_pos a.isLt]; exact ha
        · change if h : m * k + b.val < m * k then _ else _
          have hnot : ¬ (m * k + b.val < m * k) := by omega
          have hf2 : (f2 b).val = m * k + b.val := rfl
          rw [dif_neg hnot, dif_pos (by rw [hf2]; have := b.isLt; omega)]
          convert hb using 1
          exact Fin.ext (by change (f2 b).val - m * k = b.val; rw [hf2]; omega)
    have hdisj : Disjoint (S₁.map f1) (S₂.map f2) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
      have hv : m * k + b.val = a.val := congrArg Fin.val hb
      have := a.isLt; omega
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  symm
  refine Finset.card_bij (fun x _ => joinSet x.1 x.2.1 x.2.2) ?_ ?_ ?_
  · rintro ⟨k, S₁, S₂⟩ hx
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
    have hk : k ≤ n := by omega
    have hc1 : S₁.card = k := (Finset.mem_powersetCard.mp hx.2.1).2
    have hc2 : S₂.card = n - k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hx.2.2).1).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [hjoin_card k hk, hc1, hc2]; omega⟩
  · rintro ⟨k₁, S₁, S₂⟩ h1 ⟨k₂, T₁, T₂⟩ h2 heq
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at h1 h2
    have hk1 : k₁ ≤ n := by omega
    have hk2 : k₂ ≤ n := by omega
    have hc1 : S₁.card = k₁ := (Finset.mem_powersetCard.mp h1.2.1).2
    have hc2 : T₁.card = k₂ := (Finset.mem_powersetCard.mp h2.2.1).2
    have hg1 : IsGoodWord (wordOf m S₂) := (Finset.mem_filter.mp h1.2.2).2
    have hg2 : IsGoodWord (wordOf m T₂) := (Finset.mem_filter.mp h2.2.2).2
    have hr1_eq : prefSum (wordOf m (joinSet k₁ S₁ S₂)) (m * k₁) = 0 := by
      rw [hword_join k₁ hk1]; unfold prefSum
      rw [List.take_append_of_le_length (by rw [wordOf_length]),
        List.take_of_length_le (by rw [wordOf_length]), wordOf_sum, hc1]
      push_cast; ring
    have hr2_eq : prefSum (wordOf m (joinSet k₂ T₁ T₂)) (m * k₂) = 0 := by
      rw [hword_join k₂ hk2]; unfold prefSum
      rw [List.take_append_of_le_length (by rw [wordOf_length]),
        List.take_of_length_le (by rw [wordOf_length]), wordOf_sum, hc2]
      push_cast; ring
    have hgt1 : ∀ j, m * k₁ < j → j ≤ L → 0 < prefSum (wordOf m (joinSet k₁ S₁ S₂)) j := by
      intro j hj1 hj2
      rw [hword_join k₁ hk1]; unfold prefSum
      rw [List.take_append, wordOf_length, List.take_of_length_le (by rw [wordOf_length]; omega),
        List.sum_append, wordOf_sum, hc1]
      have hs2 := hg1 (j - m * k₁) (by omega) (by rw [wordOf_length]; have := hjoin_len k₁ hk1; omega)
      unfold prefSum at hs2; push_cast; omega
    have hgt2 : ∀ j, m * k₂ < j → j ≤ L → 0 < prefSum (wordOf m (joinSet k₂ T₁ T₂)) j := by
      intro j hj1 hj2
      rw [hword_join k₂ hk2]; unfold prefSum
      rw [List.take_append, wordOf_length, List.take_of_length_le (by rw [wordOf_length]; omega),
        List.sum_append, wordOf_sum, hc2]
      have hs2 := hg2 (j - m * k₂) (by omega) (by rw [wordOf_length]; have := hjoin_len k₂ hk2; omega)
      unfold prefSum at hs2; push_cast; omega
    have hr_eq : m * k₁ = m * k₂ := by
      rcases lt_trichotomy (m * k₁) (m * k₂) with hlt | he | hgt
      · have := hgt1 (m * k₂) hlt (by have := hjoin_len k₂ hk2; omega)
        rw [heq, hr2_eq] at this; omega
      · exact he
      · have := hgt2 (m * k₁) hgt (by have := hjoin_len k₁ hk1; omega)
        rw [← heq, hr1_eq] at this; omega
    have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hr_eq
    subst hk_eq
    have hS1_eq : S₁ = T₁ := by
      ext a
      have := congrArg (fun S => (⟨a.val, by have := hjoin_len k₁ hk1; omega⟩ : Fin L) ∈ S) heq
      simpa [joinSet, a.isLt] using this
    have hS2_eq : S₂ = T₂ := by
      ext b
      have := congrArg (fun S => (⟨m * k₁ + b.val, by have := hjoin_len k₁ hk1; omega⟩ : Fin L) ∈ S) heq
      have hnot : ¬ (m * k₁ + b.val < m * k₁) := by omega
      simpa [joinSet, hnot, b.isLt] using this
    subst hS1_eq hS2_eq; rfl
  · intro S hS
    have hScard : S.card = n := (Finset.mem_powersetCard.mp hS).2
    have hsum : prefSum (wordOf m S) L = (m - 1 : ℕ) := by
      rw [show prefSum (wordOf m S) L = (wordOf m S).sum by
        unfold prefSum; rw [List.take_of_length_le (by rw [wordOf_length])],
        wordOf_sum, hScard]
      dsimp only [L]; push_cast; omega
    let Z := (Finset.range (L + 1)).filter (fun r => prefSum (wordOf m S) r = 0)
    have hZne : Z.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [prefSum]⟩⟩
    let r₀ := Z.max' hZne
    have hr₀_mem := Finset.mem_filter.mp (Finset.max'_mem Z hZne)
    have hr₀_le : r₀ ≤ L := by have := Finset.mem_range.mp hr₀_mem.1; omega
    have hr₀_eq : prefSum (wordOf m S) r₀ = 0 := hr₀_mem.2
    have hr₀_gt : ∀ j, r₀ < j → j ≤ L → 0 < prefSum (wordOf m S) j := by
      intro j hj1 hj2
      by_contra hle; push Not at hle
      obtain ⟨r', hr'1, hr'2, hreq'⟩ := exists_prefSum_eq (wordOf_step m S) hj2
        (by rw [wordOf_length]) (v := 0) hle (by omega)
      have := Finset.le_max' Z r' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hreq'⟩)
      omega
    let k := (S.filter (fun a : Fin L => a.val < r₀)).card
    have hk_le : k ≤ n := le_trans (Finset.card_filter_le _ _) hScard.le
    have hr₀_form : r₀ = m * k := by
      have hp_eq := prefSum_wordOf m S r₀ hr₀_le
      rw [hr₀_eq] at hp_eq
      change (0 : ℤ) = (r₀ : ℤ) - (m : ℤ) * (k : ℤ) at hp_eq
      omega
    let S₁ : Finset (Fin (m * k)) := (Finset.univ : Finset _).filter
      (fun a => (⟨a.val, by have := hjoin_len k hk_le; omega⟩ : Fin L) ∈ S)
    let S₂ : Finset (Fin (m * (n - k) + (m - 1))) := (Finset.univ : Finset _).filter
      (fun b => (⟨m * k + b.val, by have := hjoin_len k hk_le; omega⟩ : Fin L) ∈ S)
    have hS1_card : S₁.card = k := by
      dsimp only [k]
      refine Finset.card_bij (fun a _ => (⟨a.val, by
        have hal : a.val < m * k := a.isLt
        have := hjoin_len k hk_le; omega⟩ : Fin L))
        (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, lt_of_lt_of_eq a.isLt hr₀_form.symm⟩)
        (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
        (fun a ha => by
          have ⟨ham, halt⟩ := Finset.mem_filter.mp ha
          exact ⟨⟨a.val, by rw [← hr₀_form]; exact halt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ham⟩, Fin.ext rfl⟩)
    have hjoin_eq : joinSet k S₁ S₂ = S := by
      ext j; simp only [joinSet, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlt : j.val < m * k
      · simp [hlt]
      · have hlt2 : j.val - m * k < m * (n - k) + (m - 1) := by
          have := hjoin_len k hk_le; have := j.isLt; omega
        simp only [dif_neg hlt, dif_pos hlt2]
        have hj_eq : (⟨m * k + (j.val - m * k), by have := hjoin_len k hk_le; omega⟩ : Fin L) = j :=
          Fin.ext (by dsimp only; omega)
        rw [hj_eq]
    have hS2_card : S₂.card = n - k := by
      have hc := hjoin_card k hk_le S₁ S₂
      rw [hjoin_eq, hScard, hS1_card] at hc; omega
    have hS2_good : IsGoodWord (wordOf m S₂) := fun j hj1 hj2 => by
      rw [wordOf_length] at hj2
      have := hr₀_gt (m * k + j) (by omega) (by have := hjoin_len k hk_le; omega)
      rw [← hjoin_eq, hword_join k hk_le] at this
      unfold prefSum at this ⊢
      rw [List.take_append, wordOf_length, List.take_of_length_le (by rw [wordOf_length]; omega),
        List.sum_append, wordOf_sum, hS1_card, show m * k + j - m * k = j by omega] at this
      push_cast at this; omega
    refine ⟨⟨k, S₁, S₂⟩, ?_, hjoin_eq⟩
    simp only [T, Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
    exact ⟨by omega,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS1_card⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS2_card⟩, hS2_good⟩⟩

/-! ### Fuss-Catalan radius and `O(1/√n)` decay for all `m ≥ 2` -/

noncomputable def fcRadius (m : ℕ) : ℝ := ((m : ℝ) - 1) ^ (m - 1) / (m : ℝ) ^ m

lemma fcRadius_pos (m : ℕ) (hm : 2 ≤ m) : 0 < fcRadius m := by
  unfold fcRadius
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  positivity

lemma fcRadius_lt_one (m : ℕ) (hm : 2 ≤ m) : fcRadius m < 1 := by
  unfold fcRadius
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h2 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  rw [div_lt_one (by positivity)]
  calc ((m : ℝ) - 1) ^ (m - 1)
      ≤ (m : ℝ) ^ (m - 1) := pow_le_pow_left₀ h1.le (by linarith) _
    _ < (m : ℝ) ^ m := pow_lt_pow_right₀ (by linarith) (by omega)

lemma fc_choose_step_bound (m n : ℕ) (hm : 2 ≤ m) :
    ((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m ^ (n + 1) ≤
      ((m * n).choose n : ℝ) * fcRadius m ^ n * Real.exp (-(1 / (2 * ((n : ℝ) + 1)))) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hnat_ratio :
      (m * (n + 1)).choose (n + 1) * (n + 1) * (∏ j ∈ Finset.range (m - 1), ((m - 1) * n + j + 1)) =
      (m * n).choose n * (∏ j ∈ Finset.range m, (m * n + j + 1)) := by
    have hprod_asc : ∀ a k : ℕ, (a + k).factorial = a.factorial * ∏ j ∈ Finset.range k, (a + j + 1) := by
      intro a k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, ← ih, show a + (k + 1) = (a + k) + 1 by omega,
          Nat.factorial_succ]; ring
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ m * (n + 1) by nlinarith)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ m * n by nlinarith)
    have hsub1 : m * (n + 1) - (n + 1) = (m - 1) * n + (m - 1) := by
      have hm_eq : m * (n + 1) = (m - 1) * (n + 1) + (n + 1) := by
        rw [← Nat.add_one_mul, show m - 1 + 1 = m by omega]
      rw [hm_eq, Nat.add_sub_cancel, mul_add, mul_one]
    have hsub2 : m * n - n = (m - 1) * n := by
      have : m * n = (m - 1) * n + n := by
        rw [← Nat.add_one_mul, show m - 1 + 1 = m by omega]
      omega
    rw [hsub1, hprod_asc ((m - 1) * n) (m - 1),
      show m * (n + 1) = m * n + m by ring, hprod_asc (m * n) m, Nat.factorial_succ] at h1
    rw [hsub2] at h2
    have hfac_pos : 0 < n.factorial * ((m - 1) * n).factorial := by positivity
    refine Nat.eq_of_mul_eq_mul_right hfac_pos ?_
    calc (m * (n + 1)).choose (n + 1) * (n + 1) *
            (∏ j ∈ Finset.range (m - 1), ((m - 1) * n + j + 1)) *
            (n.factorial * ((m - 1) * n).factorial)
        = (m * (n + 1)).choose (n + 1) * ((n + 1) * n.factorial) *
            (((m - 1) * n).factorial * ∏ j ∈ Finset.range (m - 1), ((m - 1) * n + j + 1)) := by ring
      _ = (m * n).factorial * ∏ j ∈ Finset.range m, (m * n + j + 1) := h1
      _ = ((m * n).choose n * n.factorial * ((m - 1) * n).factorial) *
            ∏ j ∈ Finset.range m, (m * n + j + 1) := by rw [h2]
      _ = (m * n).choose n * (∏ j ∈ Finset.range m, (m * n + j + 1)) *
            (n.factorial * ((m - 1) * n).factorial) := by ring
  have hprod_split : ∏ j ∈ Finset.range m, (m * n + j + 1) =
      (∏ j ∈ Finset.range (m - 1), (m * n + j + 1)) * (m * (n + 1)) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => arg 1; arg 1; rw [hm_eq]
    rw [Finset.prod_range_succ]
    congr 1; nlinarith
  rw [hprod_split] at hnat_ratio
  have hreal_ratio : ((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m =
      ((m * n).choose n : ℝ) *
        ∏ j ∈ Finset.range (m - 1),
          (1 - ((j : ℝ) + 1) / ((m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1))) := by
    have hr : ((m * (n + 1)).choose (n + 1) : ℝ) * ((n : ℝ) + 1) *
        (∏ j ∈ Finset.range (m - 1), (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)) =
        ((m * n).choose n : ℝ) *
          (∏ j ∈ Finset.range (m - 1), ((m : ℝ) * (n : ℝ) + (j : ℝ) + 1)) *
          ((m : ℝ) * ((n : ℝ) + 1)) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) hnat_ratio
      push_cast at this
      have hcast1 : ∏ j ∈ Finset.range (m - 1), (((m - 1 : ℕ) : ℝ) * (n : ℝ) + (j : ℝ) + 1) =
          ∏ j ∈ Finset.range (m - 1), (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hcast1] at this; linarith
    have hden_prod_ne : (∏ j ∈ Finset.range (m - 1), (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)) ≠ 0 :=
      (Finset.prod_pos fun j _ => by positivity).ne'
    have hfrac : ((m * (n + 1)).choose (n + 1) : ℝ) =
        ((m * n).choose n : ℝ) * (m : ℝ) *
          ∏ j ∈ Finset.range (m - 1),
            (((m : ℝ) * (n : ℝ) + (j : ℝ) + 1) / (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)) := by
      rw [Finset.prod_div_distrib]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden_prod_ne, hn1_ne]
      have hcomm : ∏ x ∈ Finset.range (m - 1), ((n : ℝ) * ((m : ℝ) - 1) + (x : ℝ) + 1) =
          ∏ x ∈ Finset.range (m - 1), (((m : ℝ) - 1) * (n : ℝ) + (x : ℝ) + 1) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hcomm]
      exact mul_right_cancel₀ hn1_ne (by linarith)
    rw [hfrac, fcRadius]
    have hpow_m : (m : ℝ) ^ m = (m : ℝ) * (m : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [hpow_m]
    have hrad : (m : ℝ) * (((m : ℝ) - 1) ^ (m - 1) / ((m : ℝ) * (m : ℝ) ^ (m - 1))) =
        ∏ _j ∈ Finset.range (m - 1), (((m : ℝ) - 1) / (m : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range, div_pow]
      field_simp [hm_pos.ne']
    calc ((m * n).choose n : ℝ) * (m : ℝ) *
            (∏ j ∈ Finset.range (m - 1),
              (((m : ℝ) * (n : ℝ) + (j : ℝ) + 1) / (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1))) *
            (((m : ℝ) - 1) ^ (m - 1) / ((m : ℝ) * (m : ℝ) ^ (m - 1)))
        = ((m * n).choose n : ℝ) *
            ((∏ _j ∈ Finset.range (m - 1), (((m : ℝ) - 1) / (m : ℝ))) *
              (∏ j ∈ Finset.range (m - 1),
                (((m : ℝ) * (n : ℝ) + (j : ℝ) + 1) / (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)))) := by
            rw [← hrad]; ring
      _ = ((m * n).choose n : ℝ) * ∏ j ∈ Finset.range (m - 1),
            (1 - ((j : ℝ) + 1) / ((m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1))) := by
            rw [← Finset.prod_mul_distrib]
            congr 1; refine Finset.prod_congr rfl fun j _ => ?_
            have hd : ((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hm_pos.ne', hd]; ring
  have hprod_le : ∏ j ∈ Finset.range (m - 1),
      (1 - ((j : ℝ) + 1) / ((m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1))) ≤
      Real.exp (-(1 / (2 * ((n : ℝ) + 1)))) := by
    have hterm_le : ∀ j ∈ Finset.range (m - 1),
        1 - ((j : ℝ) + 1) / ((m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)) ≤
        Real.exp (-(((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) + 1)))) := by
      intro j hj
      have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) - 1 := by
        have := Finset.mem_range.mp hj
        have : j + 1 ≤ m - 1 := by omega
        have := Nat.cast_le (α := ℝ).mpr this
        rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at this
      have hden_le : (m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1) ≤
          (m : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) + 1) := by nlinarith
      have hdiv_ge : ((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) + 1)) ≤
          ((j : ℝ) + 1) / ((m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      calc 1 - ((j : ℝ) + 1) / ((m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1))
          ≤ 1 - ((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) + 1)) := by linarith
        _ ≤ Real.exp (-(((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) + 1)))) := by
            linarith [Real.add_one_le_exp (-(((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) + 1))))]
    have hterm_nn : ∀ j ∈ Finset.range (m - 1),
        0 ≤ 1 - ((j : ℝ) + 1) / ((m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)) := by
      intro j _
      have : (j : ℝ) + 1 ≤ (m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1) := by
        have h1 : (1 : ℝ) * ((j : ℝ) + 1) ≤ (m : ℝ) * ((j : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have h2 : (j : ℝ) + 1 ≤ ((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      exact sub_nonneg.mpr (div_le_one_of_le₀ this (by positivity))
    calc ∏ j ∈ Finset.range (m - 1),
            (1 - ((j : ℝ) + 1) / ((m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1)))
        ≤ ∏ j ∈ Finset.range (m - 1),
            Real.exp (-(((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) + 1)))) :=
          Finset.prod_le_prod hterm_nn hterm_le
      _ = Real.exp (∑ j ∈ Finset.range (m - 1),
            -(((j : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) + 1)))) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(1 / (2 * ((n : ℝ) + 1)))) := by
          congr 1
          rw [Finset.sum_neg_distrib, ← Finset.sum_div]
          have htri : ∑ j ∈ Finset.range (m - 1), ((j : ℝ) + 1) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
            have hnat : 2 * ∑ j ∈ Finset.range (m - 1), (j + 1) = m * (m - 1) := by
              have h1 := Finset.sum_range_id_mul_two m
              have h2 : ∑ j ∈ Finset.range (m - 1), (j + 1) = ∑ j ∈ Finset.range m, j := by
                conv_rhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
                simp
              rw [h2]; linarith
            have hr := congrArg (fun k : ℕ => (k : ℝ)) hnat
            push_cast at hr
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hr
            linarith
          rw [htri]
          field_simp [hm_pos.ne', hm1_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
  calc ((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m ^ (n + 1)
      = (((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m) * fcRadius m ^ n := by rw [pow_succ]; ring
    _ = ((m * n).choose n : ℝ) * fcRadius m ^ n *
          ∏ j ∈ Finset.range (m - 1),
            (1 - ((j : ℝ) + 1) / ((m : ℝ) * (((m : ℝ) - 1) * (n : ℝ) + (j : ℝ) + 1))) := by
        rw [hreal_ratio]; ring
    _ ≤ ((m * n).choose n : ℝ) * fcRadius m ^ n * Real.exp (-(1 / (2 * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left hprod_le (by have := fcRadius_pos m hm; positivity)

lemma fc_choose_mul_radius_le_rpow (m n : ℕ) (hm : 2 ≤ m) :
    ((m * n).choose n : ℝ) * fcRadius m ^ n ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := fc_choose_step_bound m n hm
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hlog : Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      rw [← Real.log_div hpos2.ne' hpos1.ne']
      calc Real.log ((((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1))
          ≤ (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp [hpos1.ne']; ring
    have hexp : Real.exp (-(1 / (2 * ((n : ℝ) + 1)))) ≤
        (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hpos2, Real.rpow_def_of_pos hpos1, ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have hdiv : -(1 / (2 * ((n : ℝ) + 1))) = -(1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := by
        field_simp [hpos1.ne']
      linarith
    calc ((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m ^ (n + 1)
        ≤ ((m * n).choose n : ℝ) * fcRadius m ^ n * Real.exp (-(1 / (2 * ((n : ℝ) + 1)))) := h1
      _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
            ((((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul ih hexp (by positivity) (by positivity)
      _ = (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          field_simp [(Real.rpow_pos_of_pos hpos1 _).ne']

lemma fc_goodCount_one_mul_radius_le (m n : ℕ) (hm : 2 ≤ m) :
    (goodCount m 1 n : ℝ) * fcRadius m ^ n ≤ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have hrel : (m * n + 1).choose n * ((m - 1) * n + 1) = (m * n + 1) * (m * n).choose n := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ m * n + 1 by nlinarith)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ m * n by nlinarith)
    have hs1 : m * n + 1 - n = (m - 1) * n + 1 := by
      have : m * n = (m - 1) * n + n := by rw [← Nat.add_one_mul, show m - 1 + 1 = m by omega]
      omega
    have hs2 : m * n - n = (m - 1) * n := by
      have : m * n = (m - 1) * n + n := by rw [← Nat.add_one_mul, show m - 1 + 1 = m by omega]
      omega
    rw [hs1, Nat.factorial_succ, Nat.factorial_succ] at h1
    rw [hs2] at h2
    refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < n.factorial * ((m - 1) * n).factorial) ?_
    calc (m * n + 1).choose n * ((m - 1) * n + 1) * (n.factorial * ((m - 1) * n).factorial)
        = (m * n + 1).choose n * n.factorial * (((m - 1) * n + 1) * ((m - 1) * n).factorial) := by ring
      _ = (m * n + 1) * (m * n).factorial := h1
      _ = (m * n + 1) * ((m * n).choose n * n.factorial * ((m - 1) * n).factorial) := by rw [h2]
      _ = (m * n + 1) * (m * n).choose n * (n.factorial * ((m - 1) * n).factorial) := by ring
  have hgc : (goodCount m 1 n : ℝ) = ((m * n).choose n : ℝ) / (((m : ℝ) - 1) * (n : ℝ) + 1) := by
    rw [goodCount_one_real]
    have hr := congrArg (fun k : ℕ => (k : ℝ)) hrel
    push_cast at hr
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hr
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden_pos : (0 : ℝ) < ((m : ℝ) - 1) * (n : ℝ) + 1 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_eq_div_iff (by positivity) hden_pos.ne']
    linarith
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hden_ge : (n : ℝ) + 1 ≤ ((m : ℝ) - 1) * (n : ℝ) + 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (goodCount m 1 n : ℝ) * fcRadius m ^ n
      = (((m * n).choose n : ℝ) * fcRadius m ^ n) / (((m : ℝ) - 1) * (n : ℝ) + 1) := by rw [hgc]; ring
    _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) :=
        div_le_div₀ (by positivity) (fc_choose_mul_radius_le_rpow m n hm) hpos hden_ge
    _ = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos]; norm_num

lemma summable_fc_choose_div (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx : |x| ≤ fcRadius m) :
    Summable (fun n : ℕ => ((m * (n + 1)).choose (n + 1) : ℝ) * x ^ (n + 1) / ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded summable_rpow_neg_three_halves fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hpow : |x| ^ (n + 1) ≤ fcRadius m ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg x) hx _
  have hcb := fc_choose_mul_radius_le_rpow m (n + 1) hm
  have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle_pos : (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpos1 (by push_cast; linarith) (by norm_num)
  calc ((m * (n + 1)).choose (n + 1) : ℝ) * |x| ^ (n + 1) / ((n : ℝ) + 1)
      ≤ ((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m ^ (n + 1) / ((n : ℝ) + 1) := by gcongr
    _ ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) := by gcongr
    _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) := by gcongr
    _ = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hpos1]; norm_num

noncomputable def fcGF (m p : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (goodCount m p n : ℝ) * t ^ n

lemma summable_fcGF_one (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht : |t| ≤ fcRadius m) :
    Summable (fun n : ℕ => (goodCount m 1 n : ℝ) * t ^ n) := by
  refine Summable.of_norm_bounded summable_rpow_neg_three_halves fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  calc (goodCount m 1 n : ℝ) * |t| ^ n
      ≤ (goodCount m 1 n : ℝ) * fcRadius m ^ n := by gcongr
    _ ≤ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := fc_goodCount_one_mul_radius_le m n hm

lemma summable_fcGF_pow (m p : ℕ) (hm : 2 ≤ m) (hp : 1 ≤ p) (t : ℝ) (ht : |t| ≤ fcRadius m) :
    Summable (fun n : ℕ => (goodCount m p n : ℝ) * t ^ n) ∧
    fcGF m p t = fcGF m 1 t ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction k with
  | zero =>
    exact ⟨summable_fcGF_one m hm t ht, by simp⟩
  | succ k ih =>
    have hsum1 := summable_fcGF_one m hm t ht
    have hsum_k := (ih (by omega)).1
    have hcauchy : HasSum (fun n : ℕ =>
        ∑ a ∈ Finset.range (n + 1),
          ((goodCount m (k + 1) a : ℝ) * t ^ a) * ((goodCount m 1 (n - a) : ℝ) * t ^ (n - a)))
        (fcGF m (k + 1) t * fcGF m 1 t) := by
      have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_k.norm hsum1.norm).of_norm
      have heq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_k.norm hsum1.norm
      refine (heq ▸ hs.hasSum).congr_fun fun n => ?_
      exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun ij : ℕ × ℕ => ((goodCount m (k + 1) ij.1 : ℝ) * t ^ ij.1) * ((goodCount m 1 ij.2 : ℝ) * t ^ ij.2)) n).symm
    have hcongr : (fun n : ℕ => (goodCount m (k + 1 + 1) n : ℝ) * t ^ n) =
        fun n : ℕ => ∑ a ∈ Finset.range (n + 1),
          ((goodCount m (k + 1) a : ℝ) * t ^ a) * ((goodCount m 1 (n - a) : ℝ) * t ^ (n - a)) := by
      ext n
      rw [goodCount_add m (k + 1) 1 n (by omega) (by omega) le_rfl]
      push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      rw [show t ^ n = t ^ a * t ^ (n - a) by rw [← pow_add, show a + (n - a) = n by omega]]
      ring
    rw [← hcongr] at hcauchy
    refine ⟨hcauchy.summable, ?_⟩
    rw [show fcGF m (k + 1 + 1) t = fcGF m (k + 1) t * fcGF m 1 t from hcauchy.tsum_eq,
      (ih (by omega)).2]; ring

lemma fcGF_eq_self (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht : |t| ≤ fcRadius m) :
    fcGF m 1 t = 1 + t * fcGF m 1 t ^ m := by
  have hsum1 := summable_fcGF_one m hm t ht
  have ⟨_, hpowm⟩ := summable_fcGF_pow m m hm (by omega) t ht
  rw [← hpowm]
  unfold fcGF
  rw [hsum1.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, goodCount_zero m 1 le_rfl, Nat.cast_one]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [goodCount_one_succ m n (by omega), pow_succ]
  ring

lemma fcGF_continuousOn (m : ℕ) (hm : 2 ≤ m) :
    ContinuousOn (fcGF m 1) (Set.Icc (-fcRadius m) (fcRadius m)) := by
  refine continuousOn_tsum (u := fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
    (fun n => by fun_prop) summable_rpow_neg_three_halves fun n t ht => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  calc (goodCount m 1 n : ℝ) * |t| ^ n
      ≤ (goodCount m 1 n : ℝ) * fcRadius m ^ n := by gcongr; exact abs_le.mpr ht
    _ ≤ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := fc_goodCount_one_mul_radius_le m n hm

lemma fcPhi_strictMonoOn (m : ℕ) (hm : 2 ≤ m) :
    StrictMonoOn (fun u : ℝ => (u - 1) / u ^ m) (Set.Ioc (0 : ℝ) ((m : ℝ) / ((m : ℝ) - 1))) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hderiv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun v : ℝ => (v - 1) / v ^ m) (((m : ℝ) - ((m : ℝ) - 1) * u) / u ^ (m + 1)) u := by
    intro u hu
    have d1 : HasDerivAt (fun v : ℝ => v - 1) 1 u := (hasDerivAt_id u).sub_const 1
    have d2 : HasDerivAt (fun v : ℝ => v ^ m) ((m : ℝ) * u ^ (m - 1)) u := hasDerivAt_pow m u
    refine (d1.div d2 (pow_ne_zero m hu.ne')).congr_deriv ?_
    have hpow : u ^ m = u * u ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    rw [pow_succ u m, hpow]; field_simp [hu.ne', pow_ne_zero (m - 1) hu.ne']; ring
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 _) ?_ ?_
  · intro u hu; exact (hderiv u hu.1).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioc] at hu
    rw [(hderiv u hu.1).deriv]
    exact div_pos (by linarith [(lt_div_iff₀ hm1).mp hu.2]) (pow_pos hu.1 _)

lemma fcPhi_at_crit (m : ℕ) (hm : 2 ≤ m) :
    let u₀ : ℝ := (m : ℝ) / ((m : ℝ) - 1)
    (u₀ - 1) / u₀ ^ m = fcRadius m := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  dsimp only; unfold fcRadius
  rw [div_pow, show (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) by field_simp [hm1.ne']; ring]
  have hpow : ((m : ℝ) - 1) ^ m = ((m : ℝ) - 1) * ((m : ℝ) - 1) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [hpow]; field_simp [hm1.ne', hm0.ne']

lemma fcPhi_at_half_lt (m : ℕ) (hm : 2 ≤ m) :
    ((1 / 2 : ℝ) - 1) / (1 / 2 : ℝ) ^ m < -fcRadius m := by
  have hrad := fcRadius_lt_one m hm
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
  have hpow : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) / (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ', one_div_pow]
    ring
  rw [hpow]
  have hval : ((1 / 2 : ℝ) - 1) / ((1 / 2 : ℝ) / (2 : ℝ) ^ (m - 1)) = -((2 : ℝ) ^ (m - 1)) := by
    field_simp; ring
  rw [hval]; linarith

lemma isFussCatalanRoot_iff_phi (m : ℕ) (t u : ℝ) :
    IsFussCatalanRoot m t u ↔
      (1 / 2 : ℝ) < u ∧ u ≤ (m : ℝ) / ((m : ℝ) - 1) ∧ (u - 1) / u ^ m = t := by
  unfold IsFussCatalanRoot
  refine and_congr_right fun hu => and_congr_right fun _ => ?_
  have hupos : 0 < u := by linarith
  rw [div_eq_iff (pow_pos hupos m).ne']
  constructor <;> intro h <;> linarith

lemma isFussCatalanRoot_unique (m : ℕ) (hm : 2 ≤ m) (t u₁ u₂ : ℝ)
    (h1 : IsFussCatalanRoot m t u₁) (h2 : IsFussCatalanRoot m t u₂) : u₁ = u₂ := by
  rw [isFussCatalanRoot_iff_phi] at h1 h2
  exact (fcPhi_strictMonoOn m hm).injOn
    ⟨by linarith [h1.1], h1.2.1⟩ ⟨by linarith [h2.1], h2.2.1⟩ (h1.2.2.trans h2.2.2.symm)

lemma fcGF_isFussCatalanRoot (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht : |t| ≤ fcRadius m) :
    IsFussCatalanRoot m t (fcGF m 1 t) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set u₀ : ℝ := (m : ℝ) / ((m : ℝ) - 1)
  have hu₀_gt1 : 1 < u₀ := by dsimp only [u₀]; rw [one_lt_div hm1]; linarith
  have hrad_pos := fcRadius_pos m hm
  have hcont := fcGF_continuousOn m hm
  have h0 : fcGF m 1 0 = 1 := by
    unfold fcGF; rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp [goodCount_zero m 1 le_rfl]
  have hphi_eq : ∀ s : ℝ, |s| ≤ fcRadius m → fcGF m 1 s ≠ 0 →
      (fcGF m 1 s - 1) / fcGF m 1 s ^ m = s := fun s hs hne => by
    have := fcGF_eq_self m hm s hs
    exact (div_eq_iff (pow_ne_zero m hne)).mpr (by linarith)
  have hIoo : ∀ s ∈ Set.Ioo (-fcRadius m) (fcRadius m),
      (1 / 2 : ℝ) < fcGF m 1 s ∧ fcGF m 1 s < u₀ := by
    intro s hs
    have hlo : (1 / 2 : ℝ) < fcGF m 1 s := by
      by_contra hle; push Not at hle
      have hsub : Set.Icc (min s 0) (max s 0) ⊆ Set.Icc (-fcRadius m) (fcRadius m) := fun w hw =>
        ⟨le_trans (le_min hs.1.le (by linarith)) hw.1, le_trans hw.2 (max_le hs.2.le (by linarith))⟩
      obtain ⟨w, hw, hweq⟩ : ∃ w ∈ Set.Icc (min s 0) (max s 0), fcGF m 1 w = 1 / 2 := by
        rcases le_or_gt s 0 with hle0 | hgt0
        · rw [min_eq_left hle0, max_eq_right hle0] at *
          exact intermediate_value_Icc hle0 (hcont.mono hsub) ⟨hle, by rw [h0]; norm_num⟩
        · rw [min_eq_right hgt0.le, max_eq_left hgt0.le] at *
          exact intermediate_value_Icc' hgt0.le (hcont.mono hsub) ⟨hle, by rw [h0]; norm_num⟩
      have hws := hsub hw
      have hphi := hphi_eq w (abs_le.mpr hws) (by linarith)
      rw [hweq] at hphi
      linarith [fcPhi_at_half_lt m hm, hws.1]
    have hhi : fcGF m 1 s < u₀ := by
      by_contra hge; push Not at hge
      have hsub : Set.Icc (min s 0) (max s 0) ⊆ Set.Icc (-fcRadius m) (fcRadius m) := fun w hw =>
        ⟨le_trans (le_min hs.1.le (by linarith)) hw.1, le_trans hw.2 (max_le hs.2.le (by linarith))⟩
      obtain ⟨w, hw, hweq⟩ : ∃ w ∈ Set.Icc (min s 0) (max s 0), fcGF m 1 w = u₀ := by
        rcases le_or_gt s 0 with hle0 | hgt0
        · rw [min_eq_left hle0, max_eq_right hle0] at *
          exact intermediate_value_Icc' hle0 (hcont.mono hsub) ⟨by rw [h0]; exact hu₀_gt1.le, hge⟩
        · rw [min_eq_right hgt0.le, max_eq_left hgt0.le] at *
          exact intermediate_value_Icc hgt0.le (hcont.mono hsub) ⟨by rw [h0]; exact hu₀_gt1.le, hge⟩
      have hws : w ∈ Set.Ioo (-fcRadius m) (fcRadius m) :=
        ⟨lt_of_lt_of_le (lt_min hs.1 (by linarith)) hw.1,
         lt_of_le_of_lt hw.2 (max_lt hs.2 (by linarith))⟩
      have hphi := hphi_eq w (abs_lt.mpr hws).le (by linarith)
      rw [hweq, fcPhi_at_crit m hm] at hphi
      linarith [hws.2]
    exact ⟨hlo, hhi⟩
  have hbounds : (1 / 2 : ℝ) ≤ fcGF m 1 t ∧ fcGF m 1 t ≤ u₀ := by
    have hcl : closure (Set.Ioo (-fcRadius m) (fcRadius m)) = Set.Icc (-fcRadius m) (fcRadius m) :=
      closure_Ioo (by linarith)
    have ht_mem : t ∈ closure (Set.Ioo (-fcRadius m) (fcRadius m)) := by rw [hcl]; exact abs_le.mp ht
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp ht_mem
    have hlim : Tendsto (fun n => fcGF m 1 (seq n)) atTop (𝓝 (fcGF m 1 t)) :=
      (hcont t (abs_le.mp ht)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
          (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hseq_mem n)))
    exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun n => (hIoo (seq n) (hseq_mem n)).1.le),
      le_of_tendsto hlim (Eventually.of_forall fun n => (hIoo (seq n) (hseq_mem n)).2.le)⟩
  have hgt_half : (1 / 2 : ℝ) < fcGF m 1 t := by
    rcases eq_or_lt_of_le hbounds.1 with he | hlt
    · exfalso
      have hphi := hphi_eq t ht (by linarith)
      rw [← he] at hphi
      linarith [fcPhi_at_half_lt m hm, (abs_le.mp ht).1]
    · exact hlt
  exact ⟨hgt_half, hbounds.2, fcGF_eq_self m hm t ht⟩

lemma hasSum_fc_log (m : ℕ) (hm : 2 ≤ m) (t : ℝ) (ht : |t| ≤ fcRadius m) :
    HasSum (fun n : ℕ => ((m * (n + 1)).choose (n + 1) : ℝ) * t ^ (n + 1) / ((n : ℝ) + 1))
      ((m : ℝ) * Real.log (fcGF m 1 t)) := by
  have hrad_pos := fcRadius_pos m hm
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  let L : ℝ → ℝ := fun s => ∑' n : ℕ, ((m * (n + 1)).choose (n + 1) : ℝ) * s ^ (n + 1) / ((n : ℝ) + 1)
  have hL_eq_Ioo : ∀ s ∈ Set.Ioo (-fcRadius m) (fcRadius m), L s = (m : ℝ) * Real.log (fcGF m 1 s) := by
    have hL_deriv : ∀ s ∈ Set.Ioo (-fcRadius m) (fcRadius m),
        HasDerivAt L (∑' n : ℕ, ((m * (n + 1)).choose (n + 1) : ℝ) * s ^ n) s := by
      intro s hs
      have hsa : |s| < fcRadius m := abs_lt.mpr hs
      set r : ℝ := (|s| + fcRadius m) / 2
      have hsr : |s| < r := by simp only [r]; linarith
      have hr_lt : r < fcRadius m := by simp only [r]; linarith
      have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg s) hsr
      have hmaj : Summable (fun n : ℕ => (r / fcRadius m) ^ n * (1 / fcRadius m)) :=
        (summable_geometric_of_lt_one (by positivity) ((div_lt_one hrad_pos).mpr hr_lt)).mul_right _
      exact hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
        (g := fun (n : ℕ) w => ((m * (n + 1)).choose (n + 1) : ℝ) * w ^ (n + 1) / ((n : ℝ) + 1))
        (g' := fun (n : ℕ) w => ((m * (n + 1)).choose (n + 1) : ℝ) * w ^ n)
        (t := Metric.ball (0 : ℝ) r) (y := s) (y₀ := 0)
        hmaj Metric.isOpen_ball (convex_ball 0 r).isPreconnected
        (fun n w _ => by
          refine ((hasDerivAt_pow (n + 1) w).const_mul (((m * (n + 1)).choose (n + 1) : ℝ) / ((n : ℝ) + 1))).congr_of_eventuallyEq
            (Eventually.of_forall fun z => by ring) |>.congr_deriv ?_
          field_simp [(show (n : ℝ) + 1 ≠ 0 by positivity)]; push_cast; ring)
        (fun n w hw => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
          have hcb1 : ((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m ^ (n + 1) ≤ 1 :=
            (fc_choose_mul_radius_le_rpow m (n + 1) hm).trans
              (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]) (by norm_num))
          calc ((m * (n + 1)).choose (n + 1) : ℝ) * |w| ^ n
              ≤ ((m * (n + 1)).choose (n + 1) : ℝ) * r ^ n := by gcongr
            _ = (((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m ^ (n + 1)) *
                  ((r / fcRadius m) ^ n * (1 / fcRadius m)) := by
                have hrf : fcRadius m ^ (n + 1) * ((r / fcRadius m) ^ n * (1 / fcRadius m)) = r ^ n := by
                  calc fcRadius m ^ (n + 1) * ((r / fcRadius m) ^ n * (1 / fcRadius m))
                      = (fcRadius m ^ n * (r / fcRadius m) ^ n) * (fcRadius m * (1 / fcRadius m)) := by
                          rw [pow_succ]; ring
                    _ = r ^ n * 1 := by
                          rw [← mul_pow, mul_div_cancel₀ _ hrad_pos.ne', mul_one_div_cancel hrad_pos.ne']
                    _ = r ^ n := mul_one _
                rw [mul_assoc, hrf]
            _ ≤ 1 * ((r / fcRadius m) ^ n * (1 / fcRadius m)) := by gcongr
            _ = (r / fcRadius m) ^ n * (1 / fcRadius m) := one_mul _)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hr_pos)
        (by simp)
        (by simpa [Metric.mem_ball, Real.dist_eq] using hsr)
    have hH_eq : ∀ s ∈ Set.Ioo (-fcRadius m) (fcRadius m),
        (1 - (m : ℝ) * s * fcGF m 1 s ^ (m - 1)) *
          (∑' n : ℕ, ((m * (n + 1)).choose (n + 1) : ℝ) * s ^ n) =
        (m : ℝ) * fcGF m 1 s ^ (m - 1) := by
      intro s hs
      have hsa : |s| < fcRadius m := abs_lt.mpr hs
      have hsum_H : Summable (fun n : ℕ => ((m * n).choose n : ℝ) * s ^ n) := by
        refine Summable.of_norm_bounded
          (summable_geometric_of_lt_one (by positivity) ((div_lt_one hrad_pos).mpr hsa)) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        have hcb1 : ((m * n).choose n : ℝ) * fcRadius m ^ n ≤ 1 :=
          (fc_choose_mul_radius_le_rpow m n hm).trans
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
        calc ((m * n).choose n : ℝ) * |s| ^ n
            = (((m * n).choose n : ℝ) * fcRadius m ^ n) * (|s| / fcRadius m) ^ n := by
              rw [div_pow]; field_simp [hrad_pos.ne']
          _ ≤ 1 * (|s| / fcRadius m) ^ n := by gcongr
          _ = (|s| / fcRadius m) ^ n := one_mul _
      have ⟨hsum_G, hGpow⟩ := summable_fcGF_pow m (m - 1) hm (by omega) s hsa.le
      have hcauchy : HasSum (fun n : ℕ =>
          ∑ k ∈ Finset.range (n + 1),
            (((m * k).choose k : ℝ) * s ^ k) * ((goodCount m (m - 1) (n - k) : ℝ) * s ^ (n - k)))
          ((∑' n : ℕ, ((m * n).choose n : ℝ) * s ^ n) * fcGF m (m - 1) s) := by
        have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_H.norm hsum_G.norm).of_norm
        have heq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_H.norm hsum_G.norm
        refine (heq ▸ hs.hasSum).congr_fun fun n => ?_
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hrh : (m : ℝ) * ((∑' n : ℕ, ((m * n).choose n : ℝ) * s ^ n) * fcGF m (m - 1) s) =
          ∑' n : ℕ, ((m * (n + 1)).choose (n + 1) : ℝ) * s ^ n := by
        have h2 : HasSum (fun n : ℕ => ((m * (n + 1)).choose (n + 1) : ℝ) * s ^ n)
            ((m : ℝ) * ((∑' n : ℕ, ((m * n).choose n : ℝ) * s ^ n) * fcGF m (m - 1) s)) := by
          refine (hcauchy.mul_left (m : ℝ)).congr_fun fun n => ?_
          rw [rothe_hagen_zero m n hm]; push_cast
          rw [mul_assoc, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_range.mp hk
          rw [show s ^ n = s ^ k * s ^ (n - k) by rw [← pow_add, show k + (n - k) = n by omega]]
          ring
        exact h2.tsum_eq.symm
      rw [← hGpow]
      have hHsplit : ∑' n : ℕ, ((m * n).choose n : ℝ) * s ^ n =
          1 + s * ∑' n : ℕ, ((m * (n + 1)).choose (n + 1) : ℝ) * s ^ n := by
        rw [hsum_H.tsum_eq_zero_add]
        simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
        congr 1; rw [← tsum_mul_left]; refine tsum_congr fun n => by rw [pow_succ]; ring
      rw [hHsplit] at hrh; linarith
    have hG_deriv : ∀ s ∈ Set.Ioo (-fcRadius m) (fcRadius m),
        HasDerivAt (fun w => (m : ℝ) * Real.log (fcGF m 1 w))
          (∑' n : ℕ, ((m * (n + 1)).choose (n + 1) : ℝ) * s ^ n) s := by
      intro s hs
      have hsa : |s| < fcRadius m := abs_lt.mpr hs
      set r : ℝ := (|s| + fcRadius m) / 2
      have hsr : |s| < r := by simp only [r]; linarith
      have hr_lt : r < fcRadius m := by simp only [r]; linarith
      have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg s) hsr
      have hmaj : Summable (fun n : ℕ => (n : ℝ) * (r / fcRadius m) ^ (n - 1) * (1 / fcRadius m)) :=
        (summable_nat_mul_rpow_pred (r / fcRadius m) (by positivity)
          ((div_lt_one hrad_pos).mpr hr_lt)).mul_right _
      have hGd : HasDerivAt (fcGF m 1) (∑' n : ℕ, (n : ℝ) * (goodCount m 1 n : ℝ) * s ^ (n - 1)) s :=
        hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
          (g := fun (n : ℕ) w => (goodCount m 1 n : ℝ) * w ^ n)
          (g' := fun (n : ℕ) w => (n : ℝ) * (goodCount m 1 n : ℝ) * w ^ (n - 1))
          (t := Metric.ball (0 : ℝ) r) (y := s) (y₀ := 0)
          hmaj Metric.isOpen_ball (convex_ball 0 r).isPreconnected
          (fun (n : ℕ) w _ => ((hasDerivAt_pow n w).const_mul (goodCount m 1 n : ℝ)).congr_deriv (by ring))
          (fun (n : ℕ) w hw => by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
            have hgc1 : (goodCount m 1 n : ℝ) * fcRadius m ^ n ≤ 1 :=
              (fc_goodCount_one_mul_radius_le m n hm).trans
                (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
            cases n with
            | zero => simp
            | succ k =>
              simp only [Nat.add_sub_cancel]
              calc ((k + 1 : ℕ) : ℝ) * (goodCount m 1 (k + 1) : ℝ) * |w| ^ k
                  ≤ ((k + 1 : ℕ) : ℝ) * (goodCount m 1 (k + 1) : ℝ) * r ^ k := by gcongr
                _ = ((goodCount m 1 (k + 1) : ℝ) * fcRadius m ^ (k + 1)) *
                      (((k + 1 : ℕ) : ℝ) * (r / fcRadius m) ^ k * (1 / fcRadius m)) := by
                    have hrf : fcRadius m ^ (k + 1) * ((r / fcRadius m) ^ k * (1 / fcRadius m)) = r ^ k := by
                      calc fcRadius m ^ (k + 1) * ((r / fcRadius m) ^ k * (1 / fcRadius m))
                          = (fcRadius m ^ k * (r / fcRadius m) ^ k) * (fcRadius m * (1 / fcRadius m)) := by
                              rw [pow_succ]; ring
                        _ = r ^ k * 1 := by
                              rw [← mul_pow, mul_div_cancel₀ _ hrad_pos.ne', mul_one_div_cancel hrad_pos.ne']
                        _ = r ^ k := mul_one _
                    have hrew : ((k + 1 : ℕ) : ℝ) * (goodCount m 1 (k + 1) : ℝ) * r ^ k =
                        ((k + 1 : ℕ) : ℝ) * (goodCount m 1 (k + 1) : ℝ) *
                          (fcRadius m ^ (k + 1) * ((r / fcRadius m) ^ k * (1 / fcRadius m))) := by rw [hrf]
                    rw [hrew]; ring
                _ ≤ 1 * (((k + 1 : ℕ) : ℝ) * (r / fcRadius m) ^ k * (1 / fcRadius m)) := by gcongr
                _ = ((k + 1 : ℕ) : ℝ) * (r / fcRadius m) ^ k * (1 / fcRadius m) := one_mul _)
          (by simpa [Metric.mem_ball, Real.dist_eq] using hr_pos)
          (summable_fcGF_one m hm 0 (by simpa using hrad_pos.le))
          (by simpa [Metric.mem_ball, Real.dist_eq] using hsr)
      have hroot := fcGF_isFussCatalanRoot m hm s hsa.le
      have hGpos : 0 < fcGF m 1 s := by linarith [hroot.1]
      have hG_lt : fcGF m 1 s < (m : ℝ) / ((m : ℝ) - 1) := by
        rcases eq_or_lt_of_le hroot.2.1 with he | hlt
        · exfalso
          have hphi := (isFussCatalanRoot_iff_phi m s (fcGF m 1 s)).mp hroot
          rw [he, fcPhi_at_crit m hm] at hphi
          linarith [hs.2]
        · exact hlt
      have hden_pos : 0 < 1 - (m : ℝ) * s * fcGF m 1 s ^ (m - 1) := by
        have hpow_m : fcGF m 1 s ^ m = fcGF m 1 s * fcGF m 1 s ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
          rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        have hs_eq : s * fcGF m 1 s ^ (m - 1) = (fcGF m 1 s - 1) / fcGF m 1 s := by
          rw [eq_div_iff hGpos.ne']
          have h := hroot.2.2; rw [hpow_m] at h; linarith
        rw [mul_assoc, hs_eq]
        have : 1 - (m : ℝ) * ((fcGF m 1 s - 1) / fcGF m 1 s) =
            ((m : ℝ) - ((m : ℝ) - 1) * fcGF m 1 s) / fcGF m 1 s := by field_simp [hGpos.ne']; ring
        rw [this]
        exact div_pos (by linarith [(lt_div_iff₀ hm1).mp hG_lt]) hGpos
      set G' := ∑' n : ℕ, (n : ℝ) * (goodCount m 1 n : ℝ) * s ^ (n - 1)
      have himp_eq : (1 - (m : ℝ) * s * fcGF m 1 s ^ (m - 1)) * G' = fcGF m 1 s ^ m := by
        have dR : HasDerivAt (fun w => 1 + w * fcGF m 1 w ^ m)
            (fcGF m 1 s ^ m + (m : ℝ) * s * fcGF m 1 s ^ (m - 1) * G') s :=
          (((hasDerivAt_id s).mul (hGd.pow m)).const_add 1).congr_deriv (by
            simp only [Pi.pow_apply, id_eq]; ring)
        have heq_f : (fun w => fcGF m 1 w) =ᶠ[𝓝 s] (fun w => 1 + w * fcGF m 1 w ^ m) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with w hw
          exact fcGF_eq_self m hm w (abs_lt.mpr hw).le
        have := (hGd.congr_of_eventuallyEq heq_f.symm).unique dR
        linarith
      have hlog_d : HasDerivAt (fun w => (m : ℝ) * Real.log (fcGF m 1 w)) ((m : ℝ) * (G' / fcGF m 1 s)) s :=
        ((hGd.log hGpos.ne').const_mul (m : ℝ)).congr_deriv (by ring)
      have hval_eq : (m : ℝ) * (G' / fcGF m 1 s) =
          ∑' n : ℕ, ((m * (n + 1)).choose (n + 1) : ℝ) * s ^ n := by
        have hpow_m : fcGF m 1 s ^ m = fcGF m 1 s * fcGF m 1 s ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
          rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        have hG'_val : (1 - (m : ℝ) * s * fcGF m 1 s ^ (m - 1)) * ((m : ℝ) * (G' / fcGF m 1 s)) =
            (m : ℝ) * fcGF m 1 s ^ (m - 1) := by
          have h1 : (1 - (m : ℝ) * s * fcGF m 1 s ^ (m - 1)) * ((m : ℝ) * (G' / fcGF m 1 s)) =
              (m : ℝ) * (((1 - (m : ℝ) * s * fcGF m 1 s ^ (m - 1)) * G') / fcGF m 1 s) := by ring
          rw [h1, himp_eq, hpow_m]; field_simp [hGpos.ne']
        exact mul_left_cancel₀ hden_pos.ne' (hG'_val.trans (hH_eq s hs).symm)
      exact hval_eq ▸ hlog_d
    intro s hs
    have hc := hasDerivAt_const_on_Ioo (fun w hw => by simpa using (hL_deriv w hw).sub (hG_deriv w hw))
      hs ⟨by linarith, hrad_pos⟩
    have h0 : fcGF m 1 0 = 1 := by
      unfold fcGF; rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
      simp [goodCount_zero m 1 le_rfl]
    dsimp only [Pi.sub_apply, L] at hc
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, tsum_zero, h0, Real.log_one, sub_self] at hc
    linarith
  have hL_cont : ContinuousOn L (Set.Icc (-fcRadius m) (fcRadius m)) := by
    refine continuousOn_tsum (u := fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
      (fun n => by fun_prop) summable_rpow_neg_three_halves fun n w hw => ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hpow := pow_le_pow_left₀ (abs_nonneg w) (abs_le.mpr hw) (n + 1)
    have hcb := fc_choose_mul_radius_le_rpow m (n + 1) hm
    have hle_pos : (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
    calc ((m * (n + 1)).choose (n + 1) : ℝ) * |w| ^ (n + 1) / ((n : ℝ) + 1)
        ≤ ((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m ^ (n + 1) / ((n : ℝ) + 1) := by gcongr
      _ ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) := by gcongr
      _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) := by gcongr
      _ = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; norm_num
  have hR_cont : ContinuousOn (fun w => (m : ℝ) * Real.log (fcGF m 1 w))
      (Set.Icc (-fcRadius m) (fcRadius m)) :=
    continuousOn_const.mul ((fcGF_continuousOn m hm).log fun w hw => by
      linarith [(fcGF_isFussCatalanRoot m hm w (abs_le.mpr hw)).1])
  have hEq : L t = (m : ℝ) * Real.log (fcGF m 1 t) := by
    have hcl : closure (Set.Ioo (-fcRadius m) (fcRadius m)) = Set.Icc (-fcRadius m) (fcRadius m) :=
      closure_Ioo (by linarith)
    have ht_mem : t ∈ closure (Set.Ioo (-fcRadius m) (fcRadius m)) := by rw [hcl]; exact abs_le.mp ht
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp ht_mem
    have h1 := (hL_cont t (abs_le.mp ht)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hseq_mem n)))
    have h2 := (hR_cont t (abs_le.mp ht)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
        (Eventually.of_forall fun n => Set.Ioo_subset_Icc_self (hseq_mem n)))
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hL_eq_Ioo (seq n) (hseq_mem n)).symm)
  rw [← hEq]
  exact (summable_fc_choose_div m hm t ht).hasSum



/-! ### Part 3c: Multiple harmonic sums, polylogarithms, `thm-AFSN3`, Corollaries 4.4–4.5, and `Li_2(1/2)` -/

lemma zetaPrefixOnes_nonneg (n r : ℕ) : 0 ≤ zetaPrefixOnes n r := by
  induction n generalizing r with
  | zero => cases r <;> simp [zetaPrefixOnes]
  | succ n ih =>
    cases r with
    | zero => simp [zetaPrefixOnes]
    | succ r =>
      unfold zetaPrefixOnes
      exact add_nonneg (ih (r + 1)) (div_nonneg (ih r) (by positivity))

lemma zetaPrefixOnes_le_harmonic_pow (n r : ℕ) :
    zetaPrefixOnes n r ≤ (∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) ^ r := by
  induction n generalizing r with
  | zero => cases r <;> simp [zetaPrefixOnes]
  | succ n ih =>
    cases r with
    | zero => simp [zetaPrefixOnes]
    | succ r =>
      unfold zetaPrefixOnes
      set H : ℝ := ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)
      set d : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
      have hd : 0 ≤ d := by positivity
      have hsum_eq : ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k : ℝ) + 1) = H + d := by
        rw [Finset.sum_range_succ]
      rw [hsum_eq]
      have hstep : H ^ (r + 1) + H ^ r * d ≤ (H + d) ^ (r + 1) := by
        induction r with
        | zero => simp
        | succ r ihr =>
          calc H ^ (r + 1 + 1) + H ^ (r + 1) * d
              = H * (H ^ (r + 1) + H ^ r * d) := by ring
            _ ≤ H * (H + d) ^ (r + 1) := mul_le_mul_of_nonneg_left ihr hH
            _ ≤ (H + d) * (H + d) ^ (r + 1) :=
                mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
            _ = (H + d) ^ (r + 1 + 1) := by ring
      calc zetaPrefixOnes n (r + 1) + zetaPrefixOnes n r / ((n : ℝ) + 1)
          = zetaPrefixOnes n (r + 1) + zetaPrefixOnes n r * d := by dsimp only [d]; ring
        _ ≤ H ^ (r + 1) + H ^ r * d := add_le_add (ih (r + 1)) (mul_le_mul_of_nonneg_right (ih r) hd)
        _ ≤ (H + d) ^ (r + 1) := hstep

lemma harmonic_le_one_add_log (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  have h1 : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log ((m : ℝ) + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hlog : 1 / (((m + 1 : ℕ) : ℝ) + 1) ≤
          Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1) := by
        have := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at this
        have hcalc : 1 - ((m : ℝ) + 1) / (((m + 1 : ℕ) : ℝ) + 1) = 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
          push_cast; field_simp [hpos2.ne']; ring
        linarith
      linarith
  cases n with
  | zero => simp
  | succ m =>
    exact (h1 m).trans (by
      have : Real.log ((m : ℝ) + 1) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      linarith)

lemma zetaPrefixOnes_le_rpow_half (r n : ℕ) :
    zetaPrefixOnes n r ≤ (1 + 2 * ((r : ℝ) + 1)) ^ r * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  set δ : ℝ := 1 / (2 * ((r : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ δ / δ := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)
    rw [Real.log_rpow hpos] at this
    rw [le_div_iff₀ hδ]; linarith
  have hpow_ge : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ δ := Real.one_le_rpow h1 hδ.le
  have hbase : 1 + Real.log ((n : ℝ) + 1) ≤ (1 + 2 * ((r : ℝ) + 1)) * ((n : ℝ) + 1) ^ δ := by
    have : 1 / δ = 2 * ((r : ℝ) + 1) := by dsimp only [δ]; field_simp
    have : ((n : ℝ) + 1) ^ δ / δ = 2 * ((r : ℝ) + 1) * ((n : ℝ) + 1) ^ δ := by
      rw [div_eq_mul_inv, show δ⁻¹ = 2 * ((r : ℝ) + 1) by dsimp only [δ]; field_simp]; ring
    linarith
  have hle_exp : (r : ℝ) * δ ≤ (1 / 2 : ℝ) := by
    dsimp only [δ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc zetaPrefixOnes n r
      ≤ (∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) ^ r := zetaPrefixOnes_le_harmonic_pow n r
    _ ≤ (1 + Real.log ((n : ℝ) + 1)) ^ r :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (harmonic_le_one_add_log n) r
    _ ≤ ((1 + 2 * ((r : ℝ) + 1)) * ((n : ℝ) + 1) ^ δ) ^ r :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg h1]) hbase r
    _ = (1 + 2 * ((r : ℝ) + 1)) ^ r * ((n : ℝ) + 1) ^ ((r : ℝ) * δ) := by
        rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ δ), ← Real.rpow_mul hpos.le, mul_comm δ]
    _ ≤ (1 + 2 * ((r : ℝ) + 1)) ^ r * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hle_exp) (by positivity)

lemma zetaPrefixOnes_le_nat_pow (n r : ℕ) : zetaPrefixOnes n r ≤ ((n : ℝ) + 1) ^ r := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    calc ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)
        ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      _ = (n : ℝ) := by simp
      _ ≤ (n : ℝ) + 1 := by linarith
  exact (zetaPrefixOnes_le_harmonic_pow n r).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum r)

lemma summable_zetaPrefix_mul_geom (r : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ => zetaPrefixOnes n r * ρ ^ n) := by
  have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ r * ρ ^ (n + 1)) := by
    have := summable_pow_mul_geometric_of_norm_lt_one r (show ‖ρ‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
    exact (summable_nat_add_iff 1).mpr this
  rcases eq_or_lt_of_le hρ0 with rfl | hρpos
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by
      simp [zero_pow (by simpa using hn)]
  · refine Summable.of_nonneg_of_le (fun n => mul_nonneg (zetaPrefixOnes_nonneg n r) (by positivity))
      (fun n => ?_) (h1.mul_left ρ⁻¹)
    calc zetaPrefixOnes n r * ρ ^ n
        ≤ ((n : ℝ) + 1) ^ r * ρ ^ n :=
          mul_le_mul_of_nonneg_right (zetaPrefixOnes_le_nat_pow n r) (by positivity)
      _ = ρ⁻¹ * (((n + 1 : ℕ) : ℝ) ^ r * ρ ^ (n + 1)) := by
          push_cast; rw [pow_succ]; field_simp [hρpos.ne']

lemma summable_mpolyLogOnes_of_two_le (k r : ℕ) (hk : 2 ≤ k) (z : ℝ) (hz : |z| ≤ 1) :
    Summable (fun n : ℕ => zetaPrefixOnes n r * z ^ (n + 1) / ((n : ℝ) + 1) ^ k) := by
  refine Summable.of_norm_bounded
    (summable_rpow_neg_three_halves.mul_left ((1 + 2 * ((r : ℝ) + 1)) ^ r)) fun n => ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (zetaPrefixOnes_nonneg n r), abs_pow,
    abs_of_pos (pow_pos hpos k)]
  calc zetaPrefixOnes n r * |z| ^ (n + 1) / ((n : ℝ) + 1) ^ k
      ≤ zetaPrefixOnes n r * 1 / ((n : ℝ) + 1) ^ 2 :=
        div_le_div₀ (by have := zetaPrefixOnes_nonneg n r; positivity)
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg z) hz) (zetaPrefixOnes_nonneg n r))
          (by positivity) (pow_le_pow_right₀ h1 hk)
    _ ≤ ((1 + 2 * ((r : ℝ) + 1)) ^ r * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ 2 := by
        rw [mul_one]; gcongr; exact zetaPrefixOnes_le_rpow_half r n
    _ = (1 + 2 * ((r : ℝ) + 1)) ^ r * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_sub hpos]; norm_num

lemma continuousOn_mpolyLogOnes_of_two_le (k r : ℕ) (hk : 2 ≤ k) :
    ContinuousOn (mpolyLogOnes k r) (Set.Icc (-1 : ℝ) 1) := by
  refine continuousOn_tsum (u := fun n : ℕ => (1 + 2 * ((r : ℝ) + 1)) ^ r * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
    (fun n => by fun_prop) (summable_rpow_neg_three_halves.mul_left _) fun n z hz => ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (zetaPrefixOnes_nonneg n r), abs_pow,
    abs_of_pos (pow_pos hpos k)]
  calc zetaPrefixOnes n r * |z| ^ (n + 1) / ((n : ℝ) + 1) ^ k
      ≤ zetaPrefixOnes n r * 1 / ((n : ℝ) + 1) ^ 2 :=
        div_le_div₀ (by have := zetaPrefixOnes_nonneg n r; positivity)
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg z) (abs_le.mpr hz)) (zetaPrefixOnes_nonneg n r))
          (by positivity) (pow_le_pow_right₀ h1 hk)
    _ ≤ ((1 + 2 * ((r : ℝ) + 1)) ^ r * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ 2 := by
        rw [mul_one]; gcongr; exact zetaPrefixOnes_le_rpow_half r n
    _ = (1 + 2 * ((r : ℝ) + 1)) ^ r * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        rw [mul_div_assoc, ← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_sub hpos]; norm_num

lemma hasSum_zetaPrefixOnes_gf (r : ℕ) (z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => zetaPrefixOnes n r * z ^ (n + 1) / ((n : ℝ) + 1))
      ((-Real.log (1 - z)) ^ (r + 1) / ((r + 1).factorial : ℝ)) ∧
    HasSum (fun n : ℕ => zetaPrefixOnes n (r + 1) * z ^ n)
      ((-Real.log (1 - z)) ^ (r + 1) / (((r + 1).factorial : ℝ) * (1 - z))) := by
  induction r generalizing z with
  | zero =>
    have hlog : HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - z)) := by
      have := Real.hasSum_pow_div_log_of_abs_lt_one hz
      refine this.congr_fun fun n => by simp
    have h1 : HasSum (fun n : ℕ => zetaPrefixOnes n 0 * z ^ (n + 1) / ((n : ℝ) + 1))
        ((-Real.log (1 - z)) ^ 1 / ((Nat.factorial 1 : ℕ) : ℝ)) := by
      simpa [zetaPrefixOnes] using hlog
    have hsum_z := summable_zetaPrefix_mul_geom 1 |z| (abs_nonneg z) hz
    have hsum_act : Summable (fun n : ℕ => zetaPrefixOnes n 1 * z ^ n) :=
      Summable.of_norm_bounded hsum_z fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zetaPrefixOnes_nonneg n 1), abs_pow]
    have hrel : (1 - z) * ∑' n : ℕ, zetaPrefixOnes n 1 * z ^ n = -Real.log (1 - z) := by
      rw [sub_mul, one_mul, ← tsum_mul_left]
      have hshift : ∑' n : ℕ, zetaPrefixOnes n 1 * z ^ n =
          ∑' n : ℕ, zetaPrefixOnes (n + 1) 1 * z ^ (n + 1) := by
        rw [hsum_act.tsum_eq_zero_add]; simp [zetaPrefixOnes]
      rw [hshift, ← ((summable_nat_add_iff 1).mpr hsum_act).tsum_sub (hsum_act.mul_left z)]
      refine (hlog.congr_fun fun n => ?_).tsum_eq
      simp only [zetaPrefixOnes, pow_succ]; ring
    have h1z : 1 - z ≠ 0 := by linarith [(abs_lt.mp hz).2]
    have hval : ∑' n : ℕ, zetaPrefixOnes n 1 * z ^ n = -Real.log (1 - z) / (1 - z) :=
      (eq_div_iff h1z).mpr (by linarith)
    refine ⟨h1, ?_⟩
    simpa [hval] using hsum_act.hasSum
  | succ r ih =>
    have hsum_r1 : ∀ w : ℝ, |w| < 1 →
        HasSum (fun n : ℕ => zetaPrefixOnes n (r + 1) * w ^ (n + 1) / ((n : ℝ) + 1))
          ((-Real.log (1 - w)) ^ (r + 2) / ((r + 2).factorial : ℝ)) := by
      intro w hw
      let F : ℝ → ℝ := fun y => ∑' n : ℕ, zetaPrefixOnes n (r + 1) * y ^ (n + 1) / ((n : ℝ) + 1)
      let G : ℝ → ℝ := fun y => (-Real.log (1 - y)) ^ (r + 2) / ((r + 2).factorial : ℝ)
      have hFd : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
          HasDerivAt F ((-Real.log (1 - y)) ^ (r + 1) / (((r + 1).factorial : ℝ) * (1 - y))) y := by
        intro y hy
        have hya : |y| < 1 := abs_lt.mpr hy
        set ρ : ℝ := (|y| + 1) / 2
        have hyρ : |y| < ρ := by simp only [ρ]; linarith
        have hρ1 : ρ < 1 := by simp only [ρ]; linarith
        have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg y) hyρ.le
        have hd := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
          (g := fun (n : ℕ) u => zetaPrefixOnes n (r + 1) * u ^ (n + 1) / ((n : ℝ) + 1))
          (g' := fun (n : ℕ) u => zetaPrefixOnes n (r + 1) * u ^ n)
          (t := Metric.ball (0 : ℝ) ρ) (y := y) (y₀ := 0)
          (summable_zetaPrefix_mul_geom (r + 1) ρ hρ0 hρ1)
          Metric.isOpen_ball (convex_ball 0 ρ).isPreconnected
          (fun n u _ => by
            refine ((hasDerivAt_pow (n + 1) u).const_mul (zetaPrefixOnes n (r + 1) / ((n : ℝ) + 1))).congr_of_eventuallyEq
              (Eventually.of_forall fun s => by ring) |>.congr_deriv ?_
            field_simp [(show (n : ℝ) + 1 ≠ 0 by positivity)]; push_cast; ring)
          (fun n u hu => by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zetaPrefixOnes_nonneg n (r + 1)), abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu.le n)
              (zetaPrefixOnes_nonneg n (r + 1)))
          (by simpa [Metric.mem_ball, Real.dist_eq] using lt_of_le_of_lt (abs_nonneg y) hyρ)
          (by simp)
          (by simpa [Metric.mem_ball, Real.dist_eq] using hyρ)
        exact (ih y hya).2.tsum_eq ▸ hd
      have hGd : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
          HasDerivAt G ((-Real.log (1 - y)) ^ (r + 1) / (((r + 1).factorial : ℝ) * (1 - y))) y := by
        intro y hy
        have h1y : 0 < 1 - y := by linarith [hy.2]
        have dlog : HasDerivAt (fun u => -Real.log (1 - u)) (1 / (1 - y)) y := by
          refine ((Real.hasDerivAt_log h1y.ne').comp y ((hasDerivAt_id y).const_sub 1)).neg.congr_deriv ?_
          field_simp [h1y.ne']
        refine ((dlog.pow (r + 2)).div_const ((r + 2).factorial : ℝ)).congr_deriv ?_
        rw [Nat.factorial_succ (r + 1), Nat.cast_mul]
        have hr2 : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfac : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hr2, hfac, h1y.ne']; ring
      have hc := hasDerivAt_const_on_Ioo (fun y hy => by simpa using (hFd y hy).sub (hGd y hy))
        (abs_lt.mp hw) (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)
      dsimp only [Pi.sub_apply, F, G] at hc
      simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, tsum_zero, sub_zero,
        Real.log_one, neg_zero, sub_self] at hc
      have hEq : F w = G w := by linarith
      have hsum_w : Summable (fun n : ℕ => zetaPrefixOnes n (r + 1) * w ^ (n + 1) / ((n : ℝ) + 1)) := by
        refine Summable.of_norm_bounded
          ((summable_zetaPrefix_mul_geom (r + 1) |w| (abs_nonneg w) hw).mul_left |w|) fun n => ?_
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (zetaPrefixOnes_nonneg n (r + 1)), abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        calc zetaPrefixOnes n (r + 1) * |w| ^ (n + 1) / ((n : ℝ) + 1)
            ≤ zetaPrefixOnes n (r + 1) * |w| ^ (n + 1) / 1 :=
              div_le_div_of_nonneg_left (mul_nonneg (zetaPrefixOnes_nonneg n (r + 1)) (by positivity))
                zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
          _ = |w| * (zetaPrefixOnes n (r + 1) * |w| ^ n) := by rw [div_one, pow_succ]; ring
      change HasSum _ (G w)
      rw [← hEq]; exact hsum_w.hasSum
    have h1 := hsum_r1 z hz
    have hsum_z := summable_zetaPrefix_mul_geom (r + 2) |z| (abs_nonneg z) hz
    have hsum_act : Summable (fun n : ℕ => zetaPrefixOnes n (r + 2) * z ^ n) :=
      Summable.of_norm_bounded hsum_z fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zetaPrefixOnes_nonneg n (r + 2)), abs_pow]
    have hrel : (1 - z) * ∑' n : ℕ, zetaPrefixOnes n (r + 2) * z ^ n =
        (-Real.log (1 - z)) ^ (r + 2) / ((r + 2).factorial : ℝ) := by
      rw [sub_mul, one_mul, ← tsum_mul_left]
      have hshift : ∑' n : ℕ, zetaPrefixOnes n (r + 2) * z ^ n =
          ∑' n : ℕ, zetaPrefixOnes (n + 1) (r + 2) * z ^ (n + 1) := by
        rw [hsum_act.tsum_eq_zero_add]; simp [zetaPrefixOnes]
      rw [hshift, ← ((summable_nat_add_iff 1).mpr hsum_act).tsum_sub (hsum_act.mul_left z)]
      refine (h1.congr_fun fun n => ?_).tsum_eq
      change zetaPrefixOnes (n + 1) (r + 2) * z ^ (n + 1) - z * (zetaPrefixOnes n (r + 2) * z ^ n) =
        zetaPrefixOnes n (r + 1) * z ^ (n + 1) / ((n : ℝ) + 1)
      have hrec_z : zetaPrefixOnes (n + 1) (r + 2) =
          zetaPrefixOnes n (r + 2) + zetaPrefixOnes n (r + 1) / ((n : ℝ) + 1) := rfl
      rw [hrec_z, pow_succ]; ring
    have h1z : 1 - z ≠ 0 := by linarith [(abs_lt.mp hz).2]
    have hval : ∑' n : ℕ, zetaPrefixOnes n (r + 2) * z ^ n =
        (-Real.log (1 - z)) ^ (r + 2) / (((r + 2).factorial : ℝ) * (1 - z)) := by
      rw [eq_div_iff (mul_ne_zero (by positivity) h1z)]
      have hfac_ne : ((r + 2).factorial : ℝ) ≠ 0 := by positivity
      calc (∑' n : ℕ, zetaPrefixOnes n (r + 2) * z ^ n) * (((r + 2).factorial : ℝ) * (1 - z))
          = ((1 - z) * ∑' n : ℕ, zetaPrefixOnes n (r + 2) * z ^ n) * ((r + 2).factorial : ℝ) := by ring
        _ = (-Real.log (1 - z)) ^ (r + 2) / ((r + 2).factorial : ℝ) * ((r + 2).factorial : ℝ) := by rw [hrel]
        _ = (-Real.log (1 - z)) ^ (r + 2) := div_mul_cancel₀ _ hfac_ne
    exact ⟨h1, hval ▸ hsum_act.hasSum⟩

lemma mpolyLogOnes_one_eq_log_pow (r : ℕ) (z : ℝ) (hz : |z| < 1) :
    mpolyLogOnes 1 r z = (-Real.log (1 - z)) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  have := (hasSum_zetaPrefixOnes_gf r z hz).1
  unfold mpolyLogOnes
  simpa [pow_one] using this.tsum_eq

/-! ### Beta-log integral `∫_0^1 s^a (-log s)^b ds = b! / (a + 1)^(b + 1)` -/

lemma tendsto_pow_mul_neg_log_pow_zero (a b : ℕ) :
    Tendsto (fun ε : ℝ => ε ^ (a + 1) * (-Real.log ε) ^ b) (𝓝[>] 0) (𝓝 0) := by
  cases b with
  | zero =>
    simpa using (tendsto_id.pow (a + 1) : Tendsto (fun ε : ℝ => ε ^ (a + 1)) (𝓝 0) (𝓝 _)).mono_left
      nhdsWithin_le_nhds
  | succ b =>
    set δ : ℝ := 1 / (2 * ((b + 1 : ℕ) : ℝ))
    have hδ : 0 < δ := by positivity
    have hlim : Tendsto (fun ε : ℝ => ((1 / δ) ^ (b + 1)) * ε ^ ((a : ℝ) + 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1 / 2)).continuousAt (x := (0 : ℝ))
      have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul ((1 / δ) ^ (b + 1))
      rw [Real.zero_rpow (by positivity : (a : ℝ) + 1 / 2 ≠ 0), mul_zero] at this
      exact this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    have hlog_nn : 0 ≤ -Real.log ε := by linarith [Real.log_neg hε.1 hε.2]
    have hlog_le : -Real.log ε ≤ (1 / δ) * ε ^ (-δ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hε.1 (-δ))
      rw [Real.log_rpow hε.1] at h1
      have : δ * (-Real.log ε) ≤ ε ^ (-δ) := by linarith
      rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hε.1.le _) (pow_nonneg hlog_nn _))]
    calc ε ^ (a + 1) * (-Real.log ε) ^ (b + 1)
        ≤ ε ^ (a + 1) * ((1 / δ) * ε ^ (-δ)) ^ (b + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le _) (pow_nonneg hε.1.le _)
      _ = (1 / δ) ^ (b + 1) * (ε ^ ((a + 1 : ℕ) : ℝ) * ε ^ (-(δ * ((b + 1 : ℕ) : ℝ)))) := by
          rw [mul_pow, ← Real.rpow_natCast ε (a + 1),
            ← Real.rpow_natCast (ε ^ (-δ)), ← Real.rpow_mul hε.1.le]; ring
      _ = (1 / δ) ^ (b + 1) * ε ^ ((a : ℝ) + 1 / 2) := by
          rw [← Real.rpow_add hε.1]
          congr 2; dsimp only [δ]; push_cast
          field_simp [(show (b : ℝ) + 1 ≠ 0 by positivity)]; ring

lemma intervalIntegral_pow_mul_neg_log_pow (a b : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ s in ε..1, s ^ a * (-Real.log s) ^ b =
      (b.factorial : ℝ) / ((a : ℝ) + 1) ^ (b + 1) -
        ∑ l ∈ Finset.range (b + 1),
          ((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
            (ε ^ (a + 1) * (-Real.log ε) ^ (b - l)) := by
  let F : ℝ → ℝ := fun s =>
    ∑ l ∈ Finset.range (b + 1),
      ((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
        (s ^ (a + 1) * (-Real.log s) ^ (b - l))
  have hFd : ∀ s ∈ Set.uIcc ε 1, HasDerivAt F (s ^ a * (-Real.log s) ^ b) s := by
    intro s hs
    have hs_pos : 0 < s := by
      rw [Set.uIcc_of_le hε1] at hs; linarith [hs.1]
    have dterm : ∀ l ∈ Finset.range (b + 1),
        HasDerivAt (fun u => ((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
            (u ^ (a + 1) * (-Real.log u) ^ (b - l)))
          (((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ l)) * (s ^ a * (-Real.log s) ^ (b - l)) -
           (if l < b then ((b.factorial : ℝ) / (((b - (l + 1)).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
              (s ^ a * (-Real.log s) ^ (b - (l + 1))) else 0)) s := by
      intro l hl
      have hl' := Finset.mem_range.mp hl
      have d1 : HasDerivAt (fun u => u ^ (a + 1)) (((a : ℝ) + 1) * s ^ a) s := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (a + 1) s
      have dlog : HasDerivAt (fun u => -Real.log u) (-s⁻¹) s := (Real.hasDerivAt_log hs_pos.ne').neg
      have d2 : HasDerivAt (fun u => (-Real.log u) ^ (b - l))
          (((b - l : ℕ) : ℝ) * (-Real.log s) ^ (b - l - 1) * (-s⁻¹)) s :=
        dlog.pow (b - l)
      refine ((d1.mul d2).const_mul _).congr_deriv ?_
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      by_cases hlt : l < b
      · rw [if_pos hlt]
        have hsub : b - l = (b - (l + 1)) + 1 := by omega
        have hfac : ((b - l).factorial : ℝ) = ((b - l : ℕ) : ℝ) * ((b - (l + 1)).factorial : ℝ) := by
          have hn : (b - l).factorial = (b - l) * (b - (l + 1)).factorial := by
            conv_lhs => rw [hsub, Nat.factorial_succ]
            rw [← hsub]
          exact_mod_cast hn
        have hpow_s : s ^ (a + 1) * s⁻¹ = s ^ a := by rw [pow_succ]; field_simp [hs_pos.ne']
        have hbl : b - l - 1 = b - (l + 1) := by omega
        rw [hbl]
        rw [show ((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
            (((a : ℝ) + 1) * s ^ a * (-Real.log s) ^ (b - l) +
              s ^ (a + 1) * (((b - l : ℕ) : ℝ) * (-Real.log s) ^ (b - (l + 1)) * -s⁻¹)) =
          ((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
            (((a : ℝ) + 1) * s ^ a * (-Real.log s) ^ (b - l)) -
          ((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
            (((b - l : ℕ) : ℝ) * (s ^ (a + 1) * s⁻¹) * (-Real.log s) ^ (b - (l + 1))) by ring,
          hpow_s, hfac]
        have hbl_ne : ((b - l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : b - l ≠ 0)
        rw [pow_succ ((a : ℝ) + 1) l]
        field_simp [ha1, hbl_ne, (show ((b - (l + 1)).factorial : ℝ) ≠ 0 by positivity)]
      · rw [if_neg hlt]
        have heq : l = b := by omega
        subst heq; simp only [Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero]
        rw [pow_succ ((a : ℝ) + 1) l]; field_simp [ha1]
    have hsum_d := HasDerivAt.fun_sum dterm
    refine hsum_d.congr_deriv ?_
    have htel : ∀ k : ℕ, k ≤ b →
        ∑ l ∈ Finset.range (k + 1),
          (((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ l)) * (s ^ a * (-Real.log s) ^ (b - l)) -
           (if l < b then ((b.factorial : ℝ) / (((b - (l + 1)).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
              (s ^ a * (-Real.log s) ^ (b - (l + 1))) else 0)) =
        s ^ a * (-Real.log s) ^ b -
          (if k < b then ((b.factorial : ℝ) / (((b - (k + 1)).factorial : ℝ) * ((a : ℝ) + 1) ^ (k + 1))) *
            (s ^ a * (-Real.log s) ^ (b - (k + 1))) else 0) := by
      intro k hk; induction k with
      | zero => simp [div_self (by positivity : (b.factorial : ℝ) ≠ 0)]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega), if_pos (by omega : k < b)]; ring
    simpa using htel b le_rfl
  have hcont : ContinuousOn (fun s : ℝ => s ^ a * (-Real.log s) ^ b) (Set.uIcc ε 1) := by
    rw [Set.uIcc_of_le hε1]
    refine (continuousOn_pow a).mul (ContinuousOn.pow (ContinuousOn.neg ?_) b)
    exact ContinuousOn.log continuousOn_id fun s hs => by linarith [hs.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hcont.intervalIntegrable]
  have hF1 : F 1 = (b.factorial : ℝ) / ((a : ℝ) + 1) ^ (b + 1) := by
    dsimp only [F]
    rw [Finset.sum_eq_single b]
    · simp
    · intro l hl hne
      have hl' := Finset.mem_range.mp hl
      simp [zero_pow (by omega : b - l ≠ 0)]
    · intro h; simp at h
  rw [hF1]

lemma integrableOn_and_integral_pow_mul_neg_log_pow (a b : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ a * (-Real.log s) ^ b) (Set.Ioo (0 : ℝ) 1) ∧
    (∫ s in Set.Ioo (0 : ℝ) 1, s ^ a * (-Real.log s) ^ b) =
      (b.factorial : ℝ) / ((a : ℝ) + 1) ^ (b + 1) := by
  let f : ℝ → ℝ := fun s => s ^ a * (-Real.log s) ^ b
  have hf_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f s := fun s hs =>
    mul_nonneg (pow_nonneg hs.1.le a) (pow_nonneg (by linarith [Real.log_neg hs.1 hs.2]) b)
  let seq : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2)
  have hseq_pos : ∀ N, 0 < seq N := fun N => by positivity
  have hseq_lt1 : ∀ N, seq N < 1 := fun N => div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hseq_anti : Antitone seq := fun m n h =>
    one_div_le_one_div_of_le (by positivity) (by
      have hm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      linarith)
  have hseq_lim : Tendsto seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun N => by
        dsimp only [seq, Function.comp_apply]; push_cast; ring)
      (Eventually.of_forall hseq_pos)
  let g : ℕ → ℝ → ℝ≥0∞ := fun N s => Set.indicator (Set.Ioc (seq N) 1) (fun t => ENNReal.ofReal (f t)) s
  have hg_meas : ∀ N, Measurable (g N) := fun N =>
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const a).mul ((Real.measurable_log.neg).pow_const b))).indicator
      measurableSet_Ioc
  have hg_mono : Monotone g := fun m n h s => by
    by_cases hm : s ∈ Set.Ioc (seq m) 1
    · have hn : s ∈ Set.Ioc (seq n) 1 := ⟨lt_of_le_of_lt (hseq_anti h) hm.1, hm.2⟩
      simp [g, hm, hn]
    · simp [g, hm]
  have hsup : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ⨆ N, g N s = ENNReal.ofReal (f s) := fun s hs => by
    apply le_antisymm
    · refine iSup_le fun N => ?_; by_cases h : s ∈ Set.Ioc (seq N) 1 <;> simp [g, h]
    · obtain ⟨N, hN⟩ := exists_nat_gt (1 / s)
      have hlt : seq N < s := by
        dsimp only [seq]; rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hs.1).mp hN; nlinarith [hs.1]
      exact le_iSup_of_le N (by simp [g, hlt, hs.2.le])
  have hlint_N : ∀ N, ∫⁻ s in Set.Ioo (0 : ℝ) 1, g N s =
      ENNReal.ofReal (∫ s in seq N..1, f s) := fun N => by
    have h1 : ∫⁻ s in Set.Ioo (0 : ℝ) 1, g N s = ∫⁻ s in Set.Ioc (seq N) 1, ENNReal.ofReal (f s) := by
      rw [setLIntegral_indicator measurableSet_Ioc]
      have hinter : Set.Ioc (seq N) 1 ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (seq N) 1 := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
        exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, ⟨lt_trans (hseq_pos N) h.1, h.2⟩⟩⟩
      rw [hinter]
      exact setLIntegral_congr Ioo_ae_eq_Ioc
    rw [h1]
    have hcont : ContinuousOn f (Set.Icc (seq N) 1) :=
      (continuousOn_pow a).mul (ContinuousOn.pow (ContinuousOn.neg
        (ContinuousOn.log continuousOn_id fun s hs => ne_of_gt (lt_of_lt_of_le (hseq_pos N) hs.1))) b)
    have hint : IntegrableOn f (Set.Ioc (seq N) 1) :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
        mul_nonneg (pow_nonneg (lt_trans (hseq_pos N) hs.1).le a)
          (pow_nonneg (by linarith [Real.log_nonpos (lt_trans (hseq_pos N) hs.1).le hs.2]) b)),
      intervalIntegral.integral_of_le (hseq_lt1 N).le]
  have hlim_int : Tendsto (fun N => ∫ s in seq N..1, f s) atTop
      (𝓝 ((b.factorial : ℝ) / ((a : ℝ) + 1) ^ (b + 1))) := by
    have heq : (fun N => ∫ s in seq N..1, f s) = fun N =>
        (b.factorial : ℝ) / ((a : ℝ) + 1) ^ (b + 1) -
          ∑ l ∈ Finset.range (b + 1),
            ((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
              ((seq N) ^ (a + 1) * (-Real.log (seq N)) ^ (b - l)) := by
      ext N; exact intervalIntegral_pow_mul_neg_log_pow a b (seq N) (hseq_pos N) (hseq_lt1 N).le
    rw [heq]
    have hsum_lim : Tendsto (fun N => ∑ l ∈ Finset.range (b + 1),
        ((b.factorial : ℝ) / (((b - l).factorial : ℝ) * ((a : ℝ) + 1) ^ (l + 1))) *
          ((seq N) ^ (a + 1) * (-Real.log (seq N)) ^ (b - l))) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (b + 1)) fun l _ =>
        ((tendsto_pow_mul_neg_log_pow_zero a (b - l)).comp hseq_lim).const_mul _
    simpa using tendsto_const_nhds.sub hsum_lim
  have hlint_eq : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f s) =
      ENNReal.ofReal ((b.factorial : ℝ) / ((a : ℝ) + 1) ^ (b + 1)) := by
    calc ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f s)
        = ∫⁻ s in Set.Ioo (0 : ℝ) 1, ⨆ N, g N s := setLIntegral_congr_fun measurableSet_Ioo (fun s hs => (hsup s hs).symm)
      _ = ⨆ N, ∫⁻ s in Set.Ioo (0 : ℝ) 1, g N s := lintegral_iSup hg_meas hg_mono
      _ = ⨆ N, ENNReal.ofReal (∫ s in seq N..1, f s) := by simp_rw [hlint_N]
      _ = ENNReal.ofReal ((b.factorial : ℝ) / ((a : ℝ) + 1) ^ (b + 1)) := by
          have hlim_enn := (ENNReal.continuous_ofReal.tendsto _).comp hlim_int
          have hmono_enn : Monotone (fun N => ENNReal.ofReal (∫ s in seq N..1, f s)) := fun m n h => by
            dsimp only; rw [← hlint_N m, ← hlint_N n]; exact lintegral_mono (hg_mono h)
          exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_enn) hlim_enn
  have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((measurable_id.pow_const a).mul ((Real.measurable_log.neg).pow_const b)).aestronglyMeasurable
  have hint_f : IntegrableOn f (Set.Ioo (0 : ℝ) 1) := by
    refine ⟨hmeas_f, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn), hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_f, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_f (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn)
  rw [hlint_eq] at hof
  have := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo hf_nn),
    ENNReal.toReal_ofReal (by positivity)] at this


/-! ### Part 3d: `afsn3_change_of_vars`, Theorem 4.3, Corollaries 4.4–4.5, `Li_2(1/2)`, and `OMA.solution` -/

lemma afsn3_rhs_zero (m p : ℕ) (x : ℝ) : afsn3RHS m p x 1 = 0 := by
  unfold afsn3RHS
  have h0 : ∀ k r : ℕ, mpolyLogOnes k r 0 = 0 := fun k r => by
    unfold mpolyLogOnes; simp [zero_pow (Nat.succ_ne_zero _)]
  simp [h0]

lemma choose_triple_div_fact (p k j l : ℕ) (hk : k < p) (hj : j ≤ k) (hl : l ≤ k - j) :
    ((p - 1).choose k : ℝ) * (k.choose j : ℝ) * ((k - j).choose l : ℝ) / ((p - 1).factorial : ℝ) =
      1 / (((p - 1 - k).factorial : ℝ) * (j.factorial : ℝ) * ((k - j - l).factorial : ℝ) * (l.factorial : ℝ)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ p - 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hj
  have h3 := Nat.choose_mul_factorial_mul_factorial hl
  have hnat : (p - 1).choose k * k.choose j * (k - j).choose l *
      ((p - 1 - k).factorial * j.factorial * (k - j - l).factorial * l.factorial) = (p - 1).factorial := by
    calc (p - 1).choose k * k.choose j * (k - j).choose l *
            ((p - 1 - k).factorial * j.factorial * (k - j - l).factorial * l.factorial)
        = (p - 1).choose k * (p - 1 - k).factorial *
            ((k.choose j * j.factorial) * ((k - j).choose l * l.factorial * (k - j - l).factorial)) := by ring
      _ = (p - 1).choose k * (p - 1 - k).factorial * (k.choose j * j.factorial * (k - j).factorial) := by rw [h3]
      _ = (p - 1).choose k * (p - 1 - k).factorial * k.factorial := by rw [h2]
      _ = (p - 1).factorial := by linarith
  have hr : ((p - 1).choose k : ℝ) * (k.choose j : ℝ) * ((k - j).choose l : ℝ) *
      (((p - 1 - k).factorial : ℝ) * (j.factorial : ℝ) * ((k - j - l).factorial : ℝ) * (l.factorial : ℝ)) =
      ((p - 1).factorial : ℝ) := by exact_mod_cast hnat
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith

lemma sign_afsn3 (k j l : ℕ) (hj : j ≤ k) (hl : l ≤ k - j) :
    (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (k - j - l) = -((-1 : ℝ) ^ (l + k)) := by
  rw [← pow_add]
  have hpar : (j + 1) + (k - j - l) + (l + k) = 2 * k + 1 := by omega
  have hmul : (-1 : ℝ) ^ ((j + 1) + (k - j - l)) * (-1 : ℝ) ^ (l + k) = -1 := by
    rw [← pow_add, hpar, pow_succ, pow_mul]; norm_num
  have hsq : (-1 : ℝ) ^ (l + k) * (-1 : ℝ) ^ (l + k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ ((j + 1) + (k - j - l))
      = (-1 : ℝ) ^ ((j + 1) + (k - j - l)) * ((-1 : ℝ) ^ (l + k) * (-1 : ℝ) ^ (l + k)) := by rw [hsq, mul_one]
    _ = ((-1 : ℝ) ^ ((j + 1) + (k - j - l)) * (-1 : ℝ) ^ (l + k)) * (-1 : ℝ) ^ (l + k) := by ring
    _ = -((-1 : ℝ) ^ (l + k)) := by rw [hmul]; ring

lemma integral_mpoly_term1 (j l : ℕ) (v : ℝ) (hv : |v| < 1) :
    IntegrableOn (fun s : ℝ =>
      ((-Real.log (1 - v * s)) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
        ((-Real.log s) ^ l / (l.factorial : ℝ)) / s) (Set.Ioo (0 : ℝ) 1) ∧
    (∫ s in Set.Ioo (0 : ℝ) 1,
      ((-Real.log (1 - v * s)) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
        ((-Real.log s) ^ l / (l.factorial : ℝ)) / s) = mpolyLogOnes (l + 2) j v := by
  let g : ℕ → ℝ → ℝ := fun n s =>
    (zetaPrefixOnes n j * v ^ (n + 1) / (((n : ℝ) + 1) * (l.factorial : ℝ))) *
      (s ^ n * (-Real.log s) ^ l)
  have hg_int : ∀ n, IntegrableOn (g n) (Set.Ioo (0 : ℝ) 1) := fun n =>
    (integrableOn_and_integral_pow_mul_neg_log_pow n l).1.const_mul _
  have hg_norm : ∀ n, (∫ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖) =
      zetaPrefixOnes n j * |v| ^ (n + 1) / ((n : ℝ) + 1) ^ (l + 2) := fun n => by
    have hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ s ^ n * (-Real.log s) ^ l := fun s hs =>
      mul_nonneg (pow_nonneg hs.1.le n) (pow_nonneg (by linarith [Real.log_neg hs.1 hs.2]) l)
    have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖g n s‖ =
        (zetaPrefixOnes n j * |v| ^ (n + 1) / (((n : ℝ) + 1) * (l.factorial : ℝ))) *
          (s ^ n * (-Real.log s) ^ l) := fun s hs => by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
        abs_of_nonneg (zetaPrefixOnes_nonneg n j), abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * (l.factorial : ℝ)),
        abs_of_nonneg (hnn s hs)]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      (integrableOn_and_integral_pow_mul_neg_log_pow n l).2]
    have hl_ne : (l.factorial : ℝ) ≠ 0 := by positivity
    have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show l + 2 = (l + 1) + 1 by omega, pow_succ]
    field_simp [hl_ne, hn_ne]; ring
  have hsum_norm : Summable (fun n => ∫ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖) := by
    simp_rw [hg_norm]
    refine Summable.of_nonneg_of_le (fun n => by
      have := zetaPrefixOnes_nonneg n j; positivity) (fun n => ?_)
      ((summable_zetaPrefix_mul_geom j |v| (abs_nonneg v) hv).mul_left |v|)
    calc zetaPrefixOnes n j * |v| ^ (n + 1) / ((n : ℝ) + 1) ^ (l + 2)
        ≤ zetaPrefixOnes n j * |v| ^ (n + 1) / 1 :=
          div_le_div_of_nonneg_left (by have := zetaPrefixOnes_nonneg n j; positivity) one_pos
            (one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]))
      _ = |v| * (zetaPrefixOnes n j * |v| ^ n) := by rw [div_one, pow_succ]; ring
  have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n => g n s)
        (((-Real.log (1 - v * s)) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
          ((-Real.log s) ^ l / (l.factorial : ℝ)) / s) := fun s hs => by
    have hvs : |v * s| < 1 := by
      rw [abs_mul, abs_of_pos hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hs.2.le) hv
    have hgf := (hasSum_zetaPrefixOnes_gf j (v * s) hvs).1
    have hmul : HasSum (fun n => g n s)
        (((-Real.log (1 - v * s)) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
          ((-Real.log s) ^ l / ((l.factorial : ℝ) * s))) :=
      (hgf.mul_right ((-Real.log s) ^ l / ((l.factorial : ℝ) * s))).congr_fun fun n => by
        dsimp only [g]; rw [mul_pow, pow_succ s n]
        field_simp [hs.1.ne', (show (n : ℝ) + 1 ≠ 0 by positivity), (show (l.factorial : ℝ) ≠ 0 by positivity)]
    convert hmul using 1
    ring
  have hsum_int : HasSum (fun n => ∫ s in Set.Ioo (0 : ℝ) 1, g n s)
      (mpolyLogOnes (l + 2) j v) := by
    unfold mpolyLogOnes
    have heq : ∀ n, (∫ s in Set.Ioo (0 : ℝ) 1, g n s) =
        zetaPrefixOnes n j * v ^ (n + 1) / ((n : ℝ) + 1) ^ (l + 2) := fun n => by
      dsimp only [g]; rw [integral_const_mul, (integrableOn_and_integral_pow_mul_neg_log_pow n l).2]
      have hl_ne : (l.factorial : ℝ) ≠ 0 := by positivity
      have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [show l + 2 = (l + 1) + 1 by omega, pow_succ]
      field_simp [hl_ne, hn_ne]; ring
    simp_rw [heq]
    exact (summable_mpolyLogOnes_of_two_le (l + 2) j (by omega) v hv.le).hasSum
  have hfin : (∑' n, ∫⁻ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖ₑ) ≠ ⊤ := by
    have heq : ∀ n, (∫⁻ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖ₑ) =
        ENNReal.ofReal (∫ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖) := fun n =>
      (ofReal_integral_norm_eq_lintegral_enorm (hg_int n)).symm
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n => setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_ne_top
  let target : ℝ → ℝ := fun s =>
    ((-Real.log (1 - v * s)) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
      ((-Real.log s) ^ l / (l.factorial : ℝ)) / s
  have hcont_t : ContinuousOn target (Set.Ioo (0 : ℝ) 1) := by
    have h1vs : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 1 - v * s ≠ 0 := fun s hs => by
      have : |v * s| < 1 := by
        rw [abs_mul, abs_of_pos hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hs.2.le) hv
      linarith [(abs_lt.mp this).2]
    refine (((((by fun_prop : ContinuousOn (fun s => 1 - v * s) _).log h1vs).neg.pow (j + 1)).div_const _).mul
      (((continuousOn_id.log fun s hs => hs.1.ne').neg.pow l).div_const _)).div continuousOn_id
      fun s hs => hs.1.ne'
  have hint_target : IntegrableOn target (Set.Ioo (0 : ℝ) 1) := by
    refine ⟨hcont_t.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    have hle : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖target s‖ₑ ≤ ∑' n, ‖g n s‖ₑ := fun s hs =>
      le_of_tendsto (hpt s hs).tendsto_sum_nat.enorm (Eventually.of_forall fun N =>
        (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum (Finset.range N)))
    exact lt_of_le_of_lt ((setLIntegral_mono' measurableSet_Ioo hle).trans_eq
      (lintegral_tsum fun n => (hg_int n).aestronglyMeasurable.enorm)) hfin.lt_top
  have hswap : (∫ s in Set.Ioo (0 : ℝ) 1, target s) = ∑' n, ∫ s in Set.Ioo (0 : ℝ) 1, g n s := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs => (hpt s hs).tsum_eq.symm]
    exact (integral_tsum_of_summable_integral_norm hg_int hsum_norm).symm
  exact ⟨hint_target, by rw [hswap, hsum_int.tsum_eq]⟩

lemma integral_mpoly_term2 (j l : ℕ) (v : ℝ) (hv : |v| < 1) :
    IntegrableOn (fun s : ℝ =>
      ((-Real.log (1 - v * s)) ^ (j + 1) / (((j + 1).factorial : ℝ) * (1 - v * s))) *
        v * ((-Real.log s) ^ l / (l.factorial : ℝ))) (Set.Ioo (0 : ℝ) 1) ∧
    (∫ s in Set.Ioo (0 : ℝ) 1,
      ((-Real.log (1 - v * s)) ^ (j + 1) / (((j + 1).factorial : ℝ) * (1 - v * s))) *
        v * ((-Real.log s) ^ l / (l.factorial : ℝ))) = mpolyLogOnes (l + 1) (j + 1) v := by
  let g : ℕ → ℝ → ℝ := fun n s =>
    (zetaPrefixOnes n (j + 1) * v ^ (n + 1) / (l.factorial : ℝ)) * (s ^ n * (-Real.log s) ^ l)
  have hg_int : ∀ n, IntegrableOn (g n) (Set.Ioo (0 : ℝ) 1) := fun n =>
    (integrableOn_and_integral_pow_mul_neg_log_pow n l).1.const_mul _
  have hg_norm : ∀ n, (∫ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖) =
      zetaPrefixOnes n (j + 1) * |v| ^ (n + 1) / ((n : ℝ) + 1) ^ (l + 1) := fun n => by
    have hnn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ s ^ n * (-Real.log s) ^ l := fun s hs =>
      mul_nonneg (pow_nonneg hs.1.le n) (pow_nonneg (by linarith [Real.log_neg hs.1 hs.2]) l)
    have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖g n s‖ =
        (zetaPrefixOnes n (j + 1) * |v| ^ (n + 1) / (l.factorial : ℝ)) * (s ^ n * (-Real.log s) ^ l) := fun s hs => by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
        abs_of_nonneg (zetaPrefixOnes_nonneg n (j + 1)), abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (l.factorial : ℝ)), abs_of_nonneg (hnn s hs)]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      (integrableOn_and_integral_pow_mul_neg_log_pow n l).2]
    field_simp [(show (l.factorial : ℝ) ≠ 0 by positivity)]
  have hsum_norm : Summable (fun n => ∫ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖) := by
    simp_rw [hg_norm]
    refine Summable.of_nonneg_of_le (fun n => by
      have := zetaPrefixOnes_nonneg n (j + 1); positivity) (fun n => ?_)
      ((summable_zetaPrefix_mul_geom (j + 1) |v| (abs_nonneg v) hv).mul_left |v|)
    calc zetaPrefixOnes n (j + 1) * |v| ^ (n + 1) / ((n : ℝ) + 1) ^ (l + 1)
        ≤ zetaPrefixOnes n (j + 1) * |v| ^ (n + 1) / 1 :=
          div_le_div_of_nonneg_left (by have := zetaPrefixOnes_nonneg n (j + 1); positivity) one_pos
            (one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]))
      _ = |v| * (zetaPrefixOnes n (j + 1) * |v| ^ n) := by rw [div_one, pow_succ]; ring
  have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n => g n s)
        (((-Real.log (1 - v * s)) ^ (j + 1) / (((j + 1).factorial : ℝ) * (1 - v * s))) *
          v * ((-Real.log s) ^ l / (l.factorial : ℝ))) := fun s hs => by
    have hvs : |v * s| < 1 := by
      rw [abs_mul, abs_of_pos hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hs.2.le) hv
    have hgf := (hasSum_zetaPrefixOnes_gf j (v * s) hvs).2
    have hmul : HasSum (fun n => g n s)
        (((-Real.log (1 - v * s)) ^ (j + 1) / (((j + 1).factorial : ℝ) * (1 - v * s))) *
          (v * ((-Real.log s) ^ l / (l.factorial : ℝ)))) :=
      (hgf.mul_right (v * ((-Real.log s) ^ l / (l.factorial : ℝ)))).congr_fun fun n => by
        dsimp only [g]; rw [mul_pow, pow_succ v n]
        field_simp [(show (l.factorial : ℝ) ≠ 0 by positivity)]
    convert hmul using 1
    ring
  have hsum_int : HasSum (fun n => ∫ s in Set.Ioo (0 : ℝ) 1, g n s)
      (mpolyLogOnes (l + 1) (j + 1) v) := by
    have hsn : Summable (fun n => zetaPrefixOnes n (j + 1) * |v| ^ (n + 1) / ((n : ℝ) + 1) ^ (l + 1)) := by
      simpa only [hg_norm] using hsum_norm
    have hsum_r : Summable (fun n => zetaPrefixOnes n (j + 1) * v ^ (n + 1) / ((n : ℝ) + 1) ^ (l + 1)) := by
      refine Summable.of_norm_bounded hsn fun n => ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (zetaPrefixOnes_nonneg n (j + 1)), abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ (l + 1))]
    unfold mpolyLogOnes
    have heq : ∀ n, (∫ s in Set.Ioo (0 : ℝ) 1, g n s) =
        zetaPrefixOnes n (j + 1) * v ^ (n + 1) / ((n : ℝ) + 1) ^ (l + 1) := fun n => by
      dsimp only [g]; rw [integral_const_mul, (integrableOn_and_integral_pow_mul_neg_log_pow n l).2]
      field_simp [(show (l.factorial : ℝ) ≠ 0 by positivity)]
    simp_rw [heq]; exact hsum_r.hasSum
  have hfin : (∑' n, ∫⁻ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖ₑ) ≠ ⊤ := by
    have heq : ∀ n, (∫⁻ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖ₑ) =
        ENNReal.ofReal (∫ s in Set.Ioo (0 : ℝ) 1, ‖g n s‖) := fun n =>
      (ofReal_integral_norm_eq_lintegral_enorm (hg_int n)).symm
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n => setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_ne_top
  let target : ℝ → ℝ := fun s =>
    ((-Real.log (1 - v * s)) ^ (j + 1) / (((j + 1).factorial : ℝ) * (1 - v * s))) *
      v * ((-Real.log s) ^ l / (l.factorial : ℝ))
  have hcont_t : ContinuousOn target (Set.Ioo (0 : ℝ) 1) := by
    have h1vs : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 1 - v * s ≠ 0 := fun s hs => by
      have : |v * s| < 1 := by
        rw [abs_mul, abs_of_pos hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hs.2.le) hv
      linarith [(abs_lt.mp this).2]
    refine (((((by fun_prop : ContinuousOn (fun s => 1 - v * s) _).log h1vs).neg.pow (j + 1)).div
      (continuousOn_const.mul (by fun_prop)) fun s hs => mul_ne_zero (by positivity) (h1vs s hs)).mul
      continuousOn_const).mul (((continuousOn_id.log fun s hs => hs.1.ne').neg.pow l).div_const _)
  have hint_target : IntegrableOn target (Set.Ioo (0 : ℝ) 1) := by
    refine ⟨hcont_t.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    have hle : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖target s‖ₑ ≤ ∑' n, ‖g n s‖ₑ := fun s hs =>
      le_of_tendsto (hpt s hs).tendsto_sum_nat.enorm (Eventually.of_forall fun N =>
        (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum (Finset.range N)))
    exact lt_of_le_of_lt ((setLIntegral_mono' measurableSet_Ioo hle).trans_eq
      (lintegral_tsum fun n => (hg_int n).aestronglyMeasurable.enorm)) hfin.lt_top
  have hswap : (∫ s in Set.Ioo (0 : ℝ) 1, target s) = ∑' n, ∫ s in Set.Ioo (0 : ℝ) 1, g n s := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs => (hpt s hs).tsum_eq.symm]
    exact (integral_tsum_of_summable_integral_norm hg_int hsum_norm).symm
  exact ⟨hint_target, by rw [hswap, hsum_int.tsum_eq]⟩

lemma afsn3_change_of_vars (m p : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) (x u : ℝ)
    (hx0 : x ≠ 0) (hu_pos : 0 < u) (hvu : |1 - u| < 1)
    (heq_u : u = 1 - x * u ^ m)
    (hφ_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 + ((m : ℝ) - 1) * (1 - u) * s)
    (hsum_coeff : Summable (fun n : ℕ =>
      ((m * (n + 1)).choose (n + 1) : ℝ) * |x| ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1)))
    (hlog_sum : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ =>
        ((m * (n + 1)).choose (n + 1) : ℝ) * (-x * (s * (u / (1 - (1 - u) * s)) ^ m)) ^ (n + 1) / ((n : ℝ) + 1))
        ((m : ℝ) * Real.log (1 - (1 - u) * s))) :
    HasSum (fun n : ℕ =>
      ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1))
      (afsn3RHS m p x u) := by
  set v : ℝ := 1 - u
  have hv0 : v ≠ 0 := by
    intro h; have : x * u ^ m = 0 := by linarith
    exact (mul_ne_zero hx0 (pow_ne_zero m hu_pos.ne')) this
  have hts_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - v * s := fun s hs => by
    have : |v * s| < 1 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hs.2) hvu
    linarith [(abs_lt.mp this).2]
  let φ : ℝ → ℝ := fun s => s * (u / (1 - v * s)) ^ m
  let φ' : ℝ → ℝ := fun s => φ s * (1 / s + (m : ℝ) * v / (1 - v * s))
  have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs => by
    have hts := hts_pos s (Set.Ioo_subset_Icc_self hs)
    have dt : HasDerivAt (fun w => 1 - v * w) (-v) s :=
      (((hasDerivAt_id s).const_mul v).const_sub 1).congr_deriv (by ring)
    have dq : HasDerivAt (fun w => u / (1 - v * w)) (u * v / (1 - v * s) ^ 2) s := by
      refine ((hasDerivAt_const s u).div dt hts.ne').congr_deriv ?_
      field_simp [hts.ne']; ring
    have dp : HasDerivAt (fun w => (u / (1 - v * w)) ^ m)
        ((m : ℝ) * (u / (1 - v * s)) ^ m * (v / (1 - v * s))) s := by
      refine (dq.pow m).congr_deriv ?_
      have hpow : (u / (1 - v * s)) ^ m = (u / (1 - v * s)) * (u / (1 - v * s)) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        exact pow_succ' (u / (1 - v * s)) (m - 1)
      rw [hpow]; field_simp [hts.ne', hu_pos.ne']
    refine ((hasDerivAt_id s).mul dp).congr_deriv ?_
    dsimp only [φ', φ, id]; field_simp [hs.1.ne', hts.ne']
  have hφ'_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < φ' s := fun s hs => by
    have hts := hts_pos s (Set.Ioo_subset_Icc_self hs)
    have hφs : 0 < φ s := mul_pos hs.1 (pow_pos (div_pos hu_pos hts) m)
    have hfac : 1 / s + (m : ℝ) * v / (1 - v * s) =
        (1 + ((m : ℝ) - 1) * v * s) / (s * (1 - v * s)) := by
      have hts' : 1 - s * v ≠ 0 := by linarith
      field_simp [hs.1.ne', hts.ne', hts']; ring
    rw [show φ' s = φ s * (1 / s + (m : ℝ) * v / (1 - v * s)) from rfl, hfac]
    exact mul_pos hφs (div_pos (hφ_pos s hs) (mul_pos hs.1 hts))
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    continuousOn_id.mul (ContinuousOn.pow (continuousOn_const.div (by fun_prop)
      fun s hs => (hts_pos s hs).ne') m)
  have hφ_mono : StrictMonoOn φ (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hφ_cont fun s hs => by
      rw [interior_Icc] at hs; rw [(hφ_deriv s hs).deriv]; exact hφ'_pos s hs
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by simp [φ, v, div_self hu_pos.ne']
  have hφ_img : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hφ0 ▸ hφ_mono (by norm_num) (Set.Ioo_subset_Icc_self hs) hs.1,
        hφ1 ▸ hφ_mono (Set.Ioo_subset_Icc_self hs) (by norm_num) hs.2⟩
    · intro hy
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hφ_cont
        (by rwa [hφ0, hφ1])
      exact ⟨s, hs, hseq⟩
  have hlog_φ : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      -Real.log (φ s) =
        Real.log |x| + (-Real.log |v| + ((m : ℝ) * Real.log (1 - v * s) + (-Real.log s))) := by
    intro s hs
    have hts := hts_pos s (Set.Ioo_subset_Icc_self hs)
    have hxm : |x| * u ^ m = |v| := by
      have h1 : x * u ^ m = v := by linarith
      have := congrArg abs h1
      rwa [abs_mul, abs_of_pos (pow_pos hu_pos m)] at this
    have hmlogu : (m : ℝ) * Real.log u = Real.log |v| - Real.log |x| := by
      have := congrArg Real.log hxm
      rw [Real.log_mul (abs_ne_zero.mpr hx0) (pow_pos hu_pos m).ne', Real.log_pow] at this
      linarith
    dsimp only [φ]
    rw [Real.log_mul hs.1.ne' (pow_pos (div_pos hu_pos hts) m).ne',
      Real.log_pow, Real.log_div hu_pos.ne' hts.ne']
    linarith
  -- Step 1: Express the target series sum as an integral over `y ∈ Ioo 0 1`
  let Fterm : ℕ → ℝ → ℝ := fun n y =>
    (((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) * ((p - 1).factorial : ℝ))) *
      (y ^ n * (-Real.log y) ^ (p - 1))
  have hFt_int : ∀ n, IntegrableOn (Fterm n) (Set.Ioo (0 : ℝ) 1) := fun n =>
    (integrableOn_and_integral_pow_mul_neg_log_pow n (p - 1)).1.const_mul _
  have hFt_norm : ∀ n, (∫ y in Set.Ioo (0 : ℝ) 1, ‖Fterm n y‖) =
      ((m * (n + 1)).choose (n + 1) : ℝ) * |x| ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1) := fun n => by
    have hnn : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ y ^ n * (-Real.log y) ^ (p - 1) := fun y hy =>
      mul_nonneg (pow_nonneg hy.1.le n) (pow_nonneg (by linarith [Real.log_neg hy.1 hy.2]) _)
    have hcongr : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ‖Fterm n y‖ =
        (((m * (n + 1)).choose (n + 1) : ℝ) * |x| ^ (n + 1) / (((n : ℝ) + 1) * ((p - 1).factorial : ℝ))) *
          (y ^ n * (-Real.log y) ^ (p - 1)) := fun y hy => by
      dsimp only [Fterm]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * ((p - 1).factorial : ℝ)),
        abs_of_nonneg (hnn y hy)]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      (integrableOn_and_integral_pow_mul_neg_log_pow n (p - 1)).2,
      show p - 1 + 1 = p by omega]
    rw [pow_succ ((n : ℝ) + 1) p]
    field_simp [(show ((p - 1).factorial : ℝ) ≠ 0 by positivity), (show (n : ℝ) + 1 ≠ 0 by positivity)]
  have hsum_Ft_norm : Summable (fun n => ∫ y in Set.Ioo (0 : ℝ) 1, ‖Fterm n y‖) := by
    simpa only [hFt_norm] using hsum_coeff
  have hsum_Ft_real : Summable (fun n =>
      ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1)) :=
    Summable.of_norm_bounded hsum_coeff fun n => by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ (p + 1))]
  let g_y : ℝ → ℝ := fun y => ∑' n, Fterm n y
  have hsum_eq_int : (∑' n : ℕ, ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1)) =
      ∫ y in Set.Ioo (0 : ℝ) 1, g_y y := by
    rw [← integral_tsum_of_summable_integral_norm hFt_int hsum_Ft_norm]
    refine tsum_congr fun n => ?_
    dsimp only [Fterm]
    rw [integral_const_mul, (integrableOn_and_integral_pow_mul_neg_log_pow n (p - 1)).2,
      show p - 1 + 1 = p by omega, pow_succ ((n : ℝ) + 1) p]
    field_simp [(show ((p - 1).factorial : ℝ) ≠ 0 by positivity), (show (n : ℝ) + 1 ≠ 0 by positivity)]
  -- Step 2: Change variables y = φ(s) on Ioo 0 1
  have hcov : (∫ y in Set.Ioo (0 : ℝ) 1, g_y y) =
      ∫ s in Set.Ioo (0 : ℝ) 1, φ' s * g_y (φ s) := by
    conv_lhs => rw [← hφ_img]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun s hs => (hφ_deriv s hs).hasDerivWithinAt) (hφ_mono.injOn.mono Set.Ioo_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [abs_of_pos (hφ'_pos s hs), smul_eq_mul]
  -- Step 3: Expand `φ' s * g_y (φ s)` pointwise using `hlog_sum` and the multinomial theorem
  let termRHS : ℕ → ℕ → ℕ → ℝ → ℝ := fun k j l s =>
    -((-1 : ℝ) ^ (l + k) * ((j : ℝ) + 1) * (m : ℝ) ^ (j + 1) /
      (((p - 1 - k).factorial : ℝ) * ((k - j - l).factorial : ℝ))) *
    Real.log |x| ^ (p - 1 - k) * Real.log |v| ^ (k - j - l) *
    (((-Real.log (1 - v * s)) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
        ((-Real.log s) ^ l / (l.factorial : ℝ)) / s +
      (m : ℝ) * (((-Real.log (1 - v * s)) ^ (j + 1) / (((j + 1).factorial : ℝ) * (1 - v * s))) *
        v * ((-Real.log s) ^ l / (l.factorial : ℝ))))
  have hpt_rhs : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      φ' s * g_y (φ s) =
        ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
          termRHS k j l s := by
    intro s hs
    have hφs_pos : 0 < φ s := mul_pos hs.1 (pow_pos (div_pos hu_pos (hts_pos s (Set.Ioo_subset_Icc_self hs))) m)
    have hgy_val : g_y (φ s) =
        (m : ℝ) * Real.log (1 - v * s) * (-Real.log (φ s)) ^ (p - 1) / (((p - 1).factorial : ℝ) * φ s) := by
      have hmul := (hlog_sum s hs).mul_right
        ((-Real.log (φ s)) ^ (p - 1) / (((p - 1).factorial : ℝ) * φ s))
      have heq_fn : (fun n => Fterm n (φ s)) = fun n =>
          ((m * (n + 1)).choose (n + 1) : ℝ) * (-x * φ s) ^ (n + 1) / ((n : ℝ) + 1) *
            ((-Real.log (φ s)) ^ (p - 1) / (((p - 1).factorial : ℝ) * φ s)) := by
        ext n
        change ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) * ((p - 1).factorial : ℝ)) *
            ((φ s) ^ n * (-Real.log (φ s)) ^ (p - 1)) = _
        have hpow : (φ s) ^ (n + 1) = (φ s) ^ n * φ s := pow_succ (φ s) n
        have hmul_p : (-x * φ s) ^ (n + 1) = (-x) ^ (n + 1) * ((φ s) ^ n * φ s) := by
          rw [mul_pow, hpow]
        rw [hmul_p]
        field_simp [hφs_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity),
          (show ((p - 1).factorial : ℝ) ≠ 0 by positivity)]
      dsimp only [g_y]
      rw [heq_fn, hmul.tsum_eq]; ring
    rw [hgy_val]
    have hcancel : φ' s * ((m : ℝ) * Real.log (1 - v * s) * (-Real.log (φ s)) ^ (p - 1) /
        (((p - 1).factorial : ℝ) * φ s)) =
        ((m : ℝ) * Real.log (1 - v * s) * (-Real.log (φ s)) ^ (p - 1) / ((p - 1).factorial : ℝ)) *
          (1 / s + (m : ℝ) * v / (1 - v * s)) := by
      dsimp only [φ']; field_simp [hφs_pos.ne']
    rw [hcancel, hlog_φ s hs]
    set A := Real.log |x|
    set B := -Real.log |v|
    set C := (m : ℝ) * Real.log (1 - v * s)
    set D := -Real.log s
    have hmult : (A + (B + (C + D))) ^ (p - 1) =
        ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
          ((p - 1).choose k : ℝ) * (k.choose j : ℝ) * ((k - j).choose l : ℝ) *
            A ^ (p - 1 - k) * B ^ (k - j - l) * C ^ j * D ^ l := by
      rw [show A + (B + (C + D)) = (B + (C + D)) + A by ring, add_pow]
      rw [show p - 1 + 1 = p by omega]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show B + (C + D) = C + (D + B) by ring, add_pow, Finset.sum_mul, Finset.sum_mul]
      rw [show ∑ j ∈ Finset.range (k + 1), C ^ j * (D + B) ^ (k - j) * (k.choose j : ℝ) * A ^ (p - 1 - k) * ((p - 1).choose k : ℝ) =
        ∑ j ∈ Finset.range (k + 1), ((p - 1).choose k : ℝ) * (k.choose j : ℝ) * A ^ (p - 1 - k) * C ^ j * (D + B) ^ (k - j) by
          refine Finset.sum_congr rfl fun _ _ => by ring]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hmult, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ k - j := by have := Finset.mem_range.mp hl; omega
    have hcoeff := choose_triple_div_fact p k j l hk' hj' hl'
    have hsign := sign_afsn3 k j l hj' hl'
    dsimp only [termRHS]
    have hBpow : B ^ (k - j - l) = (-1 : ℝ) ^ (k - j - l) * Real.log |v| ^ (k - j - l) := by
      dsimp only [B]; rw [neg_eq_neg_one_mul, mul_pow]
    have hCpow : C * C ^ j = (-1 : ℝ) ^ (j + 1) * (m : ℝ) ^ (j + 1) * (-Real.log (1 - v * s)) ^ (j + 1) := by
      dsimp only [C]; rw [← pow_succ', mul_pow, show Real.log (1 - v * s) = -(-Real.log (1 - v * s)) by ring,
        neg_eq_neg_one_mul, mul_pow]; ring
    have hjfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hmain : (m : ℝ) * Real.log (1 - v * s) *
        (((p - 1).choose k : ℝ) * (k.choose j : ℝ) * ((k - j).choose l : ℝ) *
          A ^ (p - 1 - k) * B ^ (k - j - l) * C ^ j * D ^ l) / ((p - 1).factorial : ℝ) =
        (((p - 1).choose k : ℝ) * (k.choose j : ℝ) * ((k - j).choose l : ℝ) / ((p - 1).factorial : ℝ)) *
          (A ^ (p - 1 - k) * B ^ (k - j - l) * (C * C ^ j) * D ^ l) := by dsimp only [C]; ring
    rw [hmain, hcoeff, hBpow, hCpow]
    have hts := hts_pos s (Set.Ioo_subset_Icc_self hs)
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := by positivity
    have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    have hmul_s : (-1 : ℝ) ^ (k - j - l) * (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ (l + k)) := by
      rw [mul_comm, hsign]
    have h1 : 1 / (((p - 1 - k).factorial : ℝ) * (j.factorial : ℝ) * ((k - j - l).factorial : ℝ) * (l.factorial : ℝ)) =
        (1 / (((p - 1 - k).factorial : ℝ) * ((k - j - l).factorial : ℝ))) *
          (((j : ℝ) + 1) / ((j + 1).factorial : ℝ)) * (1 / (l.factorial : ℝ)) := by
      rw [hjfac]; field_simp [hj1_ne, hfac_ne]
    rw [h1]
    have hprod_eq : ((-1 : ℝ) ^ (k - j - l) * (-1 : ℝ) ^ (j + 1)) * (m : ℝ) ^ (j + 1) =
        -((-1 : ℝ) ^ (l + k) * (m : ℝ) ^ (j + 1)) := by rw [hmul_s]; ring
    dsimp only [A, D]
    calc (1 / (((p - 1 - k).factorial : ℝ) * ((k - j - l).factorial : ℝ))) *
            (((j : ℝ) + 1) / ((j + 1).factorial : ℝ)) * (1 / (l.factorial : ℝ)) *
            (Real.log |x| ^ (p - 1 - k) * ((-1 : ℝ) ^ (k - j - l) * Real.log |v| ^ (k - j - l)) *
              ((-1 : ℝ) ^ (j + 1) * (m : ℝ) ^ (j + 1) * (-Real.log (1 - v * s)) ^ (j + 1)) * (-Real.log s) ^ l) *
            (1 / s + (m : ℝ) * v / (1 - v * s))
        = (((-1 : ℝ) ^ (k - j - l) * (-1 : ℝ) ^ (j + 1)) * (m : ℝ) ^ (j + 1)) *
            ((j : ℝ) + 1) / (((p - 1 - k).factorial : ℝ) * ((k - j - l).factorial : ℝ)) *
            Real.log |x| ^ (p - 1 - k) * Real.log |v| ^ (k - j - l) *
            ((-Real.log (1 - v * s)) ^ (j + 1) / ((j + 1).factorial : ℝ) * ((-Real.log s) ^ l / (l.factorial : ℝ)) / s +
              (m : ℝ) * ((-Real.log (1 - v * s)) ^ (j + 1) / (((j + 1).factorial : ℝ) * (1 - v * s)) *
                v * ((-Real.log s) ^ l / (l.factorial : ℝ)))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = -((-1 : ℝ) ^ (l + k) * ((j : ℝ) + 1) * (m : ℝ) ^ (j + 1) /
            (((p - 1 - k).factorial : ℝ) * ((k - j - l).factorial : ℝ))) *
            Real.log |x| ^ (p - 1 - k) * Real.log |v| ^ (k - j - l) *
            ((-Real.log (1 - v * s)) ^ (j + 1) / ((j + 1).factorial : ℝ) * ((-Real.log s) ^ l / (l.factorial : ℝ)) / s +
              (m : ℝ) * ((-Real.log (1 - v * s)) ^ (j + 1) / (((j + 1).factorial : ℝ) * (1 - v * s)) *
                v * ((-Real.log s) ^ l / (l.factorial : ℝ)))) := by
          rw [hprod_eq]; ring
  -- Step 4: Integrate term-by-term using `integral_mpoly_term1` and `integral_mpoly_term2`
  have hterm_int : ∀ k j l, IntegrableOn (termRHS k j l) (Set.Ioo (0 : ℝ) 1) := fun k j l =>
    ((integral_mpoly_term1 j l v hvu).1.add ((integral_mpoly_term2 j l v hvu).1.const_mul (m : ℝ))).const_mul _
  have hterm_val : ∀ k j l, (∫ s in Set.Ioo (0 : ℝ) 1, termRHS k j l s) =
      -((-1 : ℝ) ^ (l + k) * ((j : ℝ) + 1) * (m : ℝ) ^ (j + 1) /
        (((p - 1 - k).factorial : ℝ) * ((k - j - l).factorial : ℝ))) *
      Real.log |x| ^ (p - 1 - k) * Real.log |v| ^ (k - j - l) *
      (mpolyLogOnes (l + 2) j v + (m : ℝ) * mpolyLogOnes (l + 1) (j + 1) v) := fun k j l => by
    dsimp only [termRHS]
    rw [integral_const_mul, integral_add (integral_mpoly_term1 j l v hvu).1
      ((integral_mpoly_term2 j l v hvu).1.const_mul (m : ℝ)),
      integral_const_mul, (integral_mpoly_term1 j l v hvu).2, (integral_mpoly_term2 j l v hvu).2]
  have hfinal_eq : (∑' n : ℕ, ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1)) =
      afsn3RHS m p x u := by
    rw [hsum_eq_int, hcov, setIntegral_congr_fun measurableSet_Ioo hpt_rhs]
    rw [integral_finsetSum _ (fun k _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hterm_int k j l)]
    unfold afsn3RHS
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun l _ => hterm_int k j l),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun l _ => hterm_int k j l), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hterm_val k j l]; dsimp only [v]; ring
  exact hfinal_eq ▸ hsum_Ft_real.hasSum

lemma cor44_from_afsn3 (m : ℕ) (x u : ℝ) (hvu : |1 - u| < 1) :
    afsn3RHS m 1 x u = -(m : ℝ) * mpolyLogOnes 2 0 (1 - u) - (m : ℝ) ^ 2 / 2 * Real.log u ^ 2 := by
  unfold afsn3RHS
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.sub_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, pow_zero, pow_one]
  have hli11 : mpolyLogOnes 1 1 (1 - u) = Real.log u ^ 2 / 2 := by
    rw [mpolyLogOnes_one_eq_log_pow 1 (1 - u) hvu]
    rw [show 1 - (1 - u) = u by ring]; norm_num [Nat.factorial]
  rw [hli11]; ring

lemma part3_thm_AFSN3 (m : ℕ) (hm : 2 ≤ m) (x : ℝ)
    (hx : |x| ≤ fcRadius m) (hnot : ¬ (m = 2 ∧ x = -(1 / 4 : ℝ))) :
    ∃! u : ℝ, IsFussCatalanRoot m (-x) u ∧
      HasSum (fun n : ℕ => ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1))
        ((m : ℝ) * Real.log u) ∧
      (∀ p : ℕ, 1 ≤ p →
        HasSum (fun n : ℕ =>
          ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1))
          (afsn3RHS m p x u)) ∧
      HasSum (fun n : ℕ =>
        ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
        (-(m : ℝ) * mpolyLogOnes 2 0 (1 - u) - (m : ℝ) ^ 2 / 2 * Real.log u ^ 2) := by
  set u := fcGF m 1 (-x)
  have hroot : IsFussCatalanRoot m (-x) u := fcGF_isFussCatalanRoot m hm (-x) (by rwa [abs_neg])
  have hlog : HasSum (fun n : ℕ => ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1))
      ((m : ℝ) * Real.log u) := hasSum_fc_log m hm (-x) (by rwa [abs_neg])
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hvu : |1 - u| < 1 := by
    rw [abs_lt]; constructor
    · by_cases hm2 : m = 2
      · subst hm2
        have hle2 : u ≤ 2 := by have := hroot.2.1; norm_num at this; exact this
        rcases eq_or_lt_of_le hle2 with he | hlt
        · exfalso
          have h := hroot.2.2; rw [he] at h; norm_num at h
          exact hnot ⟨rfl, by linarith⟩
        · linarith
      · have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
        have hle : (m : ℝ) / ((m : ℝ) - 1) < 2 := by rw [div_lt_iff₀ hm1]; linarith
        linarith [hroot.2.1]
    · linarith [hroot.1]
  have hafsn : ∀ p : ℕ, 1 ≤ p →
      HasSum (fun n : ℕ =>
        ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1))
        (afsn3RHS m p x u) := by
    intro p hp
    by_cases hx0 : x = 0
    · subst hx0
      have hu1 : u = 1 :=
        isFussCatalanRoot_unique m hm 0 u 1 (by simpa using hroot)
          ⟨by norm_num, by rw [one_le_div hm1]; linarith, by norm_num⟩
      rw [hu1, afsn3_rhs_zero]; simp only [neg_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div]
      exact hasSum_zero
    · refine afsn3_change_of_vars m p (by omega) hp x u hx0 (by linarith [hroot.1]) hvu
        (by linarith [hroot.2.2]) ?_ ?_ ?_
      · intro s hs
        by_cases hv_nn : 0 ≤ 1 - u
        · have hterm : 0 ≤ ((m : ℝ) - 1) * (1 - u) * s := mul_nonneg (mul_nonneg hm1.le hv_nn) hs.1.le
          linarith
        · have hu_le := hroot.2.1
          have h1 : 1 - ((m : ℝ) - 1) * (u - 1) = (m : ℝ) - ((m : ℝ) - 1) * u := by ring
          have h2 : 0 ≤ (m : ℝ) - ((m : ℝ) - 1) * u := by linarith [(le_div_iff₀ hm1).mp hu_le]
          have hcomb : 1 + ((m : ℝ) - 1) * (1 - u) * s = (1 - s) + s * ((m : ℝ) - ((m : ℝ) - 1) * u) := by ring
          rw [hcomb]; nlinarith [hs.1, hs.2, h2]
      · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
          summable_rpow_neg_three_halves
        have hpow := pow_le_pow_left₀ (abs_nonneg x) hx (n + 1)
        have hcb := fc_choose_mul_radius_le_rpow m (n + 1) hm
        have hle_pos : (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
        have hd_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (p + 1) := by
          conv_lhs => rw [← pow_one ((n : ℝ) + 1)]
          exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
        calc ((m * (n + 1)).choose (n + 1) : ℝ) * |x| ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1)
            ≤ ((m * (n + 1)).choose (n + 1) : ℝ) * fcRadius m ^ (n + 1) / ((n : ℝ) + 1) :=
              div_le_div₀ (by have := fcRadius_pos m hm; positivity)
                (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)) (by positivity) hd_ge
          _ ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) := by gcongr
          _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) := by gcongr
          _ = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; norm_num
      · intro s hs
        set t_s : ℝ := 1 - (1 - u) * s
        have hts_between : (1 / 2 : ℝ) < t_s ∧ t_s ≤ (m : ℝ) / ((m : ℝ) - 1) := by
          dsimp only [t_s]
          constructor
          · nlinarith [hs.1, hs.2, hroot.1]
          · have h1 : (1 : ℝ) ≤ (m : ℝ) / ((m : ℝ) - 1) := by rw [one_le_div hm1]; linarith
            nlinarith [hs.1, hs.2, hroot.2.1]
        have hts_pos : 0 < t_s := by linarith [hts_between.1]
        have hnegxy : -x * (s * (u / t_s) ^ m) = (t_s - 1) / t_s ^ m := by
          have hxm : -x * u ^ m = u - 1 := by linarith [hroot.2.2]
          have : -x * (s * (u / t_s) ^ m) = ((-x * u ^ m) * s) / t_s ^ m := by rw [div_pow]; ring
          rw [this, hxm]; dsimp only [t_s]; ring
        have habs_xy : |-x * (s * (u / t_s) ^ m)| ≤ fcRadius m := by
          rw [hnegxy]
          have hmono := fcPhi_strictMonoOn m hm
          have h1mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) ((m : ℝ) / ((m : ℝ) - 1)) :=
            ⟨by norm_num, by rw [one_le_div hm1]; linarith⟩
          have humem : u ∈ Set.Ioc (0 : ℝ) ((m : ℝ) / ((m : ℝ) - 1)) :=
            ⟨by linarith [hroot.1], hroot.2.1⟩
          have htmem : t_s ∈ Set.Ioc (0 : ℝ) ((m : ℝ) / ((m : ℝ) - 1)) :=
            ⟨hts_pos, hts_between.2⟩
          have hphi_u : (u - 1) / u ^ m = -x :=
            (isFussCatalanRoot_iff_phi m (-x) u).mp hroot |>.2.2
          have hphi_1 : ((1 : ℝ) - 1) / (1 : ℝ) ^ m = 0 := by simp
          rcases le_or_gt u 1 with hle1 | hgt1
          · have h1 : (u - 1) / u ^ m ≤ (t_s - 1) / t_s ^ m :=
              hmono.monotoneOn humem htmem (by dsimp only [t_s]; nlinarith [hs.2])
            have h2 : (t_s - 1) / t_s ^ m ≤ ((1 : ℝ) - 1) / (1 : ℝ) ^ m :=
              hmono.monotoneOn htmem h1mem (by dsimp only [t_s]; nlinarith [hs.1])
            rw [hphi_u] at h1; rw [hphi_1] at h2
            rw [abs_le]; constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
          · have h1 : ((1 : ℝ) - 1) / (1 : ℝ) ^ m ≤ (t_s - 1) / t_s ^ m :=
              hmono.monotoneOn h1mem htmem (by dsimp only [t_s]; nlinarith [hs.1])
            have h2 : (t_s - 1) / t_s ^ m ≤ (u - 1) / u ^ m :=
              hmono.monotoneOn htmem humem (by dsimp only [t_s]; nlinarith [hs.2])
            rw [hphi_u] at h2; rw [hphi_1] at h1
            rw [abs_le]; constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
        have ht_root : IsFussCatalanRoot m (-x * (s * (u / t_s) ^ m)) t_s :=
          (isFussCatalanRoot_iff_phi _ _ _).mpr ⟨hts_between.1, hts_between.2, hnegxy.symm⟩
        have hGeq : fcGF m 1 (-x * (s * (u / t_s) ^ m)) = t_s :=
          isFussCatalanRoot_unique m hm _ _ _ (fcGF_isFussCatalanRoot m hm _ habs_xy) ht_root
        have hlog_t := hasSum_fc_log m hm (-x * (s * (u / t_s) ^ m)) habs_xy
        rwa [hGeq] at hlog_t
  have hcor44 : HasSum (fun n : ℕ =>
      ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (-(m : ℝ) * mpolyLogOnes 2 0 (1 - u) - (m : ℝ) ^ 2 / 2 * Real.log u ^ 2) := by
    have h1 := hafsn 1 le_rfl
    rw [cor44_from_afsn3 m x u hvu] at h1
    exact h1
  refine ⟨u, ⟨hroot, hlog, hafsn, hcor44⟩, fun u' hu' =>
    isFussCatalanRoot_unique m hm (-x) u' u hu'.1 hroot⟩

lemma part3_m1 (x : ℝ) (hxm : -(1 / 2 : ℝ) < x) (hxp : x < 1) :
    (∀ p : ℕ, 1 ≤ p →
      HasSum (fun n : ℕ => (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1))
        (afsn3RHS 1 p x (1 + x)⁻¹)) ∧
    2 * mpolyLogOnes 2 0 (-x) + 2 * mpolyLogOnes 2 0 (x / (1 + x)) +
      Real.log (1 + x) ^ 2 = 0 := by
  have h1x : 0 < 1 + x := by linarith
  have hvu_eq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
  have hvu : |1 - (1 + x)⁻¹| < 1 := by
    rw [hvu_eq, abs_lt]; constructor
    · rw [lt_div_iff₀ h1x]; linarith
    · rw [div_lt_iff₀ h1x]; linarith
  have hafsn : ∀ p : ℕ, 1 ≤ p →
      HasSum (fun n : ℕ => (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1))
        (afsn3RHS 1 p x (1 + x)⁻¹) := by
    intro p hp
    by_cases hx0 : x = 0
    · subst hx0; simp only [add_zero, inv_one, afsn3_rhs_zero, neg_zero, zero_pow (Nat.succ_ne_zero _), zero_div]
      exact hasSum_zero
    · have h := afsn3_change_of_vars 1 p le_rfl hp x (1 + x)⁻¹ hx0 (inv_pos.mpr h1x) hvu
        (by field_simp [h1x.ne']; ring)
        (fun _ _ => by norm_num)
        (by
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
            ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2)))
          simp only [one_mul, Nat.choose_self, Nat.cast_one]
          have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          calc |x| ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1)
              ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
                refine div_le_div₀ zero_le_one (pow_le_one₀ (abs_nonneg x) hx1) (by positivity) ?_
                exact pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]) (by omega)
            _ = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; rfl)
        (fun s hs => by
          set v : ℝ := x / (1 + x)
          have hts_pos : 0 < 1 - v * s := by
            have : |v * s| < 1 := by
              rw [abs_mul, abs_of_pos hs.1]
              exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hs.2.le) (by rwa [← hvu_eq])
            linarith [(abs_lt.mp this).2]
          have harg : -x * (s * ((1 + x)⁻¹ / (1 - (1 - (1 + x)⁻¹) * s)) ^ 1) =
              -(v * s) / (1 - v * s) := by
            rw [hvu_eq, pow_one]; dsimp only [v]; field_simp [h1x.ne', hts_pos.ne']
          have harg_lt : |-(v * s) / (1 - v * s)| < 1 := by
            rw [abs_div, abs_neg, abs_of_pos hts_pos, div_lt_one hts_pos]
            rcases le_or_gt 0 x with hx_nn | hx_neg
            · have hv_lt : v < 1 / 2 := by dsimp only [v]; rw [div_lt_div_iff₀ h1x (by norm_num)]; linarith
              have hv_nn : 0 ≤ v := div_nonneg hx_nn h1x.le
              rw [abs_of_nonneg (mul_nonneg hv_nn hs.1.le)]
              nlinarith [hs.2]
            · have hv_neg : v < 0 := div_neg_of_neg_of_pos hx_neg h1x
              rw [abs_of_neg (mul_neg_of_neg_of_pos hv_neg hs.1)]
              linarith
          have hlog := Real.hasSum_pow_div_log_of_abs_lt_one harg_lt
          have hrhs : -Real.log (1 - -(v * s) / (1 - v * s)) = Real.log (1 - v * s) := by
            have h1 : 1 - -(v * s) / (1 - v * s) = (1 - v * s)⁻¹ := by field_simp [hts_pos.ne']; ring
            rw [h1, Real.log_inv, neg_neg]
          rw [hrhs] at hlog
          have hlog' : HasSum (fun n : ℕ =>
              ((1 * (n + 1)).choose (n + 1) : ℝ) *
                (-x * (s * ((1 + x)⁻¹ / (1 - (1 - (1 + x)⁻¹) * s)) ^ 1)) ^ (n + 1) / ((n : ℝ) + 1))
              (Real.log (1 - v * s)) :=
            hlog.congr_fun fun n => by
              rw [harg, one_mul, Nat.choose_self, Nat.cast_one, one_mul]
          rw [hvu_eq] at hlog'
          simpa only [Nat.cast_one, one_mul, hvu_eq] using hlog')
      simpa only [one_mul, Nat.choose_self, Nat.cast_one] using h
  refine ⟨hafsn, ?_⟩
  have h1 := hafsn 1 le_rfl
  rw [cor44_from_afsn3 1 x (1 + x)⁻¹ hvu, hvu_eq, Real.log_inv] at h1
  have hli : mpolyLogOnes 2 0 (-x) = ∑' n : ℕ, (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    unfold mpolyLogOnes; simp [zetaPrefixOnes]
  rw [hli, h1.tsum_eq]
  norm_num; ring

lemma part5_cor45 (x : ℝ) (hxm : -1 < x) (hxp : x ≤ 1) :
    let w := (Real.sqrt (1 + x) - 1) / (Real.sqrt (1 + x) + 1)
    let u := 2 / (1 + Real.sqrt (1 + x))
    (∀ p : ℕ, 1 ≤ p →
      HasSum (fun n : ℕ =>
        ((n + 1).centralBinom : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) ^ (p + 1) * 4 ^ (n + 1)))
        (afsn3RHS 2 p (x / 4) u)) ∧
    HasSum (fun n : ℕ =>
      ((n + 1).centralBinom : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) ^ 3 * 4 ^ (n + 1)))
      (2 * Real.log (4 / |x| * |w|) * (mpolyLogOnes 2 0 w + Real.log u ^ 2) -
        2 * mpolyLogOnes 3 0 w + 4 * mpolyLogOnes 2 1 w - 8 / 3 * Real.log u ^ 3) := by
  set s := Real.sqrt (1 + x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s * s = 1 + x := Real.mul_self_sqrt (by linarith)
  have hs_le : s ≤ 2 := by nlinarith
  set w := (s - 1) / (s + 1)
  set u := 2 / (1 + s)
  have hu_root : IsFussCatalanRoot 2 (-(x / 4)) u := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [u]; rw [lt_div_iff₀ (by positivity)]; linarith
    · dsimp only [u]; push_cast; rw [show (2 : ℝ) / ((2 : ℝ) - 1) = 2 by norm_num, div_le_iff₀ (by positivity)]; linarith
    · dsimp only [u]; field_simp [(show 1 + s ≠ 0 by positivity)]; nlinarith [hs_sq]
  have h1u : 1 - u = w := by dsimp only [u, w]; field_simp [(show 1 + s ≠ 0 by positivity)]; ring
  have hw_lt : |w| < 1 := by
    dsimp only [w]; rw [abs_lt]; constructor
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
  have hrad : |x / 4| ≤ fcRadius 2 := by
    unfold fcRadius; norm_num; rw [abs_le]; constructor <;> linarith
  have hnot : ¬ ((2 : ℕ) = 2 ∧ x / 4 = -(1 / 4 : ℝ)) := fun h => by linarith [h.2]
  obtain ⟨u', ⟨hu'_root, _, hu'_afsn, _⟩, _⟩ := part3_thm_AFSN3 2 le_rfl (x / 4) hrad hnot
  have hgen : ∀ p : ℕ, 1 ≤ p →
      HasSum (fun n : ℕ =>
        ((n + 1).centralBinom : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) ^ (p + 1) * 4 ^ (n + 1)))
        (afsn3RHS 2 p (x / 4) u) := by
    have heq : u' = u := isFussCatalanRoot_unique 2 le_rfl (-(x / 4)) u' u hu'_root hu_root
    intro p hp
    refine (heq ▸ hu'_afsn p hp).congr_fun fun n => ?_
    rw [Nat.centralBinom_eq_two_mul_choose]
    rw [show -(x / 4) = (-x) / 4 by ring, div_pow, pow_succ (4 : ℝ) n]
    field_simp [(show (n : ℝ) + 1 ≠ 0 by positivity)]
  refine ⟨hgen, ?_⟩
  have h2 := hgen 2 (by omega)
  have hli11 : mpolyLogOnes 1 1 w = Real.log u ^ 2 / 2 := by
    rw [mpolyLogOnes_one_eq_log_pow 1 w hw_lt, show 1 - w = u by linarith]; norm_num [Nat.factorial]
  have hli12 : mpolyLogOnes 1 2 w = -(Real.log u ^ 3) / 6 := by
    rw [mpolyLogOnes_one_eq_log_pow 2 w hw_lt, show 1 - w = u by linarith]; norm_num [Nat.factorial]; ring
  have hval : afsn3RHS 2 2 (x / 4) u =
      2 * Real.log (4 / |x| * |w|) * (mpolyLogOnes 2 0 w + Real.log u ^ 2) -
        2 * mpolyLogOnes 3 0 w + 4 * mpolyLogOnes 2 1 w - 8 / 3 * Real.log u ^ 3 := by
    unfold afsn3RHS
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [Finset.sum_range_one, Finset.sum_range_one]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [Finset.sum_range_one]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
      zero_add, pow_zero, pow_one, mul_one, one_mul, div_one, h1u, hli11, hli12]
    norm_num
    by_cases hx0 : x = 0
    · subst hx0
      have hw0 : w = 0 := by dsimp only [w, s]; norm_num
      have hu1 : u = 1 := by dsimp only [u, s]; norm_num
      have hz : ∀ k r, mpolyLogOnes k r 0 = 0 := fun k r => by
        unfold mpolyLogOnes; simp [zero_pow (Nat.succ_ne_zero _)]
      simp [hw0, hu1, hz]
    · have hw0 : w ≠ 0 := by
        dsimp only [w]; apply div_ne_zero _ (by positivity)
        intro h; have hs1 : s = 1 := by linarith
        rw [hs1] at hs_sq; exact hx0 (by linarith)
      have hlog_comb : Real.log (x / 4) - Real.log w = -Real.log (4 / |x| * |w|) := by
        have hpos1 : 0 < |x| := abs_pos.mpr hx0
        have hpos2 : 0 < |w| := abs_pos.mpr hw0
        rw [← Real.log_abs (x / 4), ← Real.log_abs w, abs_div, show |(4 : ℝ)| = 4 by norm_num,
          ← Real.log_div (by positivity) hpos2.ne', ← Real.log_inv]
        congr 1; field_simp [hpos1.ne', hpos2.ne']
      calc 8 * (mpolyLogOnes 2 1 w + 2 * (-(Real.log u ^ 3) / 6)) +
              (-(2 * (mpolyLogOnes 3 0 w + 2 * mpolyLogOnes 2 1 w)) +
                2 * Real.log w * (mpolyLogOnes 2 0 w + 2 * (Real.log u ^ 2 / 2))) +
              -(2 * Real.log (x / 4) * (mpolyLogOnes 2 0 w + 2 * (Real.log u ^ 2 / 2)))
          = -2 * (Real.log (x / 4) - Real.log w) * (mpolyLogOnes 2 0 w + Real.log u ^ 2) -
              2 * mpolyLogOnes 3 0 w + 4 * mpolyLogOnes 2 1 w - 8 / 3 * Real.log u ^ 3 := by ring
        _ = 2 * Real.log (4 / |x| * |w|) * (mpolyLogOnes 2 0 w + Real.log u ^ 2) -
              2 * mpolyLogOnes 3 0 w + 4 * mpolyLogOnes 2 1 w - 8 / 3 * Real.log u ^ 3 := by
            rw [hlog_comb]; ring
  exact hval ▸ h2

lemma part5_cor45_p1_Icc (x : ℝ) (hxm : -1 ≤ x) (hxp : x ≤ 1) :
    HasSum (fun n : ℕ =>
      ((n + 1).centralBinom : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * 4 ^ (n + 1)))
      (-2 * mpolyLogOnes 2 0 ((Real.sqrt (1 + x) - 1) / (Real.sqrt (1 + x) + 1)) -
        2 * Real.log (2 / (1 + Real.sqrt (1 + x))) ^ 2) := by
  let c : ℕ → ℝ := fun n => ((n + 1).centralBinom : ℝ) / (((n : ℝ) + 1) ^ 2 * 4 ^ (n + 1))
  have hcsum : Summable c := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) summable_rpow_neg_three_halves
    have hcb := centralBinom_div_four_pow_le_rpow (n + 1)
    have hle : (((n + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)
    have hd : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc ((n + 1).centralBinom : ℝ) / (((n : ℝ) + 1) ^ 2 * 4 ^ (n + 1))
        = (((n + 1).centralBinom : ℝ) / 4 ^ (n + 1)) / ((n : ℝ) + 1) ^ 2 := by
          rw [div_div, mul_comm]
      _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((n : ℝ) + 1) :=
          div_le_div₀ (by positivity) (hcb.trans hle) (by positivity) hd
      _ = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; norm_num
  have hsum_x : Summable (fun n : ℕ => c n * (-x) ^ (n + 1)) :=
    Summable.of_norm_bounded hcsum fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_neg]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨hxm, hxp⟩))
  let L : ℝ → ℝ := fun y => ∑' n : ℕ, c n * (-y) ^ (n + 1)
  let R : ℝ → ℝ := fun y => -2 * mpolyLogOnes 2 0 ((Real.sqrt (1 + y) - 1) / (Real.sqrt (1 + y) + 1)) -
    2 * Real.log (2 / (1 + Real.sqrt (1 + y))) ^ 2
  have hEq_Ioc : ∀ y ∈ Set.Ioc (-1 : ℝ) 1, L y = R y := fun y hy => by
    have h1 := (part5_cor45 y hy.1 hy.2).1 1 le_rfl
    set s := Real.sqrt (1 + y)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [hy.1])
    have hs_le : s ≤ 2 := by nlinarith [Real.mul_self_sqrt (by linarith [hy.1] : 0 ≤ 1 + y), hy.2]
    have hvu : |1 - 2 / (1 + s)| < 1 := by
      have : 1 - 2 / (1 + s) = (s - 1) / (s + 1) := by field_simp [(show 1 + s ≠ 0 by positivity)]; ring
      rw [this, abs_lt]; constructor
      · rw [lt_div_iff₀ (by positivity)]; linarith
      · rw [div_lt_iff₀ (by positivity)]; linarith
    rw [cor44_from_afsn3 2 (y / 4) (2 / (1 + s)) hvu] at h1
    have hsub : 1 - 2 / (1 + s) = (s - 1) / (s + 1) := by field_simp [(show 1 + s ≠ 0 by positivity)]; ring
    rw [hsub] at h1
    have heq : (fun n : ℕ => ((n + 1).centralBinom : ℝ) * (-y) ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * 4 ^ (n + 1))) =
        fun n : ℕ => c n * (-y) ^ (n + 1) := by ext n; dsimp only [c]; ring
    rw [heq] at h1
    simpa [L, R, s] using h1.tsum_eq.trans (by norm_num; ring)
  have hEq : L x = R x := by
    rcases eq_or_lt_of_le hxm with rfl | hgt
    · have hLc : ContinuousOn L (Set.Icc (-1 : ℝ) 1) := by
        refine continuousOn_tsum (u := c) (fun n => by fun_prop) hcsum fun n y hy => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_neg]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg y) (abs_le.mpr hy))
      have hwc : ContinuousOn (fun y : ℝ => (Real.sqrt (1 + y) - 1) / (Real.sqrt (1 + y) + 1)) (Set.Icc (-1 : ℝ) 1) :=
        (by fun_prop : ContinuousOn _ _).div (by fun_prop) fun y _ => by linarith [Real.sqrt_nonneg (1 + y)]
      have hwmaps : Set.MapsTo (fun y : ℝ => (Real.sqrt (1 + y) - 1) / (Real.sqrt (1 + y) + 1))
          (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) := fun y hy => by
        have hs0 : 0 ≤ Real.sqrt (1 + y) := Real.sqrt_nonneg _
        constructor
        · rw [le_div_iff₀ (by linarith)]; linarith
        · rw [div_le_iff₀ (by linarith)]; linarith
      have hRc : ContinuousOn R (Set.Icc (-1 : ℝ) 1) := by
        refine (continuousOn_const.mul ((continuousOn_mpolyLogOnes_of_two_le 2 0 le_rfl).comp hwc hwmaps)).sub ?_
        refine continuousOn_const.mul (ContinuousOn.pow (ContinuousOn.log ?_ ?_) 2)
        · exact continuousOn_const.div (by fun_prop) fun y _ => by linarith [Real.sqrt_nonneg (1 + y)]
        · intro y _; have := Real.sqrt_nonneg (1 + y); positivity
      have hLlim := ((hLc (-1) (by norm_num)).tendsto.mono_left
        (nhdsWithin_mono (-1) fun y hy => ⟨(Set.mem_Ioc.mp hy).1.le, (Set.mem_Ioc.mp hy).2⟩))
      have hRlim := ((hRc (-1) (by norm_num)).tendsto.mono_left
        (nhdsWithin_mono (-1) fun y hy => ⟨(Set.mem_Ioc.mp hy).1.le, (Set.mem_Ioc.mp hy).2⟩))
      have hcongr : L =ᶠ[𝓝[Set.Ioc (-1 : ℝ) 1] (-1)] R :=
        Filter.eventually_of_mem self_mem_nhdsWithin hEq_Ioc
      have : (𝓝[Set.Ioc (-1 : ℝ) 1] (-1)).NeBot :=
        (nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (-1 : ℝ) < 1)) ▸ nhdsGT_neBot (-1)
      exact tendsto_nhds_unique (hLlim.congr' hcongr) hRlim
    · exact hEq_Ioc x ⟨hgt, hxp⟩
  have hsum_eq : (fun n : ℕ => ((n + 1).centralBinom : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * 4 ^ (n + 1))) =
      fun n : ℕ => c n * (-x) ^ (n + 1) := by ext n; dsimp only [c]; ring
  rw [hsum_eq]
  change HasSum (fun n : ℕ => c n * (-x) ^ (n + 1)) (R x)
  rw [← hEq]; exact hsum_x.hasSum

lemma part5_li2_half : mpolyLogOnes 2 0 (1 / 2) = Real.pi ^ 2 / 12 - Real.log 2 ^ 2 / 2 := by
  have hcont := continuousOn_mpolyLogOnes_of_two_le 2 0 le_rfl
  have hL : Tendsto (fun x : ℝ => 2 * mpolyLogOnes 2 0 (-x) + 2 * mpolyLogOnes 2 0 (x / (1 + x)) +
      Real.log (1 + x) ^ 2) (𝓝[<] 1)
      (𝓝 (2 * mpolyLogOnes 2 0 (-1) + 2 * mpolyLogOnes 2 0 (1 / 2) + Real.log 2 ^ 2)) := by
    have h1 : Tendsto (fun x : ℝ => mpolyLogOnes 2 0 (-x)) (𝓝[<] 1) (𝓝 (mpolyLogOnes 2 0 (-1))) := by
      refine (hcont (-1) (by norm_num)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using tendsto_id.neg.mono_left nhdsWithin_le_nhds) ?_)
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
      constructor <;> linarith [hx.1, hx.2]
    have h2 : Tendsto (fun x : ℝ => mpolyLogOnes 2 0 (x / (1 + x))) (𝓝[<] 1) (𝓝 (mpolyLogOnes 2 0 (1 / 2))) := by
      have hdiv : Tendsto (fun x : ℝ => x / (1 + x)) (𝓝[<] 1) (𝓝 ((1 : ℝ) / 2)) :=
        ((tendsto_id.div (tendsto_id.const_add 1) (by norm_num)).mono_left nhdsWithin_le_nhds).trans
          (by norm_num)
      refine (hcont (1 / 2) (by norm_num)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv ?_)
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
      constructor
      · exact le_trans (by norm_num) (div_nonneg hx.1.le (by linarith [hx.1]))
      · rw [div_le_one (by linarith [hx.1])]; linarith
    have h3 : Tendsto (fun x : ℝ => Real.log (1 + x) ^ 2) (𝓝[<] 1) (𝓝 (Real.log 2 ^ 2)) := by
      have := ((tendsto_id.const_add 1).log (by norm_num : (1 : ℝ) + 1 ≠ 0)).pow 2
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using this.mono_left nhdsWithin_le_nhds
    exact ((h1.const_mul 2).add (h2.const_mul 2)).add h3
  have hzero : (fun x : ℝ => 2 * mpolyLogOnes 2 0 (-x) + 2 * mpolyLogOnes 2 0 (x / (1 + x)) +
      Real.log (1 + x) ^ 2) =ᶠ[𝓝[<] 1] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact (part3_m1 x (by linarith [hx.1]) hx.2).2
  have hlanden1 : 2 * mpolyLogOnes 2 0 (-1) + 2 * mpolyLogOnes 2 0 (1 / 2) + Real.log 2 ^ 2 = 0 :=
    tendsto_nhds_unique (hL.congr' hzero) tendsto_const_nhds
  have hli_neg1 : mpolyLogOnes 2 0 (-1) = -(Real.pi ^ 2 / 12) := by
    have hzeta : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
      have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
      exact h.congr_fun fun n => by push_cast; rfl
    have heven : HasSum (fun k : ℕ => 1 / ((2 * (k : ℝ) + 2) ^ 2)) (Real.pi ^ 2 / 24) := by
      have h := hzeta.mul_left (1 / 4 : ℝ)
      rw [show (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 by ring] at h
      exact h.congr_fun fun k => by
        rw [show 2 * (k : ℝ) + 2 = 2 * ((k : ℝ) + 1) by ring, mul_pow]; norm_num; ring
    have hsplit := heven.tsum_eq
    have hsum_li : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) :=
      by simpa [zetaPrefixOnes] using summable_mpolyLogOnes_of_two_le 2 0 le_rfl (-1) (by norm_num)
    have hsum_z : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := hzeta.summable
    have hadd : (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) +
        (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) = 2 * ∑' k : ℕ, 1 / (2 * (k : ℝ) + 2) ^ 2 := by
      rw [← hsum_li.tsum_add hsum_z]
      have hpair : ∀ n : ℕ, (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + 1) ^ 2 =
          if Even n then 0 else 2 / ((n : ℝ) + 1) ^ 2 := fun n => by
        by_cases he : Even n
        · rw [if_pos he]
          obtain ⟨k, rfl⟩ := he
          rw [pow_succ, show k + k = 2 * k by omega, pow_mul]; norm_num; ring
        · rw [if_neg he]
          obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num; ring
      have hsum_odd := hsum_li.add hsum_z
      have hmul_e : HasSum (fun k : ℕ => 2 / (2 * (k : ℝ) + 2) ^ 2)
          (2 * ∑' k : ℕ, 1 / (2 * (k : ℝ) + 2) ^ 2) := by
        have h := heven.mul_left 2
        rw [← heven.tsum_eq] at h
        exact h.congr_fun fun k => by ring
      let f_emb : ℕ ↪ ℕ := ⟨fun k => 2 * k + 1, fun a b h => by dsimp at h; omega⟩
      have hf_emb : ∀ k, f_emb k = 2 * k + 1 := fun _ => rfl
      have hcomp : HasSum (fun k : ℕ => ((-1 : ℝ) ^ (f_emb k + 1) / ((f_emb k : ℝ) + 1) ^ 2 +
          1 / ((f_emb k : ℝ) + 1) ^ 2)) (2 * ∑' k : ℕ, 1 / (2 * (k : ℝ) + 2) ^ 2) := by
        refine hmul_e.congr_fun fun k => ?_
        simp_rw [hf_emb]
        rw [hpair (2 * k + 1), if_neg (by intro ⟨m, hm⟩; omega)]
        push_cast; ring
      have hzero_out : ∀ n ∉ Set.range f_emb,
          (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + 1) ^ 2 = 0 := fun n hn => by
        rw [hpair n]
        by_cases he : Even n
        · exact if_pos he
        · exfalso; obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
          exact hn ⟨k, rfl⟩
      exact ((Function.Injective.hasSum_iff f_emb.injective hzero_out).mp hcomp).tsum_eq
    rw [hzeta.tsum_eq, heven.tsum_eq] at hadd
    unfold mpolyLogOnes; simp only [zetaPrefixOnes, one_mul]
    linarith
  linarith

end OMA.P_arxiv_2512_18121_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18121_c2.main :=
  ⟨OMA.P_arxiv_2512_18121_c2.part0_parent,
   OMA.P_arxiv_2512_18121_c2.part1_x_eq_one,
   OMA.P_arxiv_2512_18121_c2.part2_half,
   OMA.P_arxiv_2512_18121_c2.part2_one,
   OMA.P_arxiv_2512_18121_c2.part3_thm_AFSN3,
   OMA.P_arxiv_2512_18121_c2.part3_m1,
   OMA.P_arxiv_2512_18121_c2.part5_cor45,
   OMA.P_arxiv_2512_18121_c2.part5_cor45_p1_Icc,
   OMA.P_arxiv_2512_18121_c2.part5_li2_half⟩
