import OMAStatements.S_arxiv_2203_14950_c2
import Mathlib

namespace P2203_14950
open OMA.S_arxiv_2203_14950_c2 Complex intervalIntegral


/-! ### Upper bound: Hilbert's inequality through an integral -/

lemma kernel_int (m : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ((Real.pi - x : ℝ) : ℂ) * exp (I * m * x)
      = if m = 0 then 0 else 2 * Real.pi * I / m := by
  split_ifs with hm
  · subst hm
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((Real.pi * x - x ^ 2 / 2 : ℝ) : ℂ))
        (((Real.pi - x : ℝ) : ℂ) * exp (I * (0 : ℤ) * x)) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => Real.pi * x - x ^ 2 / 2) (Real.pi - x) x := by
        have := ((hasDerivAt_id x).const_mul Real.pi).sub (((hasDerivAt_id x).pow 2).div_const 2)
        refine this.congr_deriv ?_
        simp
      simpa using h1.ofReal_comp
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_cast
    ring
  · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((Real.pi - x : ℝ) : ℂ) * (exp (I * m * x) / (I * m))
          + exp (I * m * x) / (I * m) ^ 2) (((Real.pi - x : ℝ) : ℂ) * exp (I * m * x)) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => ((Real.pi - x : ℝ) : ℂ)) (-1) x := by
        have : HasDerivAt (fun x : ℝ => Real.pi - x) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub Real.pi
        simpa using this.ofReal_comp
      have h2 : HasDerivAt (fun x : ℝ => exp (I * m * x)) (exp (I * m * x) * (I * m)) x := by
        have : HasDerivAt (fun x : ℝ => I * m * (x : ℂ)) (I * m) x := by
          simpa using (ofRealCLM.hasDerivAt (x := x)).const_mul (I * m)
        exact this.cexp
      refine ((h1.mul (h2.div_const (I * m))).add (h2.div_const ((I * m) ^ 2))).congr_deriv ?_
      have hI : I * (m : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hm'
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have he : exp (I * m * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
    rw [he]
    have hI := I_ne_zero
    push_cast
    simp only [mul_zero, exp_zero]
    field_simp
    linear_combination (-2 * (Real.pi : ℂ) * I * m) * I_sq

lemma exp_int (m : ℤ) : ∫ x in (0 : ℝ)..(2 * Real.pi), exp (I * m * x)
      = if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [integral_exp_mul_complex (mul_ne_zero I_ne_zero hm')]
    have he : exp (I * m * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
    rw [he]; simp

lemma sq_expand {n : ℕ} (k : Fin n → ℤ) (w : Fin n → ℂ) (x : ℝ) :
    ((‖∑ r, w r * exp (I * k r * x)‖ ^ 2 : ℝ) : ℂ)
      = ∑ r, ∑ s, w r * starRingEnd ℂ (w s) * exp (I * (k r - k s : ℤ) * x) := by
  have h : ((‖∑ r, w r * exp (I * k r * x)‖ ^ 2 : ℝ) : ℂ)
      = (∑ r, w r * exp (I * k r * x)) * starRingEnd ℂ (∑ s, w s * exp (I * k s * x)) := by
    rw [mul_conj, normSq_eq_norm_sq]
  rw [h, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, ← exp_conj]
  have : exp (I * (k r - k s : ℤ) * x) = exp (I * k r * x) * exp (starRingEnd ℂ (I * k s * x)) := by
    rw [← exp_add]
    congr 1
    simp only [map_mul, conj_I, conj_ofReal, map_intCast]
    push_cast; ring
  rw [this]; ring

lemma upper {n : ℕ} (k : Fin n → ℤ) (hk : Function.Injective k) (w : Fin n → ℂ) :
    ‖∑ r, ∑ s, if r = s then 0 else w r * starRingEnd ℂ (w s) / ((k r - k s : ℤ) : ℂ)‖
      ≤ Real.pi * ∑ r, ‖w r‖ ^ 2 := by
  set F : ℝ → ℂ := fun x => ∑ r, w r * exp (I * k r * x) with hF
  have hFc : Continuous F := by fun_prop
  have hpi := Real.pi_pos
  have e1 : ∫ x in (0 : ℝ)..(2 * Real.pi), ((Real.pi - x : ℝ) : ℂ) * ((‖F x‖ ^ 2 : ℝ) : ℂ)
      = 2 * Real.pi * I * ∑ r, ∑ s, if r = s then 0 else w r * starRingEnd ℂ (w s) / ((k r - k s : ℤ) : ℂ) := by
    simp only [hF, sq_expand, Finset.mul_sum]
    rw [integral_finsetSum fun r _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum fun r _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : ∀ x : ℝ, ((Real.pi - x : ℝ) : ℂ) * (w r * starRingEnd ℂ (w s) * exp (I * (k r - k s : ℤ) * x))
        = w r * starRingEnd ℂ (w s) * (((Real.pi - x : ℝ) : ℂ) * exp (I * (k r - k s : ℤ) * x)) := fun x => by ring
    simp only [this]
    rw [integral_const_mul, kernel_int]
    by_cases hrs : r = s
    · simp [hrs]
    · have : k r - k s ≠ 0 := fun h => hrs (hk (sub_eq_zero.1 h))
      rw [if_neg this, if_neg hrs]; ring
  have e2 : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖F x‖ ^ 2 = 2 * Real.pi * ∑ r, ‖w r‖ ^ 2 := by
    have : ((∫ x in (0 : ℝ)..(2 * Real.pi), ‖F x‖ ^ 2 : ℝ) : ℂ)
        = ((2 * Real.pi * ∑ r, ‖w r‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp only [hF, sq_expand]
      rw [integral_finsetSum fun r _ => Continuous.intervalIntegrable (by fun_prop) _ _]
      rw [ofReal_mul, ofReal_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_finsetSum fun r _ => Continuous.intervalIntegrable (by fun_prop) _ _]
      rw [Finset.sum_eq_single r]
      · rw [integral_const_mul, exp_int, if_pos (sub_self _), mul_conj, normSq_eq_norm_sq]
        push_cast; ring
      · intro s _ hs
        have : k r - k s ≠ 0 := fun h => hs (hk (sub_eq_zero.1 h)).symm
        rw [integral_const_mul, exp_int, if_neg this, mul_zero]
      · simp
    exact_mod_cast this
  have e3 : ‖∫ x in (0 : ℝ)..(2 * Real.pi), ((Real.pi - x : ℝ) : ℂ) * ((‖F x‖ ^ 2 : ℝ) : ℂ)‖
      ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), Real.pi * ‖F x‖ ^ 2 := by
    refine norm_integral_le_of_norm_le (by positivity) ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine MeasureTheory.ae_of_all _ fun x hx => ?_
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ‖F x‖ ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  rw [e1, integral_const_mul, e2, norm_mul] at e3
  have h4 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos hpi]
  rw [h4] at e3
  have : 2 * Real.pi * ‖∑ r, ∑ s, if r = s then 0 else w r * starRingEnd ℂ (w s) / ((k r - k s : ℤ) : ℂ)‖
      ≤ 2 * Real.pi * (Real.pi * ∑ r, ‖w r‖ ^ 2) := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma upper' (n : ℕ) (a h : ℝ) (k : Fin n → ℤ) (hh : 0 < h) (hk : Function.Injective k) (w : Fin n → ℂ) :
    ‖hilbertForm (fun r => a + h * (k r : ℝ)) w‖ ≤ Real.pi * ∑ r, ‖w r‖ ^ 2 / h := by
  have h1 : hilbertForm (fun r => a + h * (k r : ℝ)) w
      = (h : ℂ)⁻¹ * ∑ r, ∑ s, if r = s then 0 else w r * starRingEnd ℂ (w s) / ((k r - k s : ℤ) : ℂ) := by
    unfold hilbertForm
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp
    · have : ((a + h * (k r : ℝ) - (a + h * (k s : ℝ)) : ℝ) : ℂ) = h * ((k r - k s : ℤ) : ℂ) := by
        push_cast; ring
      rw [this, div_mul_eq_div_div_swap, div_eq_inv_mul _ (h : ℂ)]
  rw [h1, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hh.le, ← Finset.sum_div]
  have := mul_le_mul_of_nonneg_left (upper k hk w) (inv_pos.2 hh).le
  refine this.trans (le_of_eq ?_)
  ring

/-! ### Lower bound: geometric sequences -/

lemma partial_sum (z : ℂ) (n : ℕ) :
    ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n, z ^ r * starRingEnd ℂ (z ^ s) / ((r : ℂ) - s)
      = ∑ m ∈ Finset.range n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((z ^ p.1 - starRingEnd ℂ z ^ p.1) / p.1) * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ p.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ _ n, Finset.sum_add_distrib, sub_self, div_zero, add_zero]
    rw [← ih, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', ← Finset.sum_range_reflect]
    simp only [pow_zero, sub_self, zero_div, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs := Finset.mem_range.1 hs
    obtain ⟨j, rfl⟩ : ∃ j, n = s + 1 + j := ⟨n - (s + 1), by omega⟩
    have i1 : s + 1 + j - 1 - s = j := by omega
    have i2 : s + 1 + j - (s + 1) = j := by omega
    rw [i1]
    have i3 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by rw [mul_conj, normSq_eq_norm_sq]
    simp only [i2, i3, map_pow]
    have hs0 : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
    have i4 : (((s + 1 + j : ℕ) : ℂ) - (j : ℂ)) = s + 1 := by push_cast; ring
    have i5 : ((j : ℂ) - ((s + 1 + j : ℕ) : ℂ)) = -(s + 1) := by push_cast; ring
    rw [i4, i5]
    push_cast
    field_simp
    ring

lemma lower_aux (C : ℝ) (hC : ∀ (n : ℕ) (w : Fin n → ℂ),
      ‖hilbertForm (fun r => ((r : ℕ) : ℝ)) w‖ ≤ C * ∑ r, ‖w r‖ ^ 2) (z : ℂ) (hz : ‖z‖ < 1) :
    ‖-log (1 - z) + log (1 - starRingEnd ℂ z)‖ ≤ C := by
  have hzc : ‖starRingEnd ℂ z‖ < 1 := by simpa using hz
  have sa : HasSum (fun k : ℕ => (z ^ k - starRingEnd ℂ z ^ k) / k) (-log (1 - z) + log (1 - starRingEnd ℂ z)) := by
    have h1 := (hasSum_taylorSeries_neg_log hz).sub (hasSum_taylorSeries_neg_log hzc)
    simpa only [sub_neg_eq_add, sub_div] using h1
  have hq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hq0 : 0 ≤ ‖z‖ ^ 2 := by positivity
  have hqn : ‖((‖z‖ ^ 2 : ℝ) : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg hq0]
  have sb := hasSum_geometric_of_norm_lt_one hqn
  have na : Summable fun k : ℕ => ‖(z ^ k - starRingEnd ℂ z ^ k) / k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 2)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    rw [norm_div]
    have h1 : ‖z ^ k - starRingEnd ℂ z ^ k‖ ≤ 2 * ‖z‖ ^ k := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_pow, norm_pow, RCLike.norm_conj]; ring
    have h2 : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
      rw [norm_natCast]; exact_mod_cast hk
    exact (div_le_self (norm_nonneg _) h2).trans h1
  have nb : Summable fun k : ℕ => ‖((‖z‖ ^ 2 : ℝ) : ℂ) ^ k‖ := by
    simp only [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) hqn
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm na nb).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm na nb, sa.tsum_eq, sb.tsum_eq] at hs
  have ht := hs.tendsto_sum_nat.norm
  have hb : ∀ n : ℕ, ‖∑ m ∈ Finset.range n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((z ^ p.1 - starRingEnd ℂ z ^ p.1) / p.1) * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ p.2‖ ≤ C * ∑ r ∈ Finset.range n, (‖z‖ ^ 2) ^ r := by
    intro n
    have h1 := hC n (fun r => z ^ (r : ℕ))
    have h2 : hilbertForm (fun r : Fin n => ((r : ℕ) : ℝ)) (fun r => z ^ (r : ℕ))
        = ∑ r ∈ Finset.range n, ∑ s ∈ Finset.range n, z ^ r * starRingEnd ℂ (z ^ s) / ((r : ℂ) - s) := by
      unfold hilbertForm
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ s ∈ Finset.range n, z ^ r * starRingEnd ℂ (z ^ s) / ((r : ℂ) - s)) n]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Fin.sum_univ_eq_sum_range (fun s => z ^ (r : ℕ) * starRingEnd ℂ (z ^ s) / (((r : ℕ) : ℂ) - s)) n]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with h
      · simp [h]
      · push_cast; rfl
    rw [h2, partial_sum, Fin.sum_univ_eq_sum_range (fun r => ‖z ^ r‖ ^ 2) n] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [norm_pow]; ring
  have hr := ((hasSum_geometric_of_lt_one hq0 hq).tendsto_sum_nat).const_mul C
  have hle := le_of_tendsto_of_tendsto' ht hr hb
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by linarith
  have h3 : ‖(1 - ((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖ = (1 - ‖z‖ ^ 2)⁻¹ := by
    rw [norm_inv]
    have : (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real, Real.norm_of_nonneg hpos.le]
  rw [norm_mul, h3] at hle
  exact le_of_mul_le_mul_right hle (inv_pos.2 hpos)

lemma lower (C : ℝ) (hC : ∀ (n : ℕ) (w : Fin n → ℂ),
      ‖hilbertForm (fun r => ((r : ℕ) : ℝ)) w‖ ≤ C * ∑ r, ‖w r‖ ^ 2) : Real.pi ≤ C := by
  have key : ∀ φ : ℝ, 0 < φ → φ < Real.pi / 2 → 2 * φ ≤ C := by
    intro φ h0 h1
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    set u : ℂ := (Real.cos φ : ℂ) * (Real.cos φ + Real.sin φ * I) with hu
    have hnorm : ‖1 - u‖ < 1 := by
      have : ‖1 - u‖ ^ 2 < 1 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        have e1 : (1 - u).re = 1 - Real.cos φ * Real.cos φ := by simp [hu, -ofReal_cos, -ofReal_sin]
        have e2 : (1 - u).im = -(Real.cos φ * Real.sin φ) := by simp [hu, -ofReal_cos, -ofReal_sin]
        rw [e1, e2]
        have := Real.sin_sq_add_cos_sq φ
        nlinarith [mul_pos hc hc]
      nlinarith [norm_nonneg (1 - u)]
    have h2 := lower_aux C hC (1 - u) hnorm
    have harg : arg u = φ := by
      have hmem : φ ∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have := arg_mul_cos_add_sin_mul_I hc hmem
      rw [← ofReal_cos, ← ofReal_sin] at this
      exact this
    have e3 : (1 : ℂ) - starRingEnd ℂ (1 - u) = starRingEnd ℂ u := by simp
    have e4 : log (starRingEnd ℂ u) = starRingEnd ℂ (log u) := log_conj _ (by rw [harg]; linarith [Real.pi_pos])
    rw [sub_sub_cancel, e3, e4] at h2
    have e5 : -log u + starRingEnd ℂ (log u) = ((-(2 * φ) : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp
      · simp [log_im, harg]; ring
    rw [e5, norm_mul, norm_I, mul_one, norm_real, norm_neg, Real.norm_of_nonneg (by linarith)] at h2
    exact h2
  refine le_of_forall_lt fun c hc => ?_
  by_cases hc0 : c ≤ 0
  · have := key (Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
    linarith [Real.pi_pos]
  · have := key ((c + Real.pi) / 4) (by linarith [Real.pi_pos]) (by linarith)
    linarith

end P2203_14950

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14950_c2.main := by
  refine ⟨fun C hC => ?_, P2203_14950.upper', ?_, fun C hC => ?_⟩
  · refine P2203_14950.lower C fun n w => ?_
    have h := hC n (fun r => ((r : ℕ) : ℝ)) (fun _ => 1)
      (fun r s hrs => Fin.ext (by simpa using hrs)) (fun _ => one_pos) (fun r s hrs => by
        have h1 : ((r : ℕ) : ℤ) - ((s : ℕ) : ℤ) ≠ 0 := fun h => hrs (Fin.ext (by omega))
        have h2 := Int.one_le_abs h1
        exact_mod_cast h2) w
    simpa using h
  · intro n a h hh w
    exact P2203_14950.upper' n a h (fun r => ((r : ℕ) : ℤ)) hh (fun r s hrs => Fin.ext (by simpa using hrs)) w
  · refine P2203_14950.lower C fun n w => ?_
    have h := hC n 0 1 one_pos w
    simpa using h
