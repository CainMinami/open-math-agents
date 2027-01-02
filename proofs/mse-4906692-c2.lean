import OMAStatements.S_mse_4906692_c2
import Mathlib

open Filter Asymptotics

namespace FlintAux

noncomputable abbrev term := OMA.S_mse_4906692_c2.term

lemma sin_nat_ne {n : ℕ} (hn : 0 < n) : Real.sin n ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  have hk0 : (k : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hk
    exact hn.ne' (by exact_mod_cast hk.symm)
  apply irrational_pi
  refine ⟨(n : ℚ) / k, ?_⟩
  push_cast
  rw [← hk]
  field_simp

lemma limit_zero (L : ℝ) (h : Tendsto term atTop (nhds L)) : L = 0 := by
  by_contra hL
  have h1 : Tendsto (fun n : ℕ => (term n)⁻¹ * ((n : ℝ)⁻¹) ^ 3) atTop (nhds (L⁻¹ * 0 ^ 3)) :=
    (h.inv₀ hL).mul (tendsto_inv_atTop_nhds_zero_nat.pow 3)
  have h2 : Tendsto (fun n : ℕ => Real.sin n ^ 2) atTop (nhds 0) := by
    have : L⁻¹ * (0:ℝ) ^ 3 = 0 := by simp
    rw [this] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [term, OMA.S_mse_4906692_c2.term]
    field_simp
  have h3 : Tendsto (fun n : ℕ => Real.sin n) atTop (nhds 0) := by
    have := h2.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
  have h4 : Tendsto (fun n : ℕ => Real.sin ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    h3.comp (tendsto_add_atTop_nat 1)
  have hs : Real.sin 1 ≠ 0 := by simpa using sin_nat_ne (n := 1) one_pos
  have h5 : Tendsto (fun n : ℕ => Real.cos n) atTop (nhds 0) := by
    have := (h4.sub (h3.mul_const (Real.cos 1))).div_const (Real.sin 1)
    simp only [zero_mul, sub_zero, zero_div] at this
    refine this.congr fun n => ?_
    push_cast
    rw [Real.sin_add]
    field_simp
    ring
  have h6 := (h3.pow 2).add (h5.pow 2)
  simp only [Real.sin_sq_add_cos_sq] at h6
  have := tendsto_nhds_unique h6 tendsto_const_nhds
  norm_num at this

/-- signed distance to the nearest multiple of `π` -/
noncomputable def red (n : ℕ) : ℝ := n - round ((n : ℝ) / Real.pi) * Real.pi

lemma abs_red_le (n : ℕ) : |red n| ≤ Real.pi / 2 := by
  have h := abs_sub_round ((n : ℝ) / Real.pi)
  have hp := Real.pi_pos
  have : red n = ((n : ℝ) / Real.pi - round ((n : ℝ) / Real.pi)) * Real.pi := by
    unfold red; field_simp
  rw [this, abs_mul, abs_of_pos hp]
  nlinarith

lemma abs_sin_red (n : ℕ) : |Real.sin (red n)| = |Real.sin n| := by
  unfold red
  rw [Real.sin_sub_int_mul_pi, abs_mul]
  simp

lemma abs_sin_ge (n : ℕ) : 2 / Real.pi * |red n| ≤ |Real.sin n| := by
  rw [← abs_sin_red]
  exact Real.mul_abs_le_abs_sin (abs_red_le n)

lemma sep (n m : ℕ) (h : m ≤ n) : |Real.sin ((n - m : ℕ) : ℝ)| ≤ |red n - red m| := by
  have : |Real.sin ((n - m : ℕ) : ℝ)| = |Real.sin (red n - red m)| := by
    rw [Nat.cast_sub h]
    have e : red n - red m =
      ((n : ℝ) - m) - ((round ((n : ℝ) / Real.pi) - round ((m : ℝ) / Real.pi) : ℤ) : ℝ) * Real.pi := by
      unfold red; push_cast; ring
    rw [e, Real.sin_sub_int_mul_pi, abs_mul]
    simp
  rw [this]
  exact Real.abs_sin_le_abs

lemma block (N : ℕ) (hN : 0 < N) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ m : ℕ, 0 < m → m < 2 * N → δ ≤ |Real.sin m|) :
    ∑ n ∈ Finset.Ico N (2 * N), 1 / Real.sin n ^ 2 ≤
      Real.pi ^ 2 / δ ^ 2 * ∑' j : ℤ, 1 / (j : ℝ) ^ 2 := by
  have hS : Summable (fun j : ℤ => 1 / (j : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  have hp := Real.pi_pos
  have hinj : Set.InjOn (fun n : ℕ => ⌊red n / δ⌋) (Finset.Ico N (2 * N) : Finset ℕ) := by
    have key : ∀ n m : ℕ, n < 2 * N → m < n → ⌊red n / δ⌋ ≠ ⌊red m / δ⌋ := by
      intro n m hn hmn he
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor he
      have h2 := (h (n - m) (by omega) (by omega)).trans (sep n m hmn.le)
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h1
      linarith
    intro n hn m hm he
    simp only [Finset.coe_Ico, Set.mem_Ico] at hn hm
    rcases lt_trichotomy n m with hl | hl | hl
    · exact absurd he.symm (key m n hm.2 hl)
    · exact hl
    · exact absurd he (key n m hn.2 hl)
  calc ∑ n ∈ Finset.Ico N (2 * N), 1 / Real.sin n ^ 2
      ≤ ∑ n ∈ Finset.Ico N (2 * N), Real.pi ^ 2 / δ ^ 2 * (1 / (⌊red n / δ⌋ : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        have h1 := h n (by omega) hn.2
        have h2 := abs_sin_ge n
        have h3 : |Real.sin n| ≤ |red n| := by
          rw [← abs_sin_red]; exact Real.abs_sin_le_abs
        set y := red n / δ with hy
        have hy1 : 1 ≤ |y| := by
          rw [hy, abs_div, abs_of_pos hδ, one_le_div hδ]; linarith
        have hr : |red n| = δ * |y| := by
          rw [hy, abs_div, abs_of_pos hδ]; field_simp
        have hf1 := Int.floor_le y
        have hf2 := Int.lt_floor_add_one y
        have hj : |(⌊y⌋ : ℝ)| ≤ 2 * |y| := by
          rw [abs_le]
          constructor <;> cases abs_cases y <;> linarith
        have hj0 : 0 < |(⌊y⌋ : ℝ)| := by
          rw [abs_pos]
          intro h0
          rw [h0] at hf1 hf2
          rw [abs_of_nonneg hf1] at hy1
          linarith
        have hs : δ * |(⌊y⌋ : ℝ)| ≤ Real.pi * |Real.sin n| := by
          rw [hr] at h2
          have : 2 * (δ * |y|) ≤ Real.pi * |Real.sin n| := by
            calc 2 * (δ * |y|) = Real.pi * (2 / Real.pi * (δ * |y|)) := by field_simp
              _ ≤ _ := by gcongr
          nlinarith
        have hq : δ ^ 2 * (⌊y⌋ : ℝ) ^ 2 ≤ Real.pi ^ 2 * Real.sin n ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hs 2
          simpa [mul_pow, sq_abs] using this
        have hsp : 0 < Real.sin n ^ 2 := by
          rw [← sq_abs]; have := hδ.trans_le h1; positivity
        have hjp : 0 < (⌊y⌋ : ℝ) ^ 2 := by rw [← sq_abs]; positivity
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hsp (by positivity)]
        linarith
    _ = Real.pi ^ 2 / δ ^ 2 * ∑ j ∈ (Finset.Ico N (2 * N)).image (fun n : ℕ => ⌊red n / δ⌋),
          1 / (j : ℝ) ^ 2 := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact hS.sum_le_tsum _ (fun j _ => by positivity)

lemma term_nonneg (n : ℕ) : 0 ≤ term n := by
  simp only [term, OMA.S_mse_4906692_c2.term]; positivity

lemma summ1 (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) (C : ℝ) (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → term n ≤ C * (n : ℝ) ^ (-ε)) : Summable term := by
  set S := ∑' j : ℤ, 1 / (j : ℝ) ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun j => by positivity
  -- lower bound for the sine
  have hsin : ∀ n : ℕ, 0 < n → (n : ℝ) ^ (ε - 3) / C ≤ Real.sin n ^ 2 := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := h n hn
    have hs : 0 < Real.sin n ^ 2 := by have := sin_nat_ne hn; positivity
    simp only [term, OMA.S_mse_4906692_c2.term] at h1
    rw [div_le_iff₀ (by positivity)] at h1
    have e : (n : ℝ) ^ (ε - 3) * ((n : ℝ) ^ (-ε) * (n : ℝ) ^ 3) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn', ← Real.rpow_add hn']
      norm_num
    rw [div_le_iff₀ hC]
    have hp : 0 < (n : ℝ) ^ (ε - 3) := by positivity
    calc (n : ℝ) ^ (ε - 3) = (n : ℝ) ^ (ε - 3) * 1 := by ring
      _ ≤ (n : ℝ) ^ (ε - 3) * (C * (n : ℝ) ^ (-ε) * ((n : ℝ) ^ 3 * Real.sin n ^ 2)) := by gcongr
      _ = ((n : ℝ) ^ (ε - 3) * ((n : ℝ) ^ (-ε) * (n : ℝ) ^ 3)) * (Real.sin n ^ 2 * C) := by ring
      _ = _ := by rw [e, one_mul]
  set r : ℝ := (2 : ℝ) ^ (-ε) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set B : ℝ := Real.pi ^ 2 * C * (2:ℝ) ^ (3 - ε) * S with hB
  have hB0 : 0 ≤ B := by positivity
  have hblock : ∀ k : ℕ, ∑ n ∈ Finset.Ico ((2:ℕ) ^ k) (2 * 2 ^ k), term n ≤ B * r ^ k := by
    intro k
    set M : ℝ := 2 * 2 ^ k with hM
    have hM0 : 0 < M := by positivity
    have hq : 0 < M ^ (ε - 3) / C := by positivity
    have hb := block (2 ^ k) (by positivity) (Real.sqrt (M ^ (ε - 3) / C)) (Real.sqrt_pos.2 hq) (by
      intro m hm hm2
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      refine le_trans ?_ (hsin m hm)
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hm3 : (m : ℝ) ≤ M := by rw [hM]; exact_mod_cast hm2.le
      have := Real.rpow_le_rpow_of_nonpos hm' hm3 (by linarith : ε - 3 ≤ 0)
      gcongr)
    rw [Real.sq_sqrt hq.le] at hb
    have e1 : Real.pi ^ 2 / (M ^ (ε - 3) / C) * S = ((2:ℝ) ^ k) ^ 3 * (B * r ^ k) := by
      have a1 : (M ^ (ε - 3))⁻¹ = (2:ℝ) ^ (3 - ε) * (((2:ℝ) ^ k) ^ 3 * r ^ k) := by
        rw [← Real.rpow_neg hM0.le, hM, Real.mul_rpow (by norm_num) (by positivity), neg_sub]
        congr 1
        rw [sub_eq_add_neg, Real.rpow_add (by positivity), hr, ← Real.rpow_natCast (_ : ℝ) 3,
          ← Real.rpow_natCast 2 k, ← Real.rpow_natCast (_ : ℝ) k, ← Real.rpow_mul (by norm_num) (k:ℝ) (-ε),
          ← Real.rpow_mul (by norm_num) (-ε) (k:ℝ), mul_comm (k:ℝ) (-ε)]
        norm_num
      rw [div_div_eq_mul_div, div_eq_mul_inv, a1, hB]
      ring
    rw [e1] at hb
    have hpk : (0:ℝ) < ((2:ℝ) ^ k) ^ 3 := by positivity
    calc ∑ n ∈ Finset.Ico ((2:ℕ) ^ k) (2 * 2 ^ k), term n
        ≤ ∑ n ∈ Finset.Ico ((2:ℕ) ^ k) (2 * 2 ^ k), (((2:ℝ) ^ k) ^ 3)⁻¹ * (1 / Real.sin n ^ 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Ico] at hn
          have hn1 : ((2:ℝ) ^ k) ≤ n := by exact_mod_cast hn.1
          simp only [term, OMA.S_mse_4906692_c2.term]
          rw [one_div, mul_inv, one_div]
          gcongr
      _ = (((2:ℝ) ^ k) ^ 3)⁻¹ * ∑ n ∈ Finset.Ico ((2:ℕ) ^ k) (2 * 2 ^ k), 1 / Real.sin n ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (((2:ℝ) ^ k) ^ 3)⁻¹ * (((2:ℝ) ^ k) ^ 3 * (B * r ^ k)) := by gcongr
      _ = B * r ^ k := by field_simp
  have hpart : ∀ K : ℕ, ∑ n ∈ Finset.range (2 ^ K), term n ≤ ∑ k ∈ Finset.range K, B * r ^ k := by
    intro K
    induction K with
    | zero => simp [term, OMA.S_mse_4906692_c2.term]
    | succ K ih =>
      rw [Finset.sum_range_succ, pow_succ, mul_comm,
        ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ^ K ≤ 2 * 2 ^ K)]
      exact add_le_add ih (hblock K)
  have hg : Summable (fun k : ℕ => B * r ^ k) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left B
  refine summable_of_sum_range_le (c := ∑' k : ℕ, B * r ^ k) term_nonneg fun n => ?_
  calc ∑ i ∈ Finset.range n, term i ≤ ∑ i ∈ Finset.range (2 ^ n), term i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.lt_two_pow_self).le) (fun i _ _ => term_nonneg i)
    _ ≤ _ := hpart n
    _ ≤ _ := hg.sum_le_tsum _ (fun k _ => by positivity)

end FlintAux

theorem OMA.solution : type_of% @OMA.S_mse_4906692_c2.main := by
  refine ⟨fun h => h.tendsto_atTop_zero, FlintAux.limit_zero, fun ε he h => ?_⟩
  obtain ⟨C, hC, hb⟩ := bound_of_isBigO_nat_atTop h
  refine FlintAux.summ1 (min ε 1) (lt_min he one_pos) (min_le_right _ _) C hC fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (-ε) := by positivity
  have := hb hp.ne'
  rw [Real.norm_of_nonneg (FlintAux.term_nonneg n), Real.norm_of_nonneg hp.le] at this
  refine this.trans ?_
  have := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left ε 1))
  gcongr
