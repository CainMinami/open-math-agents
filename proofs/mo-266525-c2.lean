import OMAStatements.S_mo_266525_c2
import Mathlib.Analysis.PSeries

open OMA.S_mo_266525_c2
open Filter Topology

namespace OMA.P_mo_266525_c2

lemma mid {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) ^ 2 ≤ x * Real.Gamma x ^ 2 := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    hx (show 0 < x + 1 by positivity) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show 1 / 2 * x + 1 / 2 * (x + 1) = x + 1 / 2 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hs := pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by positivity : 0 < x + 1 / 2)).le h 2
  rwa [mul_pow, Real.sq_sqrt (Real.Gamma_pos_of_pos hx).le,
    Real.sq_sqrt (Real.Gamma_pos_of_pos (by positivity : 0 < x + 1)).le,
    Real.Gamma_add_one hx.ne', show Real.Gamma x * (x * Real.Gamma x) =
      x * Real.Gamma x ^ 2 by ring] at hs

lemma bounds {x : ℝ} (hx : 0 < x) :
    1 ≤ x ^ 2 * fourth x ∧ x ^ 2 * fourth x ≤ (1 + 1 / 2 / x) ^ 2 := by
  have hg := Real.Gamma_pos_of_pos (by positivity : 0 < x + 1 / 2)
  have l : 1 ≤ x * (Real.Gamma x / Real.Gamma (x + 1 / 2)) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact mid hx
  have h := mid (show 0 < x + 1 / 2 by positivity)
  rw [show x + 1 / 2 + 1 / 2 = x + 1 by ring, Real.Gamma_add_one hx.ne'] at h
  have u : x * (Real.Gamma x / Real.Gamma (x + 1 / 2)) ^ 2 ≤ 1 + 1 / 2 / x := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ hx).mp
    have hl : x * (x * Real.Gamma x ^ 2) = (x * Real.Gamma x) ^ 2 := by ring
    have hr : x * ((1 + 1 / 2 / x) * Real.Gamma (x + 1 / 2) ^ 2) =
        (x + 1 / 2) * Real.Gamma (x + 1 / 2) ^ 2 := by
      field_simp [hx.ne'] <;> ring
    rwa [hl, hr]
  unfold fourth
  constructor
  · simpa only [one_pow, mul_pow, ← pow_mul] using
      pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) l 2
  · simpa only [mul_pow, ← pow_mul] using
      pow_le_pow_left₀ (by positivity : 0 ≤ x * (Real.Gamma x / Real.Gamma
        (x + 1 / 2)) ^ 2) u 2

lemma fourth_step {x : ℝ} (hx : 0 < x) :
    fourth (x + 1) = (x / (x + 1 / 2)) ^ 4 * fourth x := by
  unfold fourth
  rw [show x + 1 + 1 / 2 = x + 1 / 2 + 1 by ring, Real.Gamma_add_one hx.ne',
    Real.Gamma_add_one (by positivity : 0 < x + 1 / 2).ne']
  rw [← mul_pow, div_mul_div_comm]

lemma fourth_one : fourth 1 = 16 / Real.pi ^ 2 := by
  unfold fourth
  rw [add_comm (1 : ℝ), Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one, Real.Gamma_one_half_eq, div_pow, mul_pow,
    show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring,
    Real.sq_sqrt Real.pi_pos.le]
  ring

noncomputable def c (n : ℕ) := correction ((n : ℝ) + 1)

lemma c_nonneg (n : ℕ) : 0 ≤ c n := by
  unfold c correction fourth
  positivity

lemma c_bound {x : ℝ} (hx : 1 ≤ x) : correction x ≤ 9 / (64 * x ^ 6) := by
  have hp : 0 < x := by linarith
  have u := (bounds hp).2
  have hu : fourth x ≤ (x + 1 / 2) ^ 2 / x ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right u (sq_nonneg x)
    convert h using 1 <;> field_simp <;> ring
  calc
    _ ≤ 9 * x * ((x + 1 / 2) ^ 2 / x ^ 4) / (64 * x * (x + 1 / 2) ^ 4) := by
      unfold correction
      gcongr <;> first | (unfold fourth; positivity) | linarith
    _ = 9 / (64 * (x ^ 4 * (x + 1 / 2) ^ 2)) := by
      field_simp
    _ ≤ _ := by
      rw [show x ^ 6 = x ^ 4 * x ^ 2 by ring]
      gcongr
      linarith

lemma c_summable : Summable c := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 6) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hs' := ((summable_nat_add_iff 1).2 hs).mul_left (9 / 64 : ℝ)
  apply Summable.of_nonneg_of_le c_nonneg _ hs'
  intro n
  simpa only [c, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev, one_mul, mul_assoc, mul_left_comm, mul_comm] using
    (c_bound (x := (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

noncomputable def w (x : ℝ) := (10 * x ^ 2 - 6 * x + 5 / 4) * fourth x

lemma w_step {x : ℝ} (hx : 0 < x) :
    w (x + 1) - w x = (x - 1 / 2) / x * fourth x + correction x := by
  unfold w correction
  rw [fourth_step hx]
  field_simp
  ring

lemma inv_limit (k : ℕ) : Tendsto (fun n : ℕ => ((n : ℝ) + k)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Nat.cast_add] using
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat k)

set_option maxHeartbeats 2000000 in
lemma w_limit : Tendsto (fun n : ℕ => w ((n : ℝ) + 1)) atTop (𝓝 10) := by
  have h := inv_limit 1
  have hu : Tendsto (fun n : ℕ => (1 + (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹) ^ 2)
      atTop (𝓝 1) := by
    simpa only [Nat.cast_one, mul_zero, add_zero, one_pow] using ((h.const_mul (1 / 2)).const_add 1).pow 2
  have hs : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * fourth ((n : ℝ) + 1))
      atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · exact fun n => (bounds (by positivity : 0 < (n : ℝ) + 1)).1
    · intro n
      simpa only [div_eq_mul_inv] using (bounds (by positivity : 0 < (n : ℝ) + 1)).2
  have hp : Tendsto (fun n : ℕ => 10 - 6 * ((n : ℝ) + 1)⁻¹ +
      (5 / 4 : ℝ) * (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 10) := by
    simpa only [Nat.cast_one, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
      ((h.const_mul 6).const_sub 10).add ((h.pow 2).const_mul (5 / 4))
  have hh := hp.mul hs
  rw [mul_one] at hh
  apply hh.congr
  intro n
  unfold w
  field_simp <;> ring

lemma c_step (n : ℕ) :
    c (n + 1) = c n * (((n : ℝ) + 1) ^ 5 * ((n : ℝ) + 16 / 7) /
      (((n : ℝ) + 2) * ((n : ℝ) + 5 / 2) ^ 4 * ((n : ℝ) + 9 / 7))) := by
  unfold c correction
  rw [Nat.cast_add, Nat.cast_one]
  rw [fourth_step (x := (n : ℝ) + 1) (by positivity)]
  field_simp
  ring

noncomputable def scale : ℂ := 9 / 64 * Complex.Gamma (9 / 7)

lemma coeff (n : ℕ) : scale * Complex.regularizedHGFunCoeff uppers lowers n = (c n : ℂ) := by
  induction n with
  | zero =>
    have hg : Complex.Gamma (9 / 7) ≠ 0 := by
      rw [show (9 / 7 : ℂ) = ((9 / 7 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
        Complex.ofReal_ne_zero]
      exact (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h5 : Real.Gamma (5 / 2) ^ 4 = (81 / 256) * Real.pi ^ 2 := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq, mul_pow, mul_pow, show Real.sqrt Real.pi ^ 4 =
          (Real.sqrt Real.pi ^ 2) ^ 2 by ring, Real.sq_sqrt Real.pi_pos.le]
      ring
    have h5c : Complex.Gamma (5 / 2) ^ 4 = (81 / 256) * (Real.pi : ℂ) ^ 2 := by
      rw [show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
        ← Complex.ofReal_pow, h5]
      push_cast
      rfl
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hG : Complex.Gamma (5 / 2) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 4 ≠ 0)] at h5c
      exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ)) h5c.symm
    simp [Complex.regularizedHGFunCoeff, uppers, lowers, scale, c, correction, fourth_one,
      Multiset.map_cons, Multiset.prod_cons, ascPochhammer_zero]
    calc
      _ = (9 / 64) / Complex.Gamma (5 / 2) ^ 4 := by field_simp [hg, hG] <;> ring
      _ = _ := by rw [h5c]; field_simp <;> ring
  | succ n ih =>
    have hb : ∀ k ∈ lowers, k ≠ -(n : ℂ) := by
      intro k hk he
      have hr := congrArg Complex.re he
      simp [lowers] at hk
      rcases hk with rfl | rfl | rfl <;> simp [Complex.div_re] at hr <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.regularizedHGFunCoeff_add_one hb, ← mul_assoc, ih, c_step]
    push_cast
    congr 1
    simp [uppers, lowers, Multiset.map_cons, Multiset.prod_cons]
    have hn : ∀ a : ℝ, 0 < a → (n : ℂ) + a ≠ 0 := by
      intro a ha he
      have he' := congrArg Complex.re he
      simp at he'
      linarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp [hn 1 (by norm_num), hn 2 (by norm_num), hn (5 / 2) (by norm_num),
      hn (9 / 7) (by norm_num)]
    ring

lemma value_eq : value = 10 - 84 / Real.pi ^ 2 - ∑' n, c n := by
  have h : scale * Complex.regularizedHGFun uppers lowers 1 = ((∑' n, c n : ℝ) : ℂ) := by
    rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
      show (FormalMultilinearSeries.ofScalars ℂ (Complex.regularizedHGFunCoeff uppers lowers)).sum 1 =
        FormalMultilinearSeries.ofScalarsSum (Complex.regularizedHGFunCoeff uppers lowers) 1 by rfl,
      FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [one_pow, smul_eq_mul, mul_one, Complex.ofReal_tsum, ← tsum_mul_left, coeff]
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hr
  unfold value
  rw [← hr]
  rfl

lemma diff_bound {x : ℝ} (hx : 0 < x) :
    9 / (64 * (x + 1) ^ 6) ≤ 9 / (320 * x ^ 5) - 9 / (320 * (x + 1) ^ 5) := by
  have hy : 0 < x + 1 := by positivity
  field_simp
  nlinarith [show 0 ≤ 15*x^4 + 20*x^3 + 15*x^2 + 6*x + 1 by positivity]

end OMA.P_mo_266525_c2

open OMA.P_mo_266525_c2

theorem OMA.solution : type_of% @OMA.S_mo_266525_c2.main := by
  rw [value_eq]
  let f := fun n : ℕ => (((n : ℝ) + 1 - 1 / 2) / (n + 1)) * fourth ((n : ℝ) + 1)
  change HasSum f _ ∧ _
  constructor
  · have hn (n : ℕ) : 0 ≤ f n := by
      have h : 0 ≤ (n : ℝ) + 1 - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      unfold f fourth
      positivity
    apply (hasSum_iff_tendsto_nat_of_nonneg hn _).2
    have hlim := (w_limit.sub_const (84 / Real.pi ^ 2)).sub c_summable.hasSum.tendsto_sum_nat
    apply hlim.congr
    intro N
    have hs (n : ℕ) : f n + c n = w (((n + 1 : ℕ) : ℝ) + 1) - w ((n : ℝ) + 1) := by
      simpa only [Nat.cast_add, Nat.cast_one, f, c] using (w_step (x := (n : ℝ) + 1) (by positivity)).symm
    have hw : w 1 = 84 / Real.pi ^ 2 := by unfold w; rw [fourth_one]; ring
    have he := Finset.sum_congr (s₁ := Finset.range N) rfl (fun n _ => hs n)
    have ht := Finset.sum_range_sub (fun n : ℕ => w ((n : ℝ) + 1)) N
    rw [Finset.sum_add_distrib, ht, Nat.cast_zero, zero_add, hw] at he
    linarith
  · intro N hN
    let b := fun n : ℕ => (9 / 320 : ℝ) * (((n : ℝ) + N)⁻¹) ^ 5
    have hb : Tendsto b atTop (𝓝 0) := by simpa [b] using ((inv_limit N).pow 5).const_mul (9 / 320)
    have htail : Summable (fun n => c (n + N)) := (summable_nat_add_iff N).2 c_summable
    have ht := htail.hasSum.tendsto_sum_nat
    have hle (M : ℕ) : (∑ n ∈ Finset.range M, c (n + N)) ≤ b 0 - b M := by
      have hbM := Finset.sum_range_sub (fun n => -b n) M
      simp only [neg_sub_neg] at hbM
      rw [← hbM]
      apply Finset.sum_le_sum
      intro n _
      have hpos : 0 < (n : ℝ) + N := by
        have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        positivity
      have hc := c_bound (x := (n : ℝ) + N + 1) (by linarith)
      have hh := hc.trans (diff_bound hpos)
      simpa [c, b, Nat.cast_add, add_assoc, add_left_comm, add_comm, inv_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
    have hu := le_of_tendsto_of_tendsto' ht (hb.const_sub (b 0)) hle
    have hl : 0 ≤ ∑' n, c (n + N) := tsum_nonneg fun n => c_nonneg _
    have he := c_summable.sum_add_tsum_nat_add N
    have h0 : b 0 = 9 / (320 * (N : ℝ) ^ 5) := by
      simp [b, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
      ring
    rw [sub_zero, h0] at hu
    unfold approxSum
    change _ ≤ 10 - 84 / Real.pi ^ 2 - ∑ k ∈ Finset.range N, c k ∧
      10 - 84 / Real.pi ^ 2 - ∑ k ∈ Finset.range N, c k ≤ _
    constructor <;> linarith
