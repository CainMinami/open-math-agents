import OMAReductions.R_oeis_a264865_R1_H3_R1

-- Step oeis-a264865.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a264865.R1.H3.R1
-- Credit: @CainMinami
-- Mertens third theorem section below is adapted from proofs/Erdos694.erdos_694.R2.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos694.erdos_694.R2.H1.lean (via LTS Wiki)
-- Port of the PrimeNumberTheoremAnd project contributors,
-- AlexKontorovich/PrimeNumberTheoremAnd at 55270df80721, Apache-2.0.
-- Mertens contributions include Terence Tao, A. J. Irving, Giuseppe Sorge,
-- Robby Sneiderman and Yan Yablonovskiy.

section

namespace Real

open Filter Asymptotics

theorem q22 : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

end Real

section Issue1584
open MeasureTheory Set Filter Topology

private lemma q15 :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · 
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  · 
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep

private lemma q23 :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]

private theorem q38 (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hc : 0 < s - 1 := by linarith
  have h := integral_comp_exp_Ioi (fun y => Real.log (Real.log y) * y ^ (-s)) 0
  rw [Real.exp_zero] at h
  rw [← h, setIntegral_congr_fun measurableSet_Ioi (g := fun x => Real.log ((s - 1) * x) * Real.exp (-((s - 1) * x)) - Real.log (s - 1) * Real.exp (-((s - 1) * x))) fun x (hx : 0 < x) => ?_,
    ← smul_eq_mul, integral_comp_mul_left_Ioi' (fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u)) 0 hc, mul_zero,
    integral_sub q15 ((integrableOn_exp_neg_Ioi 0).const_mul _), q23, integral_const_mul, integral_exp_neg_Ioi_zero]
  · ring
  simp only [smul_eq_mul, Real.log_exp, ← Real.exp_mul, Real.log_mul hc.ne' hx.ne']
  rw [show -((s - 1) * x) = x + x * -s by ring, Real.exp_add]
  ring

end Issue1584

namespace Mertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma q3 {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem q67 {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma q59 {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem q68 {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [q59 (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem q19 {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem q26 (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    q19 ▸ q68 hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, q19]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact q67 hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem q20 {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ q20 hx⟩


noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

lemma q8 {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [q3 hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem q35 {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← q8 (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← q8 (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← q8 (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem q1 {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)


private theorem q4 {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (q1 c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma q40 {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma q18 {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [q40]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact q40 (by linarith)

lemma q10 {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← q3 (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [q35 hx]
  rw [q3 (Nat.le_floor (by grind)) (by simp), q26]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [q3 (Nat.le_floor (by grind)) (by simp), q26]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [q18 hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (q4 (by rfl)) (q4 hx)]
      ring
  · exact q10 hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact q4 (x := 2) (by rfl)|>.mono (by grind) (by rfl)

private theorem q5 {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (q1 c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (q1 (-2) hx)
            (q4 hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := q5 (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (q4 hx)
            (q1 (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := q5 (log 4 + 4) hx
    grw [this]
    grind

theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO q22

section
open MeasureTheory Set

namespace LogZetaInteg

private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)

private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp] private lemma q69 : c 0 = 0 := by simp [c]
@[simp] private lemma q70 : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

private lemma q64 (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity

private lemma q34 (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop

private lemma q31 (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (q34 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log

private lemma q61 (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((q31 s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  · 
    refine mul_nonneg (q64 d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  · 
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp
      
      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb

theorem q43 (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [log_riemannZeta_eq hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (q64 d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (q61 s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp

end LogZetaInteg
end

private theorem q53 (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind

private theorem q9
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]

private theorem q7 (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  · 
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  · 
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine q9 (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith

private theorem q11 (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ

private theorem q17 (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  · 
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (q11 s hs).mono_set hsub
    have h2 := (q7 s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  · 
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine q9 (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2

private theorem q66 (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  
  rw [LogZetaInteg.q43 s hs]
  
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (q7 s hs)
      (q11 s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((q7 s hs).add (q11 s hs))
      (q17 s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  
  rw [key, mul_add, mul_add, q38 s hs, q53 s hs]

section
open MeasureTheory Set

private lemma q36 : Measurable E₂Λ := by fun_prop

private lemma q65 {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp

private lemma q56 {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [q65 ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith

private lemma q58 {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)

private lemma q30 :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo

private lemma q45 {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := q30
    refine Integrable.mono' hg q36.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact q56 hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      q36.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact q58 hx.1

private lemma q29 :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (q17 s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (q45 hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]
  
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin

end

theorem q37 : deriv Gamma 1 + γ = 0 := by
  have h := ((isLittleO_one_iff ℝ).1 log_riemannZeta_add_log_sub_isLittleO_ofReal).sub q29
  rw [sub_zero] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [self_mem_nhdsWithin] with s hs
  linarith [q66 s hs]

theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, q37]

theorem sum_mangoldt_div_log_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) = log (log x) + eulerMascheroniConstant + E₂Λ x := by
    grind [γ.eq_eulerMascheroni]

lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)

noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0

lemma M_eq_f.sum_primes :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind

lemma tsum_primes_eq_tsum_ite (f : ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr

noncomputable def E₃ (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant

theorem prod_one_minus_div_prime_eq {x : ℝ} (hx : 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp

noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0

lemma M_eq_summand_bound (n : ℕ) :
    |M_eq_summand n| ≤ 2 / n ^ 2 := by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity

lemma M_eq_summable : Summable M_eq_summand := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)

lemma M_eq_f.summable : Summable M_eq_f := by
  refine (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ log (n : ℝ) := (le_log_iff_exp_le (by linarith : 0 < (n : ℝ))).2
    (exp_one_lt_three.le.trans hn')
  by_cases hp : n.Prime
  · simp [M_eq_f, hp]
  · simp only [M_eq_f, hp, not_false_eq_true, if_true, if_false]
    have hΛ : vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
      simp [vonMangoldt.residueClass, Set.indicator, Subsingleton.elim (n : ZMod 1) 0]
    rw [hΛ, ← div_div, Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hl

lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring

private lemma q71 {f : ℕ → ℝ} (hf : Summable f) (h0 : f 0=0) :
    Tendsto (fun x : ℝ => ∑ n ∈ Ioc 0 ⌊x⌋₊, f n) atTop (𝓝 (∑' n, f n)) := by
  have h := hf.hasSum.tendsto_sum_nat.comp ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α:=ℝ)))
  apply h.congr
  intro x
  change ∑ n ∈ range (⌊x⌋₊+1), f n = _
  rw [Nat.range_succ_eq_Icc_zero, ←add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), h0, zero_add]

lemma qualitative_product_error (hf : Summable M_eq_f)
    (cancel : -(∑' n : ℕ, M_eq_f n)=∑' p : ℕ, M_eq_summand p) :
    Tendsto E₃ atTop (𝓝 0) := by
  have hs := q71 M_eq_summable (by simp [M_eq_summand])
  have hn := q71 hf (by simp [M_eq_f])
  have herr : Tendsto E₂Λ atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂Λ.bound'
  have both := (hs.add hn).sub herr
  rw [←cancel, neg_add_cancel, sub_zero] at both
  apply both.congr
  intro x
  have split (n : ℕ) : M_eq_summand n + M_eq_f n =
      (if n.Prime then log (1-1/(n:ℝ)) else 0) + Λ n / (n*log n) := by
    by_cases prime : n.Prime
    · simp only [M_eq_summand,M_eq_f,prime,not_true_eq_false,↓reduceIte,add_zero,
        vonMangoldt_apply_prime prime]
      have ne : log n ≠ 0 := by simp; grind [prime.two_le]
      field_simp
    · simp [M_eq_summand,M_eq_f,prime]
  change (∑ p ∈ Ioc 0 ⌊x⌋₊, M_eq_summand p) + (∑ p ∈ Ioc 0 ⌊x⌋₊, M_eq_f p) - E₂Λ x = _
  rw [←sum_add_distrib]
  simp_rw [split]
  rw [sum_add_distrib, sum_mangoldt_div_log_eq, E₃, sum_filter]
  ring

end Mertens

end

namespace A264865H1

open Finset Filter Asymptotics Real Topology

private lemma log_one_add_div_one_sub_le_cubic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + (2 / 3 : ℝ) * (u ^ 3 / (1 - u ^ 2)) := by
  let g : ℝ → ℝ := fun t =>
    2 * t + (2 / 3 : ℝ) * (t ^ 3 / (1 - t ^ 2)) - Real.log ((1 + t) / (1 - t))
  have hg0 : g 0 = 0 := by simp [g]
  suffices hmono : MonotoneOn g (Set.Icc 0 u) by
    have hle := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
    dsimp [g] at hle hg0
    linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g
      (2 + (2 / 3 : ℝ) *
        ((3 * t ^ 2 * (1 - t ^ 2) + t ^ 3 * (2 * t)) / (1 - t ^ 2) ^ 2) -
        2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have h1mt : 0 < 1 - t := by linarith
    have h1pt : 0 < 1 + t := by linarith
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hd_lin : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd_tail : HasDerivAt (fun x : ℝ => x ^ 3 / (1 - x ^ 2))
        ((3 * t ^ 2 * (1 - t ^ 2) + t ^ 3 * (2 * t)) / (1 - t ^ 2) ^ 2) t := by
      have hnum : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have hden : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub h2
      simpa [sub_neg_eq_add] using hnum.fun_div hden h1mt2
    have hd_log : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).log h1pt.ne'
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
        simpa [neg_div] using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).log h1mt.ne'
      have hsub : HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x))
          (1 / (1 + t) - (-1 / (1 - t))) t := h1.fun_sub h2
      have hval : 1 / (1 + t) - (-1 / (1 - t)) = 2 / (1 - t ^ 2) := by field_simp; ring
      rw [hval] at hsub
      refine hsub.congr_of_eventuallyEq ?_
      filter_upwards [IsOpen.mem_nhds (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))
        ⟨by linarith, ht1⟩] with x hx
      rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
    exact (hd_lin.fun_add (hd_tail.const_mul (2 / 3 : ℝ))).fun_sub hd_log
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := interior_subset ht
    rw [(hderiv t ht').deriv]
    have ht1 : t < 1 := lt_of_le_of_lt ht'.2 hu1
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1]
    have heq : 2 + (2 / 3 : ℝ) *
        ((3 * t ^ 2 * (1 - t ^ 2) + t ^ 3 * (2 * t)) / (1 - t ^ 2) ^ 2) -
        2 / (1 - t ^ 2) = (4 / 3 : ℝ) * t ^ 4 / (1 - t ^ 2) ^ 2 := by
      field_simp [h1mt2.ne']
      ring
    rw [heq]
    positivity

private lemma euler_step (k : ℕ) (hk : 2 ≤ k) :
    Real.log (((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2)) - 1 / (k : ℝ) ≤
      1 / (24 * ((k - 1 : ℕ) : ℝ) ^ 2) - 1 / (24 * (k : ℝ) ^ 2) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  have hu1 : (1 : ℝ) / (2 * (k : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hrat : (1 + 1 / (2 * (k : ℝ))) / (1 - 1 / (2 * (k : ℝ))) =
      ((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2) := by
    field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 / 2 ≠ 0 by linarith]
  have hlog := log_one_add_div_one_sub_le_cubic hu0 hu1
  rw [hrat] at hlog
  have h1 : 2 * (1 / (2 * (k : ℝ))) = 1 / (k : ℝ) := by field_simp
  have h2 : (2 / 3 : ℝ) * ((1 / (2 * (k : ℝ))) ^ 3 / (1 - (1 / (2 * (k : ℝ))) ^ 2)) =
      1 / (3 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1)) := by
    have hne : 4 * (k : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [show (k : ℝ) ≠ 0 by linarith, hne]; ring
  have h3 : 1 / (3 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1)) ≤
      1 / (24 * ((k - 1 : ℕ) : ℝ) ^ 2) - 1 / (24 * (k : ℝ) ^ 2) := by
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hkm1]
    have hpos1 : 0 < 3 * (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1) := by nlinarith
    have hrhs : 1 / (24 * ((k : ℝ) - 1) ^ 2) - 1 / (24 * (k : ℝ) ^ 2) =
        (2 * (k : ℝ) - 1) / (24 * ((k : ℝ) - 1) ^ 2 * (k : ℝ) ^ 2) := by
      field_simp [show (k : ℝ) - 1 ≠ 0 by linarith, show (k : ℝ) ≠ 0 by linarith]; ring
    have hpos2 : 0 < 24 * ((k : ℝ) - 1) ^ 2 * (k : ℝ) ^ 2 := by nlinarith
    rw [hrhs, div_le_div_iff₀ hpos1 hpos2]
    nlinarith [sq_nonneg ((k : ℝ) - 2)]
  linarith

private lemma euler_lower_bound : (5768 / 10000 : ℝ) ≤ Real.eulerMascheroniConstant := by
  have htel : ∀ M : ℕ, 6 ≤ M →
      (harmonic 6 : ℝ) - Real.log ((13 : ℝ) / 2) - 1 / 864 ≤
        (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) - 1 / (24 * (M : ℝ) ^ 2) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have h1 : ((6 : ℕ) : ℝ) + 1 / 2 = 13 / 2 := by norm_num
      have h2 : (24 : ℝ) * ((6 : ℕ) : ℝ) ^ 2 = 864 := by norm_num
      rw [h1, h2]
    | succ M hM ih =>
      have hs := euler_step (M + 1) (by omega)
      have hsub_nat : M + 1 - 1 = M := by omega
      rw [hsub_nat] at hs
      have hlog_sub : Real.log (((M + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((M : ℝ) + 1 / 2) =
          Real.log ((((M + 1 : ℕ) : ℝ) + 1 / 2) / (((M + 1 : ℕ) : ℝ) - 1 / 2)) := by
        have hden : ((M + 1 : ℕ) : ℝ) - 1 / 2 = (M : ℝ) + 1 / 2 := by push_cast; ring
        rw [hden, Real.log_div (by positivity) (by positivity)]
      have hharm : (harmonic (M + 1) : ℝ) = (harmonic M : ℝ) + 1 / ((M + 1 : ℕ) : ℝ) := by
        rw [harmonic_succ]; push_cast; ring
      linarith
  have hev : ∀ᶠ M : ℕ in atTop,
      (harmonic 6 : ℝ) - Real.log ((13 : ℝ) / 2) - 1 / 864 ≤
        (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2) := by
    filter_upwards [eventually_ge_atTop 6] with M hM
    have h1 := htel M hM
    have h2 : (0 : ℝ) ≤ 1 / (24 * (M : ℝ) ^ 2) := by positivity
    linarith
  have htend : Tendsto (fun M : ℕ => (harmonic M : ℝ) - Real.log ((M : ℝ) + 1 / 2))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_harmonic_sub_log
    have h2 : Tendsto (fun M : ℕ => Real.log ((M : ℝ) + 1 / 2) - Real.log (M : ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_log_comp_add_sub_log (1 / 2 : ℝ)).comp tendsto_natCast_atTop_atTop
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    exact hsub.congr (fun M => by ring)
  have hlim : (harmonic 6 : ℝ) - Real.log ((13 : ℝ) / 2) - 1 / 864 ≤
      Real.eulerMascheroniConstant :=
    ge_of_tendsto htend hev
  have hharm6 : (harmonic 6 : ℝ) = 49 / 20 := by
    simp only [harmonic_succ, harmonic_zero]
    push_cast
    norm_num
  have hlog13 : Real.log ((13 : ℝ) / 2) ≤ 1872 / 1000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 468 / 1000) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have hbase : (159678 / 100000 : ℝ) ≤ Real.exp (468 / 1000) := by
      norm_num at hsum; linarith
    calc (13 : ℝ) / 2 ≤ (159678 / 100000 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp (468 / 1000)) ^ 4 := by gcongr
      _ = Real.exp (1872 / 1000) := by rw [← Real.exp_nat_mul]; norm_num
  linarith

private lemma exp_neg_gamma_lt : Real.exp (-Real.eulerMascheroniConstant) < 562 / 1000 := by
  have h1 : Real.exp (-Real.eulerMascheroniConstant) ≤ Real.exp (-(5768 / 10000 : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg euler_lower_bound)
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5768 / 10000) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have h2 : (1000 / 562 : ℝ) < Real.exp (5768 / 10000) := by
    norm_num at hsum; linarith
  calc Real.exp (-Real.eulerMascheroniConstant)
      ≤ (Real.exp (5768 / 10000))⁻¹ := by rw [Real.exp_neg (5768 / 10000 : ℝ)] at h1; exact h1
    _ < (1000 / 562 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2
    _ = 562 / 1000 := by norm_num

private lemma filter_prime_Ioc_eq_range (n : ℕ) :
    (Finset.Ioc 0 n).filter Nat.Prime = (Finset.range (n + 1)).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨Nat.lt_succ_of_le hle, hp⟩
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, Nat.lt_succ_iff.mp hlt⟩, hp⟩

private lemma prod_primes_Ioc_le_four_pow (n : ℕ) :
    ∏ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, p ≤ 4 ^ n := by
  rw [filter_prime_Ioc_eq_range]
  exact primorial_le_four_pow n

private lemma prod_pow_le_two_pow {P : Finset ℕ} {y x k : ℕ}
    (hP : ∏ q ∈ P, q ≤ 4 ^ y) (hk : 2 * k * y ≤ x) :
    (∏ q ∈ P, q) ^ k ≤ 2 ^ x := by
  calc (∏ q ∈ P, q) ^ k
      ≤ (4 ^ y) ^ k := Nat.pow_le_pow_left hP k
    _ = 2 ^ (2 * k * y) := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
        congr 1; ring
    _ ≤ 2 ^ x := Nat.pow_le_pow_right Nat.zero_lt_two hk

private lemma sum_log_primes_Ioc_le (n : ℕ) :
    ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
  have hprod_pos : (0 : ℝ) < ∏ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, (p : ℝ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
  have hlog : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log (∏ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlog]
  have hle : (∏ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, (p : ℝ)) ≤ (4 : ℝ) ^ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast prod_primes_Ioc_le_four_pow n
  calc Real.log (∏ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, (p : ℝ))
      ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hle
    _ = Real.log 4 * (n : ℝ) := by rw [Real.log_pow]; ring

private lemma sum_half_pow (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma sum_Icc_half_pow_le (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, ((1 / 2 : ℝ) ^ k) ≤ 2 * (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hbi : ∑ k ∈ Finset.Icc a b, ((1 / 2 : ℝ) ^ k) =
        ∑ j ∈ Finset.range (b + 1 - a), ((1 / 2 : ℝ) ^ (a + j)) := by
      refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨a + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [Nat.add_sub_cancel' hk.1]
    rw [hbi]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, sum_half_pow]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
    have hpos2 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (b + 1 - a) := by positivity
    nlinarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

private lemma sum_prime_inv_mul_pred_le (z N : ℕ) (hz : 2 ≤ z) :
    ∑ q ∈ ((Finset.Ioc 0 N).filter Nat.Prime).filter (fun q => ¬ q ≤ z),
      (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
      16 * Real.log 4 / ((z : ℝ) * Real.log (z : ℝ)) := by
  set S := ((Finset.Ioc 0 N).filter Nat.Prime).filter (fun q => ¬ q ≤ z)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hstep1 : ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
      (∑ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) / Real.log (z : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq' := Finset.mem_filter.mp hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq'.1).2
    have hqz : z < q := Nat.lt_of_not_ge hq'.2
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
    have hden_pos : 0 < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
    have hlog_le : Real.log (z : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log hz_pos (by exact_mod_cast hqz.le)
    rw [div_div, div_le_div_iff₀ hden_pos (mul_pos hden_pos hlogz_pos)]
    nlinarith
  suffices hstep2 : ∑ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
      16 * Real.log 4 / (z : ℝ) by
    calc ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
        ≤ (∑ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) / Real.log (z : ℝ) := hstep1
      _ ≤ (16 * Real.log 4 / (z : ℝ)) / Real.log (z : ℝ) :=
          div_le_div_of_nonneg_right hstep2 hlogz_pos.le
      _ = 16 * Real.log 4 / ((z : ℝ) * Real.log (z : ℝ)) := by rw [div_div]
  set k₀ := Nat.log 2 z
  set K := Nat.log 2 N
  have hk₀_pos : 1 ≤ k₀ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hz)
  have hmaps : ∀ q ∈ S, Nat.log 2 q ∈ Finset.Icc k₀ K := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqN : q ≤ N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq'.1).1).2
    have hqz : z ≤ q := (Nat.lt_of_not_ge hq'.2).le
    exact Finset.mem_Icc.mpr ⟨Nat.log_mono_right hqz, Nat.log_mono_right hqN⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ k ∈ Finset.Icc k₀ K,
      ∑ q ∈ S.filter (fun q => Nat.log 2 q = k),
        Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        (4 * Real.log 4) * ((1 / 2 : ℝ) ^ k) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hk₀_pos (Finset.mem_Icc.mp hk).1
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k * (2 : ℝ) ^ (k - 1) := by positivity
    have hterm : ∑ q ∈ S.filter (fun q => Nat.log 2 q = k),
        Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        (∑ q ∈ S.filter (fun q => Nat.log 2 q = k), Real.log (q : ℝ)) /
          ((2 : ℝ) ^ k * (2 : ℝ) ^ (k - 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq' := Finset.mem_filter.mp hq
      have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq'.1).1).2
      have hlogq_eq : Nat.log 2 q = k := hq'.2
      have h2k_le : 2 ^ k ≤ q := by
        rw [← hlogq_eq]
        exact Nat.pow_log_le_self 2 hqp.ne_zero
      have h2km1_ge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have h2k_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ, mul_comm]
      have hq_pred : (2 : ℝ) ^ (k - 1) ≤ (q : ℝ) - 1 := by
        have hnat : 2 ^ (k - 1) + 1 ≤ q := by omega
        have hR : ((2 ^ (k - 1) : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hnat
        push_cast at hR
        linarith
      have hq_ge : (2 : ℝ) ^ k ≤ (q : ℝ) := by exact_mod_cast h2k_le
      have hmul_le : (2 : ℝ) ^ k * (2 : ℝ) ^ (k - 1) ≤ (q : ℝ) * ((q : ℝ) - 1) :=
        mul_le_mul hq_ge hq_pred (by positivity) (by positivity)
      have hlog_nn : 0 ≤ Real.log (q : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hqp.one_le)
      exact div_le_div_of_nonneg_left hlog_nn hden_pos hmul_le
    have hsub : S.filter (fun q => Nat.log 2 q = k) ⊆
        (Finset.Ioc 0 (2 ^ (k + 1))).filter Nat.Prime := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq'.1).1).2
      have hlt : q < 2 ^ (k + 1) := by
        rw [← hq'.2]
        exact Nat.lt_pow_succ_log_self (by norm_num) q
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqp.pos, hlt.le⟩, hqp⟩
    have hsum_le : ∑ q ∈ S.filter (fun q => Nat.log 2 q = k), Real.log (q : ℝ) ≤
        Real.log 4 * (2 ^ (k + 1) : ℕ) := by
      calc ∑ q ∈ S.filter (fun q => Nat.log 2 q = k), Real.log (q : ℝ)
          ≤ ∑ q ∈ (Finset.Ioc 0 (2 ^ (k + 1))).filter Nat.Prime, Real.log (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le)
        _ ≤ Real.log 4 * (2 ^ (k + 1) : ℕ) := sum_log_primes_Ioc_le (2 ^ (k + 1))
    have hsimp : (Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (2 : ℝ) ^ (k - 1)) =
        (4 * Real.log 4) * ((1 / 2 : ℝ) ^ k) := by
      have hpow1 : ((2 ^ (k + 1) : ℕ) : ℝ) = 4 * (2 : ℝ) ^ (k - 1) := by
        have hnat : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by
          have : k + 1 = (k - 1) + 2 := by omega
          rw [this, pow_add]; ring
        exact_mod_cast hnat
      rw [hpow1, one_div, inv_pow]
      have hne1 : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hne1, hne2]
    calc ∑ q ∈ S.filter (fun q => Nat.log 2 q = k),
          Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
        ≤ (∑ q ∈ S.filter (fun q => Nat.log 2 q = k), Real.log (q : ℝ)) /
            ((2 : ℝ) ^ k * (2 : ℝ) ^ (k - 1)) := hterm
      _ ≤ (Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (2 : ℝ) ^ (k - 1)) :=
          div_le_div_of_nonneg_right hsum_le hden_pos.le
      _ = (4 * Real.log 4) * ((1 / 2 : ℝ) ^ k) := hsimp
  have hlog4_nn : 0 ≤ 4 * Real.log 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hz_lt : (z : ℝ) ≤ 2 * (2 : ℝ) ^ k₀ := by
    have hnat : z < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) z
    have hR : (z : ℝ) ≤ ((2 ^ (k₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hnat.le
    simpa [pow_succ, mul_comm] using hR
  have hinv_le : (1 / 2 : ℝ) ^ k₀ ≤ 2 / (z : ℝ) := by
    rw [one_div, inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hz_pos]
    linarith
  calc ∑ k ∈ Finset.Icc k₀ K,
        ∑ q ∈ S.filter (fun q => Nat.log 2 q = k),
          Real.log (q : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
      ≤ ∑ k ∈ Finset.Icc k₀ K, (4 * Real.log 4) * ((1 / 2 : ℝ) ^ k) :=
        Finset.sum_le_sum hblock
    _ = (4 * Real.log 4) * ∑ k ∈ Finset.Icc k₀ K, ((1 / 2 : ℝ) ^ k) := by
        rw [← Finset.mul_sum]
    _ ≤ (4 * Real.log 4) * (2 * (1 / 2 : ℝ) ^ k₀) :=
        mul_le_mul_of_nonneg_left (sum_Icc_half_pow_le k₀ K) hlog4_nn
    _ ≤ (4 * Real.log 4) * (2 * (2 / (z : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hlog4_nn
    _ = 16 * Real.log 4 / (z : ℝ) := by ring

private lemma small_prime_sum_le {x y z : ℕ} (hx : 1 ≤ x) (hz_le : (z : ℝ) ≤ Real.log (x : ℝ) / 10) :
    ∑ q ∈ ((Finset.Ioc 0 y).filter Nat.Prime).filter (· ≤ z),
      (↑((q - 1) * (∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1)) * q + 1 : ℕ) : ℝ) ≤
      (Real.log (x : ℝ)) ^ 3 * (x : ℝ) ^ ((2 : ℝ) / 5) + Real.log (x : ℝ) := by
  set P_small := ((Finset.Ioc 0 y).filter Nat.Prime).filter (· ≤ z)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hpow4_le : ((4 : ℝ) ^ z) ^ 2 ≤ (x : ℝ) ^ ((2 : ℝ) / 5) := by
    calc ((4 : ℝ) ^ z) ^ 2
        ≤ ((Real.exp 2) ^ z) ^ 2 := by gcongr
      _ = Real.exp (4 * (z : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
      _ ≤ Real.exp ((2 / 5 : ℝ) * Real.log (x : ℝ)) := by
          apply Real.exp_le_exp.mpr
          linarith
      _ = (x : ℝ) ^ ((2 : ℝ) / 5) := by
          rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  have hterm : ∀ q ∈ P_small,
      (↑((q - 1) * (∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1)) * q + 1 : ℕ) : ℝ) ≤
        (z : ℝ) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) + 1 := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqz : q ≤ z := hq'.2
    have hsub : (Finset.range q).filter Nat.Prime ⊆ (Finset.Ioc 0 z).filter Nat.Prime := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hp'.2.pos, le_trans (Finset.mem_range.mp hp'.1).le hqz⟩, hp'.2⟩
    have hprod_nat : ∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1) ≤ (4 ^ z) ^ 2 := by
      calc ∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1)
          ≤ ∏ p ∈ (Finset.range q).filter Nat.Prime, p ^ 2 := by
            refine Finset.prod_le_prod' fun p _ => ?_
            rw [sq]
            exact Nat.mul_le_mul_left p (Nat.sub_le p 1)
        _ ≤ ∏ p ∈ (Finset.Ioc 0 z).filter Nat.Prime, p ^ 2 := by
            refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => ?_
            have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
            exact Nat.one_le_pow 2 p hp1
        _ = (∏ p ∈ (Finset.Ioc 0 z).filter Nat.Prime, p) ^ 2 := by rw [Finset.prod_pow]
        _ ≤ (4 ^ z) ^ 2 := Nat.pow_le_pow_left (prod_primes_Ioc_le_four_pow z) 2
    have hprod_R : (↑(∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1) : ℕ) : ℝ) ≤
        (x : ℝ) ^ ((2 : ℝ) / 5) := by
      have h1 : (↑(∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1) : ℕ) : ℝ) ≤
          ((4 : ℝ) ^ z) ^ 2 := by exact_mod_cast hprod_nat
      exact h1.trans hpow4_le
    have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast le_trans (Nat.sub_le q 1) hqz
    have hqR : (q : ℝ) ≤ (z : ℝ) := by exact_mod_cast hqz
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one]
    have hmul : ((q - 1 : ℕ) : ℝ) *
        (↑(∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1) : ℕ) : ℝ) * (q : ℝ) ≤
        (z : ℝ) * (x : ℝ) ^ ((2 : ℝ) / 5) * (z : ℝ) := by
      have h1 : ((q - 1 : ℕ) : ℝ) *
          (↑(∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1) : ℕ) : ℝ) ≤
          (z : ℝ) * (x : ℝ) ^ ((2 : ℝ) / 5) :=
        mul_le_mul hqm1 hprod_R (by positivity) (by positivity)
      exact mul_le_mul h1 hqR (by positivity) (by positivity)
    linarith [show (z : ℝ) * (x : ℝ) ^ ((2 : ℝ) / 5) * (z : ℝ) =
      (z : ℝ) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) by ring]
  have hcard : P_small.card ≤ z := by
    have hsub : P_small ⊆ Finset.Ioc 0 z := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqp : q.Prime := (Finset.mem_filter.mp hq'.1).2
      exact Finset.mem_Ioc.mpr ⟨hqp.pos, hq'.2⟩
    simpa [Nat.card_Ioc] using Finset.card_le_card hsub
  have hz_le_log : (z : ℝ) ≤ Real.log (x : ℝ) := by linarith
  calc ∑ q ∈ P_small,
        (↑((q - 1) * (∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1)) * q + 1 : ℕ) : ℝ)
      ≤ ∑ _q ∈ P_small, ((z : ℝ) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) + 1) := Finset.sum_le_sum hterm
    _ = (P_small.card : ℝ) * ((z : ℝ) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (z : ℝ) * ((z : ℝ) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) + 1) := by
        have hcR : (P_small.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcR (by positivity)
    _ ≤ Real.log (x : ℝ) * ((Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) + 1) := by
        have hsq : (z : ℝ) ^ 2 ≤ (Real.log (x : ℝ)) ^ 2 := by gcongr
        have hinner : (z : ℝ) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) + 1 ≤
            (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) + 1 := by
          have : (z : ℝ) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) ≤
              (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ ((2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
          linarith
        exact mul_le_mul hz_le_log hinner (by positivity) hlogx_nn
    _ = (Real.log (x : ℝ)) ^ 3 * (x : ℝ) ^ ((2 : ℝ) / 5) + Real.log (x : ℝ) := by ring

private lemma mertens_prod_mul_log_tendsto :
    Tendsto (fun t : ℝ =>
      (∏ p ∈ (Finset.Ioc 0 ⌊t⌋₊).filter Nat.Prime, ((p : ℝ) - 1) / (p : ℝ)) * Real.log t)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hE : Tendsto Mertens.E₃ atTop (𝓝 0) :=
    Mertens.qualitative_product_error Mertens.M_eq_f.summable Mertens.tsum_M_eq_f_eq_tsum
  have hlim : Tendsto (fun t : ℝ => Real.exp (-Real.eulerMascheroniConstant) * Real.exp (Mertens.E₃ t))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    simpa [Real.exp_zero, mul_one] using hE.rexp.const_mul (Real.exp (-Real.eulerMascheroniConstant))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hprod : ∏ p ∈ (Finset.Ioc 0 ⌊t⌋₊).filter Nat.Prime, ((p : ℝ) - 1) / (p : ℝ) =
      ∏ p ∈ (Finset.Ioc 0 ⌊t⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    rw [one_sub_div hp0]
  rw [hprod, Mertens.prod_one_minus_div_prime_eq ht, div_mul_cancel₀ _ (Real.log_pos ht).ne']

theorem main_H1 : OMA.R_oeis_a264865_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a264865_R1_H3_R1.H1
  set c₀ := Real.exp (-Real.eulerMascheroniConstant)
  set ε := (562 / 1000 - c₀) / 4
  have hε : 0 < ε := by
    have := exp_neg_gamma_lt
    dsimp [c₀, ε]; linarith
  let y : ℕ → ℕ := fun x => ⌊(x : ℝ) / (Real.log (x : ℝ)) ^ 2⌋₊
  let z : ℕ → ℕ := fun x => ⌊Real.log (x : ℝ) / 10⌋₊
  have hlog_top : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_rpow_ev : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound
        (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h1, eventually_ge_atTop 2] with x hx hx2
    have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
    have hrpow_nn : 0 ≤ (x : ℝ) ^ ((1 : ℝ) / 10) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hrpow_nn, one_mul] at hx
    exact hx
  have hy_top : Tendsto (fun x : ℕ => (y x : ℝ)) atTop atTop := by
    have hsub : Tendsto (fun x : ℕ => (x : ℝ) ^ ((4 : ℝ) / 5) - 1) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp
        tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hsub
    filter_upwards [hlog_rpow_ev, hlog_top.eventually_ge_atTop 1, eventually_ge_atTop 2] with x hrpow hlog1 hx2
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hsq : (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 5) := by
      calc (Real.log (x : ℝ)) ^ 2 ≤ ((x : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 := by gcongr
        _ = (x : ℝ) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hdiv : (x : ℝ) ^ ((4 : ℝ) / 5) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
      have hmul : (x : ℝ) ^ ((4 : ℝ) / 5) * (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) := by
        calc (x : ℝ) ^ ((4 : ℝ) / 5) * (Real.log (x : ℝ)) ^ 2
            ≤ (x : ℝ) ^ ((4 : ℝ) / 5) * (x : ℝ) ^ ((1 : ℝ) / 5) := by gcongr
          _ = (x : ℝ) ^ ((4 : ℝ) / 5 + (1 : ℝ) / 5) := (Real.rpow_add hx_pos _ _).symm
          _ = (x : ℝ) := by norm_num
      exact (le_div_iff₀ (by positivity)).mpr hmul
    have hfl : (x : ℝ) / (Real.log (x : ℝ)) ^ 2 - 1 ≤ (y x : ℝ) := by
      have := Nat.sub_one_lt_floor ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)
      dsimp [y]; linarith
    linarith
  have hz_top : Tendsto (fun x : ℕ => (z x : ℝ)) atTop atTop := by
    have hsub : Tendsto (fun x : ℕ => Real.log (x : ℝ) / 10 - 1) atTop atTop :=
      (hlog_top.atTop_div_const (by norm_num : (0 : ℝ) < 10)).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hsub
    filter_upwards with x
    have := Nat.sub_one_lt_floor (Real.log (x : ℝ) / 10)
    dsimp [z]; linarith
  have hlog_y_div : Tendsto (fun x : ℕ => Real.log (y x : ℝ) / Real.log (x : ℝ)) atTop (𝓝 1) := by
    have hloglog_div : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
      exact h1.comp hlog_top
    have hlow : Tendsto (fun x : ℕ =>
        1 - (Real.log 2 + 2 * Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ)) atTop (𝓝 1) := by
      have hnum : Tendsto (fun x : ℕ =>
          Real.log 2 / Real.log (x : ℝ) + 2 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℕ => Real.log 2 / Real.log (x : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hlog_top
        have h2 := hloglog_div.const_mul (2 : ℝ)
        simpa using h1.add h2
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hnum
      rw [sub_zero] at hsub
      refine hsub.congr fun x => by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hy_top.eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 2,
        eventually_ge_atTop 2] with x hy2 hlog2 hx2
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
      have hy_ge : (x : ℝ) / (Real.log (x : ℝ)) ^ 2 / 2 ≤ (y x : ℝ) := by
        have hfl : (x : ℝ) / (Real.log (x : ℝ)) ^ 2 - 1 ≤ (y x : ℝ) := by
          have := Nat.sub_one_lt_floor ((x : ℝ) / (Real.log (x : ℝ)) ^ 2)
          dsimp [y]; linarith
        linarith
      have hlog_ge : Real.log (x : ℝ) - Real.log 2 - 2 * Real.log (Real.log (x : ℝ)) ≤
          Real.log (y x : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hy_ge
        rw [Real.log_div (by positivity) (by norm_num),
            Real.log_div hx_pos.ne' (by positivity),
            Real.log_pow] at h1
        push_cast at h1
        linarith
      rw [le_div_iff₀ hlog_pos]
      have hrew : (1 - (Real.log 2 + 2 * Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ)) *
          Real.log (x : ℝ) = Real.log (x : ℝ) - Real.log 2 - 2 * Real.log (Real.log (x : ℝ)) := by
        field_simp [hlog_pos.ne']; ring
      linarith
    · filter_upwards [hy_top.eventually_ge_atTop 1, hlog_top.eventually_ge_atTop 1,
        eventually_ge_atTop 2] with x hy1 hlog1 hx2
      have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
      have hy_le : (y x : ℝ) ≤ (x : ℝ) := by
        have h1 : (y x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 :=
          Nat.floor_le (by positivity)
        have h2 : (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) :=
          div_le_self (by positivity) (by nlinarith)
        exact h1.trans h2
      rw [div_le_one hlog_pos]
      exact Real.log_le_log (by linarith) hy_le
  have hmertens_x : Tendsto (fun x : ℕ =>
      (∏ p ∈ (Finset.Ioc 0 (y x)).filter Nat.Prime, ((p : ℝ) - 1) / (p : ℝ)) * Real.log (x : ℝ))
      atTop (𝓝 c₀) := by
    have hm_y : Tendsto (fun x : ℕ =>
        (∏ p ∈ (Finset.Ioc 0 (y x)).filter Nat.Prime, ((p : ℝ) - 1) / (p : ℝ)) *
          Real.log (y x : ℝ)) atTop (𝓝 c₀) := by
      have hcomp := mertens_prod_mul_log_tendsto.comp hy_top
      exact hcomp.congr fun x => by simp only [Function.comp_apply, Nat.floor_natCast]
    have hdiv := hm_y.div hlog_y_div one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hy_top.eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 1] with x hy2 hlog1
    have hlogy_ne : Real.log (y x : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogx_ne : Real.log (x : ℝ) ≠ 0 := by linarith
    dsimp only [Pi.div_apply]
    field_simp [hlogy_ne, hlogx_ne]
  have hrpow_small : ∀ᶠ x : ℕ in atTop, 2 * (x : ℝ) ^ (-(1 : ℝ) / 5) ≤ ε := by
    have h0 : Tendsto (fun x : ℕ => 2 * (x : ℝ) ^ (-(1 : ℝ) / 5)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (-(1 : ℝ) / 5)) atTop (𝓝 0) := by
        simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    exact h0.eventually (Iic_mem_nhds hε)
  have hlogz_top : Tendsto (fun x : ℕ => Real.log (z x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hz_top
  have hev : ∀ᶠ x : ℕ in atTop, ∃ z' : ℕ, ∃ P : Finset ℕ,
      2 ≤ z' ∧ (∀ q ∈ P, Nat.Prime q) ∧ (∀ q ∈ P, q ≤ x) ∧
      (∏ q ∈ P, q) ^ 16000 ≤ 2 ^ x ∧
      let err := fun q : ℕ => if q ≤ z' then
          (↑((q - 1) * (∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1)) * q + 1 : ℕ) : ℝ)
        else (↑(x / q + (q - 1) : ℕ) : ℝ) / ((q : ℝ) - 1)
      (x : ℝ) * (∏ p ∈ P, ((p : ℝ) - 1) / (p : ℝ)) + (∑ p ∈ P, err p) ≤
        562 / 1000 * (x : ℝ) / Real.log (x : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 200,
      hlog_rpow_ev, hmertens_x.eventually (Iic_mem_nhds (by linarith : c₀ < c₀ + ε)),
      hrpow_small, hlog_top.eventually_ge_atTop (1 / ε),
      hlogz_top.eventually_ge_atTop (320 * Real.log 4 / ε)]
      with x hx2 hlog200 hrpow hmert hsmall hlog_inv hlogz
    refine ⟨z x, (Finset.Ioc 0 (y x)).filter Nat.Prime, ?_, ?_, ?_, ?_, ?_⟩
    · have h20 : (2 : ℝ) ≤ Real.log (x : ℝ) / 10 := by linarith
      exact Nat.le_floor h20
    · intro q hq
      exact (Finset.mem_filter.mp hq).2
    · intro q hq
      have hqy : q ≤ y x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hyx : (y x : ℝ) ≤ (x : ℝ) := by
        have h1 : (y x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 :=
          Nat.floor_le (by positivity)
        have h2 : (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) :=
          div_le_self (by positivity) (by nlinarith)
        exact h1.trans h2
      have hyx_nat : y x ≤ x := by exact_mod_cast hyx
      exact le_trans hqy hyx_nat
    · have h32 : 32000 * y x ≤ x := by
        have hy_le : (y x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 :=
          Nat.floor_le (by positivity)
        have hR : (32000 : ℝ) * (y x : ℝ) ≤ (x : ℝ) := by
          calc (32000 : ℝ) * (y x : ℝ)
              ≤ 32000 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left hy_le (by norm_num)
            _ = (x : ℝ) * (32000 / (Real.log (x : ℝ)) ^ 2) := by ring
            _ ≤ (x : ℝ) * 1 := by
                have hle1 : 32000 / (Real.log (x : ℝ)) ^ 2 ≤ 1 := by
                  rw [div_le_one (by positivity)]; nlinarith
                exact mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = (x : ℝ) := mul_one _
        exact_mod_cast hR
      exact prod_pow_le_two_pow (prod_primes_Ioc_le_four_pow (y x)) (by omega)
    · intro err
      set P := (Finset.Ioc 0 (y x)).filter Nat.Prime
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
      have hz_ge2 : 2 ≤ z x := Nat.le_floor (by linarith : (2 : ℝ) ≤ Real.log (x : ℝ) / 10)
      have hz_le : (z x : ℝ) ≤ Real.log (x : ℝ) / 10 := Nat.floor_le (by linarith)
      have hz_ge : Real.log (x : ℝ) / 20 ≤ (z x : ℝ) := by
        have := Nat.sub_one_lt_floor (Real.log (x : ℝ) / 10)
        dsimp [z]; linarith
      have hmain : (x : ℝ) * (∏ p ∈ P, ((p : ℝ) - 1) / (p : ℝ)) ≤
          (c₀ + ε) * (x : ℝ) / Real.log (x : ℝ) := by
        rw [le_div_iff₀ hlog_pos]
        have := mul_le_mul_of_nonneg_left hmert hx_pos.le
        linarith
      rw [← Finset.sum_filter_add_sum_filter_not P (· ≤ z x)]
      have hsmall_err : ∑ q ∈ P.filter (· ≤ z x), err q ≤ ε * (x : ℝ) / Real.log (x : ℝ) := by
        have hcongr : ∑ q ∈ P.filter (· ≤ z x), err q =
            ∑ q ∈ P.filter (· ≤ z x),
              (↑((q - 1) * (∏ p ∈ (Finset.range q).filter Nat.Prime, p * (p - 1)) * q + 1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          dsimp [err]; rw [if_pos (Finset.mem_filter.mp hq).2]
        rw [hcongr]
        have h1 := small_prime_sum_le (y := y x) (by omega : 1 ≤ x) hz_le
        rw [le_div_iff₀ hlog_pos]
        have h2 : ((Real.log (x : ℝ)) ^ 3 * (x : ℝ) ^ ((2 : ℝ) / 5) + Real.log (x : ℝ)) *
            Real.log (x : ℝ) =
            (Real.log (x : ℝ)) ^ 4 * (x : ℝ) ^ ((2 : ℝ) / 5) + (Real.log (x : ℝ)) ^ 2 := by ring
        have hlog4 : (Real.log (x : ℝ)) ^ 4 ≤ (x : ℝ) ^ ((2 : ℝ) / 5) := by
          calc (Real.log (x : ℝ)) ^ 4 ≤ ((x : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 := by gcongr
            _ = (x : ℝ) ^ ((2 : ℝ) / 5) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
        have hlog2 : (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) ^ ((4 : ℝ) / 5) := by
          calc (Real.log (x : ℝ)) ^ 2 ≤ ((x : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 := by gcongr
            _ = (x : ℝ) ^ ((1 : ℝ) / 5) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
            _ ≤ (x : ℝ) ^ ((4 : ℝ) / 5) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
        have hprod45 : (Real.log (x : ℝ)) ^ 4 * (x : ℝ) ^ ((2 : ℝ) / 5) ≤ (x : ℝ) ^ ((4 : ℝ) / 5) := by
          calc (Real.log (x : ℝ)) ^ 4 * (x : ℝ) ^ ((2 : ℝ) / 5)
              ≤ (x : ℝ) ^ ((2 : ℝ) / 5) * (x : ℝ) ^ ((2 : ℝ) / 5) := by gcongr
            _ = (x : ℝ) ^ ((2 : ℝ) / 5 + (2 : ℝ) / 5) := (Real.rpow_add hx_pos _ _).symm
            _ = (x : ℝ) ^ ((4 : ℝ) / 5) := by norm_num
        have h2x45 : 2 * (x : ℝ) ^ ((4 : ℝ) / 5) = 2 * (x : ℝ) ^ (-(1 : ℝ) / 5) * (x : ℝ) := by
          have hpow : (x : ℝ) ^ (-(1 : ℝ) / 5) * (x : ℝ) ^ (1 : ℝ) = (x : ℝ) ^ ((4 : ℝ) / 5) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          rw [Real.rpow_one] at hpow
          linarith
        have hmul_small : 2 * (x : ℝ) ^ (-(1 : ℝ) / 5) * (x : ℝ) ≤ ε * (x : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall hx_pos.le
        have h3 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
        linarith
      have hlarge_err : ∑ q ∈ P.filter (fun q => ¬ q ≤ z x), err q ≤
          2 * ε * (x : ℝ) / Real.log (x : ℝ) := by
        have hterm_le : ∀ q ∈ P.filter (fun q => ¬ q ≤ z x),
            err q ≤ (x : ℝ) * (1 / ((q : ℝ) * ((q : ℝ) - 1))) + 1 := by
          intro q hq
          have hq' := Finset.mem_filter.mp hq
          have hqp : q.Prime := (Finset.mem_filter.mp hq'.1).2
          have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
          have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
          dsimp [err]
          rw [if_neg hq'.2]
          have hcast : (↑(x / q + (q - 1) : ℕ) : ℝ) = (↑(x / q : ℕ) : ℝ) + ((q : ℝ) - 1) := by
            rw [Nat.cast_add, Nat.cast_sub hqp.one_le, Nat.cast_one]
          rw [hcast, add_div, div_self hqm1_pos.ne']
          have hdiv_le : (↑(x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) := Nat.cast_div_le
          have h1 : (↑(x / q : ℕ) : ℝ) / ((q : ℝ) - 1) ≤ ((x : ℝ) / (q : ℝ)) / ((q : ℝ) - 1) :=
            div_le_div_of_nonneg_right hdiv_le hqm1_pos.le
          have h2 : ((x : ℝ) / (q : ℝ)) / ((q : ℝ) - 1) =
              (x : ℝ) * (1 / ((q : ℝ) * ((q : ℝ) - 1))) := by
            rw [div_div, mul_one_div]
          linarith
        have hsum1 : ∑ q ∈ P.filter (fun q => ¬ q ≤ z x), err q ≤
            (x : ℝ) * (∑ q ∈ P.filter (fun q => ¬ q ≤ z x),
              (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) +
            ((P.filter (fun q => ¬ q ≤ z x)).card : ℝ) := by
          calc ∑ q ∈ P.filter (fun q => ¬ q ≤ z x), err q
              ≤ ∑ q ∈ P.filter (fun q => ¬ q ≤ z x),
                  ((x : ℝ) * (1 / ((q : ℝ) * ((q : ℝ) - 1))) + 1) := Finset.sum_le_sum hterm_le
            _ = (x : ℝ) * (∑ q ∈ P.filter (fun q => ¬ q ≤ z x),
                  (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) +
                ((P.filter (fun q => ¬ q ≤ z x)).card : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                    mul_one]
        have hcard_le : ((P.filter (fun q => ¬ q ≤ z x)).card : ℝ) ≤
            ε * (x : ℝ) / Real.log (x : ℝ) := by
          have hsub : P.filter (fun q => ¬ q ≤ z x) ⊆ Finset.Ioc 0 (y x) :=
            (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hc : (P.filter (fun q => ¬ q ≤ z x)).card ≤ y x := by
            simpa [Nat.card_Ioc] using Finset.card_le_card hsub
          have hcR : ((P.filter (fun q => ¬ q ≤ z x)).card : ℝ) ≤
              (x : ℝ) / (Real.log (x : ℝ)) ^ 2 :=
            (by exact_mod_cast hc : ((P.filter (fun q => ¬ q ≤ z x)).card : ℝ) ≤ (y x : ℝ)).trans
              (Nat.floor_le (by positivity))
          have hinv : 1 / Real.log (x : ℝ) ≤ ε := by
            rw [div_le_iff₀ hlog_pos]
            have := (div_le_iff₀ hε).mp hlog_inv
            linarith
          calc ((P.filter (fun q => ¬ q ≤ z x)).card : ℝ)
              ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := hcR
            _ = (1 / Real.log (x : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
            _ ≤ ε * ((x : ℝ) / Real.log (x : ℝ)) :=
                mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = ε * (x : ℝ) / Real.log (x : ℝ) := by ring
        have hprime_le : (x : ℝ) * (∑ q ∈ P.filter (fun q => ¬ q ≤ z x),
            (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))) ≤ ε * (x : ℝ) / Real.log (x : ℝ) := by
          have h1 := sum_prime_inv_mul_pred_le (z x) (y x) hz_ge2
          have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
          have hden_ge : (Real.log (x : ℝ) / 20) * (320 * Real.log 4 / ε) ≤
              (z x : ℝ) * Real.log (z x : ℝ) :=
            mul_le_mul hz_ge hlogz (by positivity) (by linarith)
          have hfrac : 16 * Real.log 4 / ((z x : ℝ) * Real.log (z x : ℝ)) ≤
              ε / Real.log (x : ℝ) := by
            have hden_pos : 0 < (Real.log (x : ℝ) / 20) * (320 * Real.log 4 / ε) := by positivity
            calc 16 * Real.log 4 / ((z x : ℝ) * Real.log (z x : ℝ))
                ≤ 16 * Real.log 4 / ((Real.log (x : ℝ) / 20) * (320 * Real.log 4 / ε)) :=
                  div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
              _ = ε / Real.log (x : ℝ) := by
                  field_simp [hlog4_pos.ne', hlog_pos.ne', hε.ne']
                  ring
          calc (x : ℝ) * (∑ q ∈ P.filter (fun q => ¬ q ≤ z x),
                (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)))
              ≤ (x : ℝ) * (ε / Real.log (x : ℝ)) :=
                mul_le_mul_of_nonneg_left (h1.trans hfrac) hx_pos.le
            _ = ε * (x : ℝ) / Real.log (x : ℝ) := by ring
        have h2e : ε * (x : ℝ) / Real.log (x : ℝ) + ε * (x : ℝ) / Real.log (x : ℝ) =
            2 * ε * (x : ℝ) / Real.log (x : ℝ) := by ring
        linarith
      have htot : (c₀ + ε) * (x : ℝ) / Real.log (x : ℝ) +
          ε * (x : ℝ) / Real.log (x : ℝ) +
          2 * ε * (x : ℝ) / Real.log (x : ℝ) =
          562 / 1000 * (x : ℝ) / Real.log (x : ℝ) := by
        dsimp [ε]
        ring
      linarith
  exact Filter.eventually_atTop.mp hev

end A264865H1

theorem OMA.solution : OMA.R_oeis_a264865_R1_H3_R1.H1 :=
  A264865H1.main_H1
