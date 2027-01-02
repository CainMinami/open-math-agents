import OMAReductions.R_mo_481060_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proves R1.H3: nonnegativity, integrability, and upper bound for the integrated
-- directional divergence via the exact ellipse log integral (doubling trick) and
-- tangent/cotangent substitution.

noncomputable section
open scoped Classical BigOperators ENNReal Topology
open MeasureTheory Set Filter

namespace OMA.P_mo_481060_R2_H1_R1_H3

private def g (b ψ : ℝ) : ℝ :=
  1 / ((Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2) * Real.sqrt (b ^ 4 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2))

private def divD (b : ℝ) : ℝ :=
  Real.log ((2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ) -
  (2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.log (g b ψ)

private lemma pos_quad {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (θ : ℝ) :
    0 < a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2 := by
  have h1 : 0 ≤ a ^ 2 * Real.cos θ ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg _)
  have h2 : 0 ≤ c ^ 2 * Real.sin θ ^ 2 := mul_nonneg (sq_nonneg c) (sq_nonneg _)
  have hcs := Real.cos_sq_add_sin_sq θ
  have hm : 0 < min (a ^ 2) (c ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hc)
  have hle : min (a ^ 2) (c ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ≤
      a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2 := by
    have h1' := mul_le_mul_of_nonneg_right (min_le_left (a ^ 2) (c ^ 2)) (sq_nonneg (Real.cos θ))
    have h2' := mul_le_mul_of_nonneg_right (min_le_right (a ^ 2) (c ^ 2)) (sq_nonneg (Real.sin θ))
    linarith
  rw [hcs, mul_one] at hle
  linarith

private lemma quad_prod_eq (a c θ : ℝ) :
    (a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) *
      (a ^ 2 * Real.sin θ ^ 2 + c ^ 2 * Real.cos θ ^ 2) =
    (a * c) ^ 2 * Real.cos (2 * θ) ^ 2 + ((a ^ 2 + c ^ 2) / 2) ^ 2 * Real.sin (2 * θ) ^ 2 := by
  have h1 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  rw [h1, h2]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hcs2 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [hcs]; norm_num
  nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ), hcs2]

private def ellI (a c : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.log (a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2)

private lemma ellI_symm {a c : ℝ} : ellI a c = ellI c a := by
  unfold ellI
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ => Real.log (a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2)) (Real.pi / 2)
    (a := 0) (b := Real.pi / 2)
  simp only [sub_zero, sub_self, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at h
  rw [← h]
  congr 1; ext θ; ring_nf

private lemma ellI_double {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    2 * ellI a c = ellI (a * c) ((a ^ 2 + c ^ 2) / 2) := by
  have hint1 : IntervalIntegrable (fun θ => Real.log (a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.log (by fun_prop) (fun θ => (pos_quad ha hc θ).ne')
  have hint2 : IntervalIntegrable (fun θ => Real.log (c ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.log (by fun_prop) (fun θ => (pos_quad hc ha θ).ne')
  have hsum : 2 * ellI a c =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.log ((a * c) ^ 2 * Real.cos (2 * θ) ^ 2 + ((a ^ 2 + c ^ 2) / 2) ^ 2 * Real.sin (2 * θ) ^ 2) := by
    calc
      2 * ellI a c = ellI a c + ellI c a := by rw [← ellI_symm]; ring
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (Real.log (a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) +
             Real.log (c ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2)) := by
          unfold ellI; rw [← intervalIntegral.integral_add hint1 hint2]
      _ = ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.log ((a * c) ^ 2 * Real.cos (2 * θ) ^ 2 + ((a ^ 2 + c ^ 2) / 2) ^ 2 * Real.sin (2 * θ) ^ 2) := by
          congr 1; ext θ
          rw [← Real.log_mul (pos_quad ha hc θ).ne' (pos_quad hc ha θ).ne']
          congr 1
          have h := quad_prod_eq a c θ
          linarith
  rw [hsum]
  let F : ℝ → ℝ := fun u => Real.log ((a * c) ^ 2 * Real.cos u ^ 2 + ((a ^ 2 + c ^ 2) / 2) ^ 2 * Real.sin u ^ 2)
  have hF_cont : Continuous F :=
    Continuous.log (by fun_prop) (fun u => (pos_quad (mul_pos ha hc) (by positivity) u).ne')
  have hmul := intervalIntegral.integral_comp_mul_left F (c := (2 : ℝ)) (a := 0) (b := Real.pi / 2)
    (by norm_num : (2 : ℝ) ≠ 0)
  simp only [mul_zero, smul_eq_mul] at hmul
  have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  rw [h2pi] at hmul
  change ∫ θ in (0 : ℝ)..(Real.pi / 2), F (2 * θ) = ellI (a * c) ((a ^ 2 + c ^ 2) / 2)
  rw [hmul]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hF_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
  have hsecond : ∫ u in (Real.pi / 2)..Real.pi, F u = ∫ u in (0 : ℝ)..(Real.pi / 2), F u := by
    have hsub := intervalIntegral.integral_comp_sub_left F Real.pi (a := 0) (b := Real.pi / 2)
    have hpi2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    simp only [sub_zero, hpi2] at hsub
    rw [← hsub]
    congr 1; ext u
    dsimp [F]
    simp [Real.cos_pi_sub, Real.sin_pi_sub]
  rw [hsplit, hsecond]
  dsimp [F, ellI]
  ring

private lemma ellI_scale {a c lam : ℝ} (ha : 0 < a) (hc : 0 < c) (hlam : 0 < lam) :
    ellI (lam * a) (lam * c) = ellI a c + Real.pi * Real.log lam := by
  unfold ellI
  have hcongr : ∀ θ : ℝ,
      Real.log ((lam * a) ^ 2 * Real.cos θ ^ 2 + (lam * c) ^ 2 * Real.sin θ ^ 2) =
      Real.log (a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) + 2 * Real.log lam := by
    intro θ
    have hfac : (lam * a) ^ 2 * Real.cos θ ^ 2 + (lam * c) ^ 2 * Real.sin θ ^ 2 =
        (a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2) * lam ^ 2 := by ring
    rw [hfac, Real.log_mul (pos_quad ha hc θ).ne' (sq_pos_of_pos hlam).ne', Real.log_pow]
    push_cast; ring
  simp_rw [hcongr]
  have hint : IntervalIntegrable (fun θ => Real.log (a ^ 2 * Real.cos θ ^ 2 + c ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) :=
    (Continuous.log (by fun_prop) (fun θ => (pos_quad ha hc θ).ne')).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

private lemma ellI_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ellI a c = Real.pi * Real.log ((a + c) / 2) := by
  let E (x y : ℝ) : ℝ := ellI x y - Real.pi * Real.log ((x + y) / 2)
  have hE_scale : ∀ x y lam : ℝ, 0 < x → 0 < y → 0 < lam → E (lam * x) (lam * y) = E x y := by
    intro x y lam hx hy hlam
    dsimp [E]
    rw [ellI_scale hx hy hlam]
    have harg : (lam * x + lam * y) / 2 = lam * ((x + y) / 2) := by ring
    rw [harg, Real.log_mul hlam.ne' (by linarith : (x + y) / 2 ≠ 0)]
    ring
  have hE_step : ∀ x : ℝ, 0 < x → E x 1 = (1 / 2 : ℝ) * E (2 * x / (x ^ 2 + 1)) 1 := by
    intro x hx
    have hpos : 0 < (x ^ 2 + 1) / 2 := by positivity
    have h1 := ellI_double hx zero_lt_one
    have hE2 : 2 * E x 1 = E (x * 1) ((x ^ 2 + 1 ^ 2) / 2) := by
      dsimp [E]
      rw [mul_sub, h1]
      have harg : (x * 1 + (x ^ 2 + 1 ^ 2) / 2) / 2 = ((x + 1) / 2) ^ 2 := by ring
      rw [harg, Real.log_pow]
      push_cast; ring
    have hsc := hE_scale (x * 1) ((x ^ 2 + 1 ^ 2) / 2) (((x ^ 2 + 1) / 2)⁻¹)
      (by linarith) (by positivity) (inv_pos.mpr hpos)
    have harg1 : ((x ^ 2 + 1) / 2)⁻¹ * (x * 1) = 2 * x / (x ^ 2 + 1) := by field_simp
    have harg2 : ((x ^ 2 + 1) / 2)⁻¹ * ((x ^ 2 + 1 ^ 2) / 2) = 1 := by
      have : x ^ 2 + 1 ^ 2 = x ^ 2 + 1 := by ring
      rw [this, inv_mul_cancel₀ hpos.ne']
    rw [harg1, harg2] at hsc
    linarith
  have hE_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → |E x 1| ≤ Real.pi * (-Real.log x) := by
    intro x hx hx1
    have hI_lo : Real.pi * Real.log x ≤ ellI x 1 := by
      unfold ellI
      have h1 : Real.pi * Real.log x = ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.log (x ^ 2) := by
        rw [intervalIntegral.integral_const, Real.log_pow]
        simp only [sub_zero, smul_eq_mul]; push_cast; ring
      rw [h1]
      refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
        ((Continuous.log (by fun_prop) (fun θ => (pos_quad hx zero_lt_one θ).ne')).intervalIntegrable _ _)
        fun θ _ => Real.log_le_log (sq_pos_of_pos hx) ?_
      have hcs := Real.cos_sq_add_sin_sq θ
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
    have hI_hi : ellI x 1 ≤ 0 := by
      unfold ellI
      calc
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.log (x ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2)
          ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (0 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by positivity)
              ((Continuous.log (by fun_prop) (fun θ => (pos_quad hx zero_lt_one θ).ne')).intervalIntegrable (μ := volume) _ _)
              intervalIntegrable_const fun θ _ => ?_
            refine Real.log_nonpos (pos_quad hx zero_lt_one θ).le ?_
            have hcs := Real.cos_sq_add_sin_sq θ
            have hx2 : x ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
        _ = 0 := by simp
    have hL_lo : Real.pi * Real.log x ≤ Real.pi * Real.log ((x + 1) / 2) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) Real.pi_pos.le
    have hL_hi : Real.pi * Real.log ((x + 1) / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (Real.log_nonpos (by linarith) (by linarith))
    dsimp [E]
    rw [abs_le]
    constructor <;> linarith
  have hE_zero_le1 : ∀ x : ℝ, 0 < x → x ≤ 1 → E x 1 = 0 := by
    intro x hx hx1
    let seq : ℕ → ℝ := Nat.rec x (fun _ y => 2 * y / (y ^ 2 + 1))
    have hseq : ∀ n, x ≤ seq n ∧ seq n ≤ 1 ∧ E x 1 = (1 / 2 : ℝ) ^ n * E (seq n) 1 := by
      intro n
      induction n with
      | zero => exact ⟨le_rfl, hx1, by simp [seq]⟩
      | succ n ih =>
        obtain ⟨hlo, hhi, heq⟩ := ih
        have hy_pos : 0 < seq n := lt_of_lt_of_le hx hlo
        have hden : 0 < (seq n) ^ 2 + 1 := by positivity
        have hlo' : seq n ≤ 2 * seq n / ((seq n) ^ 2 + 1) := by
          rw [le_div_iff₀ hden]
          nlinarith [sq_nonneg (seq n)]
        have hhi' : 2 * seq n / ((seq n) ^ 2 + 1) ≤ 1 := by
          rw [div_le_one hden]
          nlinarith [sq_nonneg (seq n - 1)]
        refine ⟨hlo.trans hlo', hhi', ?_⟩
        change E x 1 = (1 / 2 : ℝ) ^ (n + 1) * E (2 * seq n / ((seq n) ^ 2 + 1)) 1
        rw [heq, hE_step (seq n) hy_pos, pow_succ]
        ring
    have habs_le : ∀ n : ℕ, |E x 1| ≤ (1 / 2 : ℝ) ^ n * (Real.pi * (-Real.log x)) := by
      intro n
      obtain ⟨hlo, hhi, heq⟩ := hseq n
      rw [heq, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) n)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) n)
      have hb := hE_bound (seq n) (lt_of_lt_of_le hx hlo) hhi
      have hlog : Real.log x ≤ Real.log (seq n) := Real.log_le_log hx hlo
      nlinarith [Real.pi_pos]
    have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (Real.pi * (-Real.log x))) atTop (𝓝 0) := by
      have ht0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have ht1 := ht0.mul_const (Real.pi * (-Real.log x))
      rwa [zero_mul] at ht1
    have hle0 : |E x 1| ≤ 0 := ge_of_tendsto' ht habs_le
    exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  have hE_zero : E a c = 0 := by
    rcases le_total a c with hac | hca
    · rw [← hE_scale a c c⁻¹ ha hc (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
      exact hE_zero_le1 (c⁻¹ * a) (mul_pos (inv_pos.mpr hc) ha)
        (by rw [inv_mul_le_iff₀ hc]; linarith)
    · have hsym : E a c = E c a := by dsimp [E]; rw [ellI_symm, add_comm]
      rw [hsym, ← hE_scale c a a⁻¹ hc ha (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
      exact hE_zero_le1 (a⁻¹ * c) (mul_pos (inv_pos.mpr ha) hc)
        (by rw [inv_mul_le_iff₀ ha]; linarith)
  dsimp [E] at hE_zero
  linarith

private lemma g_pos {b : ℝ} (hb : 0 < b) (ψ : ℝ) : 0 < g b ψ := by
  unfold g
  have h1 : 0 < Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2 := by
    have := pos_quad (inv_pos.mpr hb) zero_lt_one ψ
    have heq : (b⁻¹) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2 =
        Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2 := by field_simp
    linarith
  have h2 : 0 < Real.sqrt (b ^ 4 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by
    apply Real.sqrt_pos.mpr
    have := pos_quad (sq_pos_of_pos hb) zero_lt_one ψ
    have heq : (b ^ 2) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2 =
        b ^ 4 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2 := by ring
    linarith
  exact one_div_pos.mpr (mul_pos h1 h2)

private lemma g_cont {b : ℝ} (hb : 0 < b) : Continuous (g b) := by
  unfold g
  have h1 : Continuous (fun ψ => Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2) := by fun_prop
  have h2 : Continuous (fun ψ => Real.sqrt (b ^ 4 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2)) := by fun_prop
  refine continuous_const.div (h1.mul h2) fun ψ => ?_
  have hp := g_pos hb ψ
  unfold g at hp
  exact (one_div_pos.mp hp).ne'

private lemma divD_nonneg {b : ℝ} (hb : 0 < b) : 0 ≤ divD b := by
  unfold divD
  let m : ℝ := (2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ
  have hm_pos : 0 < m := by
    dsimp [m]
    refine mul_pos (div_pos (by norm_num) Real.pi_pos) ?_
    exact intervalIntegral.integral_pos (by positivity) (g_cont hb).continuousOn
      (fun ψ _ => (g_pos hb ψ).le) ⟨0, ⟨le_rfl, by positivity⟩, g_pos hb 0⟩
  have hle : ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.log (g b ψ) ≤
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.log m + g b ψ / m - 1) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((Continuous.log (g_cont hb) (fun ψ => (g_pos hb ψ).ne')).intervalIntegrable _ _)
      ((continuous_const.add ((g_cont hb).div_const m) |>.sub continuous_const).intervalIntegrable _ _)
      fun ψ _ => ?_
    have hlog := Real.log_le_sub_one_of_pos (div_pos (g_pos hb ψ) hm_pos)
    rw [Real.log_div (g_pos hb ψ).ne' hm_pos.ne'] at hlog
    linarith
  have heval : ∫ ψ in (0 : ℝ)..(Real.pi / 2), (Real.log m + g b ψ / m - 1) =
      (Real.pi / 2) * Real.log m := by
    have h1 : (fun ψ => Real.log m + g b ψ / m - 1) = fun ψ => (Real.log m - 1) + (1 / m) * g b ψ := by
      ext ψ; ring
    rw [h1, intervalIntegral.integral_add intervalIntegrable_const ((g_cont hb).intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul]
    have hmg : ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ = (Real.pi / 2) * m := by
      dsimp [m]; field_simp [Real.pi_ne_zero]
    rw [hmg]
    field_simp [hm_pos.ne']
    ring
  rw [heval] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (div_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).le
  have hsimp : 2 / Real.pi * (Real.pi / 2 * Real.log m) = Real.log m := by
    field_simp [Real.pi_ne_zero]
  rw [hsimp] at hmul
  linarith

private lemma mean_log_g {b : ℝ} (hb : 0 < b) :
    (2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.log (g b ψ) =
      -Real.log ((1 + b) ^ 2 * (1 + b ^ 2) / (8 * b ^ 2)) := by
  have hcongr : ∀ ψ : ℝ, Real.log (g b ψ) =
      -Real.log ((b⁻¹) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2) -
      (1 / 2 : ℝ) * Real.log ((b ^ 2) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2) := by
    intro ψ
    unfold g
    have hp1 : 0 < (b⁻¹) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2 :=
      pos_quad (inv_pos.mpr hb) zero_lt_one ψ
    have hp2 : 0 < (b ^ 2) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2 :=
      pos_quad (sq_pos_of_pos hb) zero_lt_one ψ
    have heq1 : Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2 =
        (b⁻¹) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2 := by field_simp
    have heq2 : b ^ 4 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2 =
        (b ^ 2) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2 := by ring
    rw [heq1, heq2, one_div, Real.log_inv, Real.log_mul hp1.ne' (Real.sqrt_pos.mpr hp2).ne',
      Real.log_sqrt hp2.le]
    ring
  simp_rw [hcongr]
  have hi1 : IntervalIntegrable (fun ψ => -Real.log ((b⁻¹) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2))
      volume 0 (Real.pi / 2) :=
    (Continuous.neg (Continuous.log (by fun_prop) (fun ψ => (pos_quad (inv_pos.mpr hb) zero_lt_one ψ).ne'))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ψ => (1 / 2 : ℝ) * Real.log ((b ^ 2) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2))
      volume 0 (Real.pi / 2) :=
    (continuous_const.mul (Continuous.log (by fun_prop) (fun ψ => (pos_quad (sq_pos_of_pos hb) zero_lt_one ψ).ne'))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul]
  have hE1 : ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.log ((b⁻¹) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2) =
      Real.pi * Real.log ((b⁻¹ + 1) / 2) := ellI_eq (inv_pos.mpr hb) zero_lt_one
  have hE2 : ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.log ((b ^ 2) ^ 2 * Real.cos ψ ^ 2 + 1 ^ 2 * Real.sin ψ ^ 2) =
      Real.pi * Real.log ((b ^ 2 + 1) / 2) := ellI_eq (sq_pos_of_pos hb) zero_lt_one
  rw [hE1, hE2]
  have hcomb : (2 / Real.pi) * (-(Real.pi * Real.log ((b⁻¹ + 1) / 2)) -
      (1 / 2 : ℝ) * (Real.pi * Real.log ((b ^ 2 + 1) / 2))) =
      -(2 * Real.log ((b⁻¹ + 1) / 2) + Real.log ((b ^ 2 + 1) / 2)) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hcomb]
  congr 1
  have h1 : 0 < (b⁻¹ + 1) / 2 := by positivity
  have h2 : 0 < (b ^ 2 + 1) / 2 := by positivity
  have halg : ((b⁻¹ + 1) / 2) ^ 2 * ((b ^ 2 + 1) / 2) = (1 + b) ^ 2 * (1 + b ^ 2) / (8 * b ^ 2) := by
    field_simp [hb.ne']; ring
  rw [← halg, Real.log_mul (sq_pos_of_pos h1).ne' h2.ne', Real.log_pow]
  push_cast; ring

private lemma mean_g_tan_sub {b : ℝ} (hb : 0 < b) :
    ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ =
      b ^ 2 * ∫ t in (0 : ℝ)..1, Real.sqrt (1 + t ^ 2) *
        (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
         1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2))) := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((g_cont hb).intervalIntegrable (μ := volume) 0 (Real.pi / 4))
    ((g_cont hb).intervalIntegrable (μ := volume) (Real.pi / 4) (Real.pi / 2))).symm
  rw [hsplit]
  have hpart1 : ∫ ψ in (0 : ℝ)..(Real.pi / 4), g b ψ =
      b ^ 2 * ∫ t in (0 : ℝ)..1, Real.sqrt (1 + t ^ 2) *
        (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2))) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := 1) (f := Real.arctan) (f' := fun t => 1 / (1 + t ^ 2))
      (g := g b)
      (fun t _ => Real.hasDerivAt_arctan t)
      (continuous_const.div (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2) (fun t => by positivity)).continuousOn
      (g_cont hb)
    simp only [Real.arctan_zero, Real.arctan_one] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    congr 1; ext t
    unfold g
    simp only [Function.comp_apply]
    rw [Real.cos_arctan, Real.sin_arctan]
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hsq1t : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1t
    have hsq_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1t.le
    have hden1 : (1 / Real.sqrt (1 + t ^ 2)) ^ 2 / b ^ 2 + (t / Real.sqrt (1 + t ^ 2)) ^ 2 =
        (1 + b ^ 2 * t ^ 2) / (b ^ 2 * (1 + t ^ 2)) := by
      field_simp [hsq1t.ne', hb.ne']; exact hsq_sq.symm
    have hden2 : Real.sqrt (b ^ 4 * (1 / Real.sqrt (1 + t ^ 2)) ^ 2 + (t / Real.sqrt (1 + t ^ 2)) ^ 2) =
        Real.sqrt (b ^ 4 + t ^ 2) / Real.sqrt (1 + t ^ 2) := by
      have hin : b ^ 4 * (1 / Real.sqrt (1 + t ^ 2)) ^ 2 + (t / Real.sqrt (1 + t ^ 2)) ^ 2 =
          (b ^ 4 + t ^ 2) / (1 + t ^ 2) := by
        field_simp [hsq1t.ne']; exact hsq_sq.symm
      rw [hin, Real.sqrt_div (by positivity)]
    rw [hden1, hden2]
    have hA : 0 < 1 + b ^ 2 * t ^ 2 := by positivity
    have hB : 0 < Real.sqrt (b ^ 4 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hb.ne', h1t.ne', hsq1t.ne', hA.ne', hB.ne']
  have hpart2 : ∫ ψ in (Real.pi / 4)..(Real.pi / 2), g b ψ =
      b ^ 2 * ∫ t in (0 : ℝ)..1, Real.sqrt (1 + t ^ 2) *
        (1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2))) := by
    have hrefl := intervalIntegral.integral_comp_sub_left (g b) (Real.pi / 2)
      (a := 0) (b := Real.pi / 4)
    have hpi4 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    simp only [sub_zero, hpi4] at hrefl
    rw [← hrefl]
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := 1) (f := Real.arctan) (f' := fun t => 1 / (1 + t ^ 2))
      (g := fun ψ => g b (Real.pi / 2 - ψ))
      (fun t _ => Real.hasDerivAt_arctan t)
      (continuous_const.div (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2) (fun t => by positivity)).continuousOn
      ((g_cont hb).comp (continuous_const.sub continuous_id))
    simp only [Real.arctan_zero, Real.arctan_one] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    congr 1; ext t
    unfold g
    simp only [Function.comp_apply, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    rw [Real.cos_arctan, Real.sin_arctan]
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hsq1t : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr h1t
    have hsq_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt h1t.le
    have hden1 : (t / Real.sqrt (1 + t ^ 2)) ^ 2 / b ^ 2 + (1 / Real.sqrt (1 + t ^ 2)) ^ 2 =
        (b ^ 2 + t ^ 2) / (b ^ 2 * (1 + t ^ 2)) := by
      field_simp [hsq1t.ne', hb.ne']; rw [hsq_sq]; ring
    have hden2 : Real.sqrt (b ^ 4 * (t / Real.sqrt (1 + t ^ 2)) ^ 2 + (1 / Real.sqrt (1 + t ^ 2)) ^ 2) =
        Real.sqrt (1 + b ^ 4 * t ^ 2) / Real.sqrt (1 + t ^ 2) := by
      have hin : b ^ 4 * (t / Real.sqrt (1 + t ^ 2)) ^ 2 + (1 / Real.sqrt (1 + t ^ 2)) ^ 2 =
          (1 + b ^ 4 * t ^ 2) / (1 + t ^ 2) := by
        field_simp [hsq1t.ne']; rw [hsq_sq]; ring
      rw [hin, Real.sqrt_div (by positivity)]
    rw [hden1, hden2]
    have hA : 0 < b ^ 2 + t ^ 2 := by positivity
    have hB : 0 < Real.sqrt (1 + b ^ 4 * t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hb.ne', h1t.ne', hsq1t.ne', hA.ne', hB.ne']
  rw [hpart1, hpart2, ← mul_add]
  congr 1
  have hi1 : IntervalIntegrable (fun t : ℝ => Real.sqrt (1 + t ^ 2) *
      (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)))) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine (Real.continuous_sqrt.comp (by fun_prop)).mul (continuous_const.div ?_ fun t => ?_)
    · exact (by fun_prop : Continuous fun t : ℝ => 1 + b ^ 2 * t ^ 2).mul
        (Real.continuous_sqrt.comp (by fun_prop))
    · exact (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))).ne'
  have hi2 : IntervalIntegrable (fun t : ℝ => Real.sqrt (1 + t ^ 2) *
      (1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2)))) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine (Real.continuous_sqrt.comp (by fun_prop)).mul (continuous_const.div ?_ fun t => ?_)
    · exact (by fun_prop : Continuous fun t : ℝ => b ^ 2 + t ^ 2).mul
        (Real.continuous_sqrt.comp (by fun_prop))
    · exact (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))).ne'
  rw [← intervalIntegral.integral_add hi1 hi2]
  congr 1; ext t; ring

theorem H3_proof :
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ divD b) ∧
    IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * divD b) volume 0 1 ∧
    (∫ b in (0 : ℝ)..1, 6 * b ^ 5 * divD b) ≤
      12 / Real.pi * (∫ b in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        b ^ 5 * (1 + b) ^ 2 * (1 + b ^ 2) * Real.sqrt (1 + t ^ 2) / 8 *
          (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
           1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2)))) - 1 := by
  let F (b : ℝ) : ℝ :=
    ∫ t in (0 : ℝ)..1,
      b ^ 5 * (1 + b) ^ 2 * (1 + b ^ 2) * Real.sqrt (1 + t ^ 2) / 8 *
        (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
         1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2)))
  have hpt_le : ∀ b ∈ Set.Ioo (0 : ℝ) 1, 6 * b ^ 5 * divD b ≤ (12 / Real.pi) * F b - 6 * b ^ 5 := by
    intro b hb
    have hb0 : 0 < b := hb.1
    unfold divD
    rw [mean_log_g hb0, sub_neg_eq_add]
    have hm_pos : 0 < (2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ :=
      mul_pos (div_pos (by norm_num) Real.pi_pos)
        (intervalIntegral.integral_pos (by positivity) (g_cont hb0).continuousOn
          (fun ψ _ => (g_pos hb0 ψ).le) ⟨0, ⟨le_rfl, by positivity⟩, g_pos hb0 0⟩)
    have hf_pos : 0 < (1 + b) ^ 2 * (1 + b ^ 2) / (8 * b ^ 2) := by positivity
    rw [← Real.log_mul hm_pos.ne' hf_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hm_pos hf_pos)
    have hprod : (2 / Real.pi * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ) *
        ((1 + b) ^ 2 * (1 + b ^ 2) / (8 * b ^ 2)) =
        (2 / Real.pi) * ((1 + b) ^ 2 * (1 + b ^ 2) / 8) *
          ∫ t in (0 : ℝ)..1, Real.sqrt (1 + t ^ 2) *
            (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
             1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2))) := by
      rw [mean_g_tan_sub hb0]
      field_simp [hb0.ne', Real.pi_ne_zero]
    have h6 : 6 * b ^ 5 * ((2 / Real.pi * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ) *
        ((1 + b) ^ 2 * (1 + b ^ 2) / (8 * b ^ 2)) - 1) = (12 / Real.pi) * F b - 6 * b ^ 5 := by
      rw [hprod]
      dsimp [F]
      have hpull : 6 * b ^ 5 * (2 / Real.pi * ((1 + b) ^ 2 * (1 + b ^ 2) / 8) *
          ∫ t in (0 : ℝ)..1, Real.sqrt (1 + t ^ 2) *
            (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
             1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2)))) =
          (12 / Real.pi) * ∫ t in (0 : ℝ)..1,
            b ^ 5 * (1 + b) ^ 2 * (1 + b ^ 2) * Real.sqrt (1 + t ^ 2) / 8 *
              (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
               1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2))) := by
        rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1; ext t; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (pow_nonneg hb0.le 5))
    linarith
  have hF_bound : ∀ b ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ F b ∧ F b ≤ 4 := by
    intro b hb
    have hb0 : 0 < b := hb.1
    have hb1 : b < 1 := hb.2
    dsimp [F]
    have hcont_t : ContinuousOn (fun t : ℝ =>
        b ^ 5 * (1 + b) ^ 2 * (1 + b ^ 2) * Real.sqrt (1 + t ^ 2) / 8 *
          (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
           1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2)))) (Set.Icc 0 1) := by
      refine Continuous.continuousOn ?_
      refine ((continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))).div_const 8).mul ?_
      refine Continuous.add ?_ ?_
      · exact continuous_const.div ((by fun_prop : Continuous fun t : ℝ => 1 + b ^ 2 * t ^ 2).mul
          (Real.continuous_sqrt.comp (by fun_prop))) (fun t => (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))).ne')
      · exact continuous_const.div ((by fun_prop : Continuous fun t : ℝ => b ^ 2 + t ^ 2).mul
          (Real.continuous_sqrt.comp (by fun_prop))) (fun t => (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))).ne')
    constructor
    · refine intervalIntegral.integral_nonneg (by norm_num) fun t _ => by positivity
    · have hle4 : ∫ t in (0 : ℝ)..1,
          b ^ 5 * (1 + b) ^ 2 * (1 + b ^ 2) * Real.sqrt (1 + t ^ 2) / 8 *
            (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
             1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2))) ≤
          ∫ _ in (0 : ℝ)..1, (4 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (hcont_t.intervalIntegrable_of_Icc (by norm_num)) intervalIntegrable_const fun t ht => ?_
        have hsqt : Real.sqrt (1 + t ^ 2) ≤ 2 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by norm_num, by nlinarith [ht.1, ht.2]⟩
        have hpref : b ^ 5 * (1 + b) ^ 2 * (1 + b ^ 2) * Real.sqrt (1 + t ^ 2) / 8 ≤ 2 * b ^ 5 := by
          have hb5 : 0 ≤ b ^ 5 := pow_nonneg hb0.le 5
          have h1b : (1 + b) ^ 2 ≤ 4 := by nlinarith
          have h1b2 : 1 + b ^ 2 ≤ 2 := by nlinarith
          have hmul1 : (1 + b) ^ 2 * (1 + b ^ 2) ≤ 8 := by nlinarith
          have hmul2 : (1 + b) ^ 2 * (1 + b ^ 2) * Real.sqrt (1 + t ^ 2) ≤ 16 := by
            nlinarith [Real.sqrt_nonneg (1 + t ^ 2)]
          nlinarith
        have hterm1 : 1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) ≤ 1 / b ^ 2 := by
          refine one_div_le_one_div_of_le (sq_pos_of_pos hb0) ?_
          have h1 : 1 ≤ 1 + b ^ 2 * t ^ 2 := by nlinarith [sq_nonneg b, sq_nonneg t]
          have h2 : b ^ 2 ≤ Real.sqrt (b ^ 4 + t ^ 2) := by
            rw [Real.le_sqrt (sq_nonneg b) (by positivity)]
            nlinarith [sq_nonneg t]
          nlinarith [sq_nonneg b]
        have hterm2 : 1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2)) ≤ 1 / b ^ 2 := by
          refine one_div_le_one_div_of_le (sq_pos_of_pos hb0) ?_
          have h1 : b ^ 2 ≤ b ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
          have h2 : 1 ≤ Real.sqrt (1 + b ^ 4 * t ^ 2) := by
            rw [Real.le_sqrt zero_le_one (by positivity)]
            nlinarith [sq_nonneg (b ^ 2), sq_nonneg t]
          nlinarith [sq_nonneg b]
        have hb3 : b ^ 5 * (2 / b ^ 2) = 2 * b ^ 3 := by field_simp [hb0.ne']
        have hb3_le : b ^ 3 ≤ 1 := by nlinarith [sq_nonneg b]
        have hsum_pos : 0 ≤ 1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
            1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2)) := by positivity
        have hstep1 : b ^ 5 * (1 + b) ^ 2 * (1 + b ^ 2) * Real.sqrt (1 + t ^ 2) / 8 *
            (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
             1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2))) ≤
            (2 * b ^ 5) * (2 / b ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_right hpref hsum_pos
          have hsum_le : 1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
              1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2)) ≤ 2 / b ^ 2 := by
            have hadd : 1 / b ^ 2 + 1 / b ^ 2 = 2 / b ^ 2 := by ring
            linarith
          have h2 := mul_le_mul_of_nonneg_left hsum_le
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hb0.le 5))
          exact h1.trans h2
        have hstep2 : (2 * b ^ 5) * (2 / b ^ 2) = 4 * b ^ 3 := by field_simp [hb0.ne']; ring
        linarith
      simpa using hle4
  have hF_meas : Measurable F := by
    let K : ℝ × ℝ → ℝ := fun p =>
      p.1 ^ 5 * (1 + p.1) ^ 2 * (1 + p.1 ^ 2) * Real.sqrt (1 + p.2 ^ 2) / 8 *
        (1 / ((1 + p.1 ^ 2 * p.2 ^ 2) * Real.sqrt (p.1 ^ 4 + p.2 ^ 2)) +
         1 / ((p.1 ^ 2 + p.2 ^ 2) * Real.sqrt (1 + p.1 ^ 4 * p.2 ^ 2)))
    have hK : Measurable K := by unfold K; fun_prop
    have heq : F = fun b => ∫ t in Set.Ioc (0 : ℝ) 1, K (b, t) := by
      ext b; dsimp [F, K]; rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [heq]
    exact StronglyMeasurable.integral_prod_right' hK.stronglyMeasurable |>.measurable
  have hF_int : IntervalIntegrable F volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    refine Integrable.mono' (g := fun _ : ℝ => (4 : ℝ))
      (integrableOn_const (by simp)) hF_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    rw [Real.norm_of_nonneg (hF_bound b hb).1]
    exact (hF_bound b hb).2
  have hdiv_meas : Measurable divD := by
    let G : ℝ × ℝ → ℝ := fun p => g p.1 p.2
    have hG : Measurable G := by unfold G g; fun_prop
    have h1 : Measurable (fun b => ∫ ψ in Set.Ioc (0 : ℝ) (Real.pi / 2), G (b, ψ)) :=
      (StronglyMeasurable.integral_prod_right' hG.stronglyMeasurable).measurable
    have h2 : Measurable (fun b => ∫ ψ in Set.Ioc (0 : ℝ) (Real.pi / 2), Real.log (G (b, ψ))) :=
      (StronglyMeasurable.integral_prod_right' (Real.measurable_log.comp hG).stronglyMeasurable).measurable
    have heq : divD = fun b => Real.log ((2 / Real.pi) * ∫ ψ in Set.Ioc (0 : ℝ) (Real.pi / 2), G (b, ψ)) -
        (2 / Real.pi) * ∫ ψ in Set.Ioc (0 : ℝ) (Real.pi / 2), Real.log (G (b, ψ)) := by
      ext b; unfold divD; dsimp [G]
      rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity)]
    rw [heq]
    exact (Real.measurable_log.comp (measurable_const.mul h1)).sub (measurable_const.mul h2)
  have hdiv_int : IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * divD b) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    refine Integrable.mono' (g := fun _ : ℝ => (12 / Real.pi) * 4)
      (integrableOn_const (by simp))
      (((measurable_const.mul (measurable_id.pow_const 5)).mul hdiv_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    have hnn : 0 ≤ 6 * b ^ 5 * divD b :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hb.1.le 5)) (divD_nonneg hb.1)
    rw [Real.norm_of_nonneg hnn]
    have h1 := hpt_le b hb
    have h2 := (hF_bound b hb).2
    have h3 : 0 ≤ 6 * b ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hb.1.le 5)
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 12) Real.pi_pos]
  refine ⟨fun b hb => divD_nonneg hb.1, hdiv_int, ?_⟩
  have hwt : ∫ b in (0 : ℝ)..1, (6 * b ^ 5 : ℝ) = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hmono : ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * divD b ≤
      ∫ b in (0 : ℝ)..1, ((12 / Real.pi) * F b - 6 * b ^ 5) := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hdiv_int)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
        ((hF_int.const_mul (12 / Real.pi)).sub ((continuous_pow 5 |>.const_mul (6 : ℝ)).intervalIntegrable 0 1)))
      measurableSet_Ioo hpt_le
  have hrhs : ∫ b in (0 : ℝ)..1, ((12 / Real.pi) * F b - 6 * b ^ 5) =
      12 / Real.pi * (∫ b in (0 : ℝ)..1, F b) - 1 := by
    rw [intervalIntegral.integral_sub (hF_int.const_mul (12 / Real.pi))
        ((continuous_pow 5 |>.const_mul (6 : ℝ)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hwt]
  linarith


end OMA.P_mo_481060_R2_H1_R1_H3

theorem OMA.solution : OMA.R_mo_481060_R2_H1_R1.H3 :=
  OMA.P_mo_481060_R2_H1_R1_H3.H3_proof
