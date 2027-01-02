import OMAStatements.S_mo_212234_c2
import Mathlib

namespace Y4BV
open OMA.S_mo_212234_c2 intervalIntegral

lemma upper (L : ℝ) (hL : 0 < L) (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (b : ℝ) :
    ∫ x in (0 : ℝ)..L, |deriv u x| ≤
      3 * (∫ x in (0 : ℝ)..L, |deriv u x - b|) + 4 / L * ∫ x in (0 : ℝ)..L, |u x| := by
  have hc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hcu : Continuous u := hu.continuous
  set V := ∫ x in (0 : ℝ)..L, |deriv u x - b| with hV
  have h1 : ∫ x in (0 : ℝ)..L, |deriv u x| ≤ V + |b| * L := by
    have : ∫ x in (0 : ℝ)..L, |deriv u x| ≤ ∫ x in (0 : ℝ)..L, (|deriv u x - b| + |b|) := by
      apply integral_mono_on hL.le (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro x _
      have := abs_add_le (deriv u x - b) b
      simpa using this
    rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)] at this
    simp at this
    linarith [mul_comm L |b|]
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) (L / 2), |b| * (L / 2) - V ≤ |u x| + |u (x + L / 2)| := by
    intro x hx
    have e : ∫ t in x..(x + L / 2), (deriv u t - b) = u (x + L / 2) - u x - b * (L / 2) := by
      rw [integral_sub (hc.intervalIntegrable _ _) (by simp),
        integral_deriv_eq_sub (fun t _ => hd t) (hc.intervalIntegrable _ _)]
      simp; ring
    have e2 : |∫ t in x..(x + L / 2), (deriv u t - b)| ≤ V := by
      refine (abs_integral_le_integral_abs (by linarith)).trans ?_
      apply integral_mono_interval hx.1 (by linarith) (by linarith [hx.2])
      · exact Filter.Eventually.of_forall fun t => abs_nonneg _
      · apply Continuous.intervalIntegrable; fun_prop
    rw [e] at e2
    have e3 : |b| * (L / 2) = |b * (L / 2)| := by rw [abs_mul, abs_of_pos (half_pos hL)]
    rw [e3]
    have a1 := abs_sub_abs_le_abs_sub (b * (L/2)) (u (x + L / 2) - u x)
    rw [abs_sub_comm (b * (L/2)) (u (x + L / 2) - u x)] at a1
    have a2 := abs_sub (u (x + L / 2)) (u x)
    linarith
  have h3 : (L / 2) * (|b| * (L / 2) - V) ≤ ∫ x in (0 : ℝ)..L, |u x| := by
    have s : ∫ x in (0 : ℝ)..L, |u x| = ∫ x in (0 : ℝ)..(L / 2), (|u x| + |u (x + L / 2)|) := by
      rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
        integral_comp_add_right (fun x => |u x|) (L / 2), zero_add, add_halves,
        integral_add_adjacent_intervals] <;>
      · apply Continuous.intervalIntegrable; fun_prop
    rw [s]
    have := integral_mono_on (half_pos hL).le (by simp) 
      (by apply Continuous.intervalIntegrable; fun_prop) h2 (μ := MeasureTheory.volume)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this
  set U := ∫ x in (0 : ℝ)..L, |u x|
  have h4 : |b| * L ≤ 2 * V + 4 / L * U := by
    have : 4 / L * ((L / 2) * (|b| * (L / 2) - V)) ≤ 4 / L * U :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have e : 4 / L * ((L / 2) * (|b| * (L / 2) - V)) = |b| * L - 2 * V := by field_simp; ring
    linarith
  linarith

lemma upper' (L : ℝ) (hL : 0 < L) (C : ℝ) (h3 : 3 ≤ C) (h4 : 4 / L ≤ C) : C ∈ admissible L := by
  intro u w hu hw hw'
  have hb : ∀ x, w x = w 0 := fun x => is_const_of_deriv_eq_zero hw hw' x 0
  simp only [hb]
  have h := upper L hL u hu (w 0)
  have p1 : 0 ≤ ∫ x in (0 : ℝ)..L, |deriv u x - w 0| :=
    integral_nonneg hL.le fun _ _ => abs_nonneg _
  have p2 : 0 ≤ ∫ x in (0 : ℝ)..L, |u x| := integral_nonneg hL.le fun _ _ => abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h3 p1, mul_le_mul_of_nonneg_right h4 p2]

lemma lower4 (L : ℝ) (hL : 0 < L) (C : ℝ) (hC : C ∈ admissible L) : 4 / L ≤ C := by
  have h := hC (fun x => x - L / 2) (fun _ => 1) (by fun_prop) (by fun_prop) (by simp)
  have hd : ∀ x : ℝ, deriv (fun x : ℝ => x - L / 2) x = 1 := by intro x; simp
  simp only [hd] at h
  have e : ∫ x in (0 : ℝ)..L, |x - L / 2| = L ^ 2 / 4 := by
    rw [← integral_add_adjacent_intervals (b := L / 2)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have e1 : ∫ x in (0 : ℝ)..(L / 2), |x - L / 2| = ∫ x in (0 : ℝ)..(L / 2), (L / 2 - x) := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le (half_pos hL).le] at hx
      simp only
      rw [abs_of_nonpos (by linarith [hx.2])]; ring
    have e2 : ∫ x in (L / 2)..L, |x - L / 2| = ∫ x in (L / 2)..L, (x - L / 2) := by
      apply integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only
      rw [abs_of_nonneg (by linarith [hx.1])]
    rw [e1, e2, integral_sub (by simp) (by simp), integral_sub (by simp) (by simp)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h
  simp at h
  rw [div_le_iff₀ hL]
  have : L * 4 ≤ L * (C * L) := by nlinarith
  exact le_of_mul_le_mul_left this hL

lemma lower1 (L : ℝ) (hL : 0 < L) (C : ℝ) (hC : C ∈ admissible L) : 1 ≤ C := by
  have key : ∀ n : ℝ, 0 < n → 1 ≤ C * (1 + 1 / n) := by
    intro n hn
    have h := hC (fun x => Real.exp (n * x)) (fun _ => 0) (by fun_prop) (by fun_prop) (by simp)
    have hd : ∀ x : ℝ, deriv (fun x : ℝ => Real.exp (n * x)) x = n * Real.exp (n * x) := by
      intro x
      have := ((hasDerivAt_id x).const_mul n).exp
      simp at this
      rw [this.deriv]; ring
    simp only [hd, sub_zero, abs_mul, abs_of_pos hn, Real.abs_exp, integral_const_mul] at h
    have pos : 0 < ∫ x in (0 : ℝ)..L, Real.exp (n * x) :=
      intervalIntegral_pos_of_pos (by apply Continuous.intervalIntegrable; fun_prop)
        (fun x => Real.exp_pos _) hL
    set I := ∫ x in (0 : ℝ)..L, Real.exp (n * x)
    have e : C * (n * I + I) = (C * (1 + 1 / n)) * (n * I) := by field_simp
    rw [e] at h
    have p : 0 < n * I := by positivity
    by_contra hh
    push Not at hh
    nlinarith
  by_contra hh
  push Not at hh
  have hC0 : 0 < C := by
    have := key 1 one_pos
    norm_num at this; linarith
  have := key (2 * C / (1 - C)) (by apply div_pos <;> linarith)
  have e : C * (1 + 1 / (2 * C / (1 - C))) = C + (1 - C) / 2 := by
    have : 1 - C ≠ 0 := by linarith
    field_simp
  rw [e] at this
  linarith

end Y4BV

theorem OMA.solution : type_of% @OMA.S_mo_212234_c2.main := by
  refine ⟨fun L hL => ⟨Y4BV.upper' L hL _ (le_max_left _ _) (le_max_right _ _), fun C hC =>
    max_le (Y4BV.lower1 L hL C hC) (Y4BV.lower4 L hL C hC)⟩, fun L hL h => ⟨Y4BV.upper' L hL _ ?_ le_rfl,
    fun C hC => Y4BV.lower4 L hL C hC⟩⟩
  rw [le_div_iff₀ hL]; linarith
