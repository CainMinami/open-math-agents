import OMAStatements.S_mo_255238
import Mathlib

open Set Complex Metric MvPolynomial OMA.S_mo_255238

noncomputable section

private def circle : Set ℂ := sphere 0 (1/2)

private def chart (w : ℂ) : ℂ := (2*I)/(1-w)-I

private def coord (z : ℂ) : ℂ := 1-(2*I)/(z+I)

private def frequency (r : ℝ) : ℂ := 2*I*r

variable {w : ℂ}
lemma circle_norm (hw : w ∈ circle) : ‖w‖ = 1/2 := by
  simpa [circle] using hw

lemma circle_ne (hw : w ∈ circle) : w ≠ 0 := by
  rintro rfl; norm_num [circle] at hw

lemma avoid_pole (hw : w ∈ circle) : 1-w ≠ 0 := by
  rw [sub_ne_zero];rintro rfl;norm_num [circle] at hw

lemma null (w : ℂ) : chart w + I = 2*I/(1-w) :=
  sub_add_cancel _ _

lemma coord_chart (w : ℂ) : coord (chart w) = w := by
  rw [coord, null, div_div_cancel₀ (mul_ne_zero (by norm_num) I_ne_zero), sub_sub_cancel]

lemma chart_sq (hw : w ∈ circle) :
    (chart w)^2+1 = -(4*w)/(1-w)^2 := by
  unfold chart
  field_simp [avoid_pole hw]
  ring_nf
  simp only [I_sq]; ring

lemma chart_deriv (hw : w ∈ circle) :
    HasDerivAt chart (2*I/(1-w)^2) w := by
  have hd : HasDerivAt (fun v : ℂ => 1-v) (-1) w :=
    (hasDerivAt_id w).const_sub (1 : ℂ)
  unfold chart
  simpa using (((hasDerivAt_const w (2*I : ℂ)).fun_div hd (avoid_pole hw)).sub_const I)

lemma rotation_deriv (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (a * s)) (a * exp (a * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id (t:ℂ)).const_mul a).comp_ofReal.cexp

lemma rotate_mem (r : ℝ) (hw : w ∈ circle) (t : ℝ) :
    w * exp (frequency r * t) ∈ circle := by
  rw [circle, mem_sphere, dist_zero_right, norm_mul, circle_norm hw, norm_exp]
  simp [frequency, mul_re, mul_im]

lemma orbit_deriv (r : ℝ) (hw : w ∈ circle) (t : ℝ) :
    let z := fun s : ℝ => chart (w * exp (frequency r * s))
    HasDerivAt z (r*((z t)^2+1)) t := by
  have hv := rotate_mem r hw t
  convert! (chart_deriv hv).comp t ((rotation_deriv (frequency r) t).const_mul w) using 1
  rw [mul_left_comm w, chart_sq hv, frequency]
  ring_nf
  simp only [I_sq]; ring

/-- Uniqueness on the compact image identifies every return with a full rotation. -/
lemma return_rotation (hc : IsCompact (chart '' circle)) (r τ : ℝ) (u : ℝ → ℂ)
    (hu : ∀ t, HasDerivAt u (r*((u t)^2+1)) t)
    (hm : ∀ t, u t ∈ chart '' circle)
    (hper : u τ = u 0) :
    exp (frequency r * τ) = 1 := by
  obtain ⟨w, hw, he⟩ := hm 0
  let v := fun z : ℂ => (r : ℂ)*(z^2+1)
  have hd : ContDiff ℝ 1 v := by unfold v; fun_prop
  obtain ⟨_, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hd.locallyLipschitz.locallyLipschitzOn
  have eq := ODE_solution_unique_univ (v := fun _ => v) (s := fun _ => chart '' circle)
    (g := fun t => chart (w * exp (frequency r * t))) (fun _ => hl)
    (fun t => ⟨hu t, hm t⟩) (fun t => ⟨orbit_deriv r hw t, _, rotate_mem r hw t, rfl⟩)
    (t₀ := 0) (by simpa using he.symm)
  rw [← he, congrFun eq τ] at hper
  apply mul_left_cancel₀ (circle_ne hw)
  simpa only [coord_chart, mul_one] using congrArg coord hper

lemma period_multiple {r τ : ℝ} (h : exp (frequency r * τ) = 1) :
    ∃ m : ℤ, r*τ = Real.pi * m := by
  obtain ⟨m, hm⟩ := exp_eq_one_iff.mp h
  have hi := congrArg im hm
  refine ⟨m, ?_⟩
  simp [frequency, mul_im, mul_re] at hi
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_255238.main := by
  let P : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + 1
  let Q : MvPolynomial (Fin 2) ℝ := C (Real.sqrt 2) * (X 1 ^ 2 + 1)
  let C := chart '' circle
  have evalP (z : ℂ × ℂ) : complexEval P z = z.1^2+1 := by
    simp [P, complexEval]
  have evalQ (z : ℂ × ℂ) : complexEval Q z = ((Real.sqrt 2 : ℝ) : ℂ) * (z.2^2+1) := by
    simp [Q, complexEval, show (1 : Fin 2) ≠ 0 by decide]
  have hC : IsCompact C := by
    exact (isCompact_sphere (0 : ℂ) (1/2)).image_of_continuousOn
      fun _ hw => (chart_deriv hw).continuousAt.continuousWithinAt
  have nonempty : C.Nonempty := by
    refine ⟨chart (1/2), 1/2, ?_, rfl⟩
    norm_num [circle,norm_div]
  refine ⟨P, Q, C ×ˢ C, nonempty.prod nonempty, hC.prod hC, ?_, ?_, ?_⟩
  · rintro z ⟨⟨w, hw, hwz⟩, ⟨v, hv, hvz⟩⟩
    let u : ℝ → ℂ × ℂ := fun t =>
      (chart (w*exp (frequency 1*t)), chart (v*exp (frequency (Real.sqrt 2)*t)))
    refine ⟨u, Prod.ext (by simpa [u] using hwz) (by simpa [u] using hvz), ?_, ?_⟩
    · intro t
      rw [evalP, evalQ]
      exact ⟨by simpa using orbit_deriv 1 hw t, orbit_deriv (Real.sqrt 2) hv t⟩
    · intro t
      exact ⟨⟨_, rotate_mem 1 hw t, rfl⟩, ⟨_, rotate_mem (Real.sqrt 2) hv t, rfl⟩⟩
  · rintro z ⟨⟨w, hw, h⟩, _⟩
    left
    rw [evalP, ← h, chart_sq hw]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (circle_ne hw))) (pow_ne_zero _ (avoid_pole hw))
  · rintro u hu hmem ⟨τ, hτ, hper⟩
    have hper' : u τ = u 0 := by simpa using hper 0
    obtain ⟨m, hm⟩ := period_multiple (return_rotation hC 1 τ (fun t => (u t).1)
      (fun t => by simpa [evalP] using (hu t).1) (fun t => (hmem t).1) (congrArg Prod.fst hper'))
    obtain ⟨n, hn⟩ := period_multiple (return_rotation hC (Real.sqrt 2) τ (fun t => (u t).2)
      (fun t => by simpa [evalQ] using (hu t).2) (fun t => (hmem t).2) (congrArg Prod.snd hper'))
    simp only [one_mul] at hm
    have hm0 : m ≠ 0 := by rintro rfl; simp [hτ.ne'] at hm
    refine (irrational_iff_ne_rational _).mp irrational_sqrt_two n m hm0 ?_
    apply (eq_div_iff (by exact_mod_cast hm0)).2
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [hm] at hn
    linear_combination hn


