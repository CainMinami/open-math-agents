import OMAStatements.S_oeis_a081760_c2
import Mathlib

open Metric Set

namespace A081760c2
open OMA.S_oeis_a081760_c2

/-- Local step: control of `f'` around `a` gives a disc in the image. -/
lemma disc {g : ℂ → ℂ} {a : ℂ} {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (hg : DifferentiableOn ℂ g (ball a ρ))
    (ha : ‖deriv g a‖ = A) (hb : ∀ z ∈ ball a ρ, ‖deriv g z‖ ≤ 2 * A) :
    ball (g a) (A * ρ / 12) ⊆ g '' closedBall a (ρ / 3) := by
  have hdiff : ∀ z ∈ ball a ρ, HasDerivAt g (deriv g z) z := fun z hz =>
    (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have haρ : a ∈ ball a ρ := mem_ball_self hρ
  have hS : ∀ z ∈ ball a ρ, ‖deriv g z - deriv g a‖ ≤ 3 * A / ρ * ‖z - a‖ := by
    intro z hz
    have hd : DifferentiableOn ℂ (fun z => deriv g z - deriv g a) (ball a ρ) :=
      (hg.deriv isOpen_ball).sub_const _
    have hm : MapsTo (fun z => deriv g z - deriv g a) (ball a ρ)
        (closedBall ((fun z => deriv g z - deriv g a) a) (3 * A)) := by
      intro w hw
      simp only [sub_self, mem_closedBall, dist_zero_right]
      calc _ ≤ ‖deriv g w‖ + ‖deriv g a‖ := norm_sub_le _ _
        _ ≤ 2 * A + A := add_le_add (hb w hw) ha.le
        _ = _ := by ring
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hz
    simpa [dist_eq_norm] using this
  have hlow : ∀ z ∈ sphere a (ρ / 3), A * ρ / 6 ≤ ‖g z - g a‖ := by
    intro z hz
    have hz' : ‖z - a‖ = ρ / 3 := by simpa [dist_eq_norm] using hz
    set w := z - a with hw
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, a + t * w ∈ ball a ρ := by
      intro t ht
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hz', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.1, ht.2]
    have hder : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => g (a + t * w) - g a - t * (deriv g a * w)) ((deriv g (a + t * w) - deriv g a) * w) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => a + (t : ℂ) * w) w t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_add a
      have h2 : HasDerivAt (fun t : ℝ => g (a + t * w)) (deriv g (a + t * w) * w) t :=
        (hdiff _ (hin t ht)).comp t h1
      have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * (deriv g a * w)) (deriv g a * w) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (deriv g a * w)
      have h4 := (h2.sub_const (g a)).sub h3
      rw [sub_mul]
      exact h4
    have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => A * ρ / 6 * t ^ 2) (A * ρ / 3 * t) t := by
      intro t
      refine ((hasDerivAt_pow 2 t).const_mul (A * ρ / 6)).congr_deriv ?_
      norm_num
      ring
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun t : ℝ => g (a + t * w) - g a - t * (deriv g a * w))
      (f' := fun t : ℝ => (deriv g (a + t * w) - deriv g a) * w) (a := 0) (b := 1)
      (B := fun t => A * ρ / 6 * t ^ 2) (B' := fun t => A * ρ / 3 * t)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp) hB
      (by
        intro t ht
        have h1 := hS _ (hin t (Ico_subset_Icc_self ht))
        rw [add_sub_cancel_left, norm_mul, hz', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
        rw [norm_mul, hz']
        calc _ ≤ 3 * A / ρ * (t * (ρ / 3)) * (ρ / 3) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = A * ρ / 3 * t := by field_simp)
      (right_mem_Icc.2 zero_le_one)
    have e : a + ((1 : ℝ) : ℂ) * w = z := by rw [hw]; push_cast; ring
    simp only [e] at key
    have h5 : ‖((1 : ℝ) : ℂ) * (deriv g a * w)‖ = A * (ρ / 3) := by simp [ha, hz']
    have h6 := norm_sub_norm_le (((1 : ℝ) : ℂ) * (deriv g a * w)) (g z - g a)
    rw [norm_sub_rev (((1 : ℝ) : ℂ) * (deriv g a * w)) (g z - g a), h5] at h6
    linarith
  have hsub : closedBall a (ρ / 3) ⊆ ball a ρ := closedBall_subset_ball (by linarith)
  have hd : DiffContOnCl ℂ g (ball a (ρ / 3)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact hg.mono hsub
  have hfreq : ∃ᶠ z in nhds a, g z ≠ g a := by
    intro h
    have h' : g =ᶠ[nhds a] fun _ => g a := h.mono fun z hz => not_not.1 hz
    have := h'.deriv_eq
    rw [deriv_const] at this
    rw [this, norm_zero] at ha
    exact hA.ne ha
  have := hd.ball_subset_image_closedBall (by positivity) hlow hfreq
  convert this using 2
  ring

/-- Landau's argument for a function holomorphic on a larger disc. -/
lemma larger {g : ℂ → ℂ} {T : ℝ} (hT : 1 < T) (hg : DifferentiableOn ℂ g (ball 0 T)) (h0 : ‖deriv g 0‖ = 1) :
    ∃ c, ball c (1 / 24) ⊆ g '' ball 0 1 := by
  have hcont : ContinuousOn (fun z : ℂ => (1 - ‖z‖) * ‖deriv g z‖) (closedBall 0 1) :=
    (by fun_prop : Continuous fun z : ℂ => 1 - ‖z‖).continuousOn.mul
      (((hg.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hT)).norm)
  obtain ⟨a, ha, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩ hcont
  have h1 : 1 ≤ (1 - ‖a‖) * ‖deriv g a‖ := by
    have := hmax (show (0 : ℂ) ∈ closedBall 0 1 by simp)
    simpa [h0] using this
  have ha1 : ‖a‖ ≤ 1 := by simpa using ha
  have hA0 := norm_nonneg (deriv g a)
  have hpos : 0 < 1 - ‖a‖ := by
    rcases (sub_nonneg.2 ha1).lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; norm_num at h1
  have hA : 0 < ‖deriv g a‖ := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; norm_num at h1
  set ρ := (1 - ‖a‖) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hball : ∀ z ∈ ball a ρ, ρ ≤ 1 - ‖z‖ := by
    intro z hz
    have h2 : ‖z - a‖ < ρ := by simpa [dist_eq_norm] using hz
    have h3 := norm_le_norm_add_norm_sub' z a
    linarith
  have hsub : ball a ρ ⊆ ball 0 1 := fun z hz => by
    have := hball z hz
    simp; linarith
  have hd := disc hρ0 hA (hg.mono (hsub.trans (ball_subset_ball hT.le))) rfl (by
    intro z hz
    have h2 := hball z hz
    have h3 := hmax (ball_subset_closedBall (hsub hz))
    have h3 : (1 - ‖z‖) * ‖deriv g z‖ ≤ (1 - ‖a‖) * ‖deriv g a‖ := h3
    have h4 : ρ * ‖deriv g z‖ ≤ (1 - ‖z‖) * ‖deriv g z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have h5 : ρ * ‖deriv g z‖ ≤ ρ * (2 * ‖deriv g a‖) := by rw [hρ] at *; linarith
    exact le_of_mul_le_mul_left h5 hρ0)
  refine ⟨g a, (ball_subset_ball ?_).trans (hd.trans (image_mono ?_))⟩
  · rw [hρ]; linarith
  · exact (closedBall_subset_ball (by linarith)).trans hsub

lemma lower : ENNReal.ofReal (1 / 24) ≤ landau := by
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun h0 => ?_
  have key : ∀ r : ℝ, 0 < r → r < 1 → ENNReal.ofReal (r / 24) ≤ R f := by
    intro r hr hr1
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hmap : ∀ z ∈ ball (0 : ℂ) (1 / r), (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      intro z hz
      have hz : ‖z‖ < 1 / r := by simpa using hz
      simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      rw [lt_div_iff₀ hr] at hz; linarith
    have hg : DifferentiableOn ℂ (fun z => f (r * z) / r) (ball 0 (1 / r)) :=
      (hf.comp (by fun_prop : DifferentiableOn ℂ (fun z => (r : ℂ) * z) _) hmap).div_const _
    have hd0 : deriv (fun z => f (r * z) / r) 0 = 1 := by
      have h1 : HasDerivAt f 1 ((r : ℂ) * 0) := by
        rw [mul_zero, ← h0]
        exact (hf.differentiableAt (isOpen_ball.mem_nhds (by simp))).hasDerivAt
      have h2 : HasDerivAt (fun z : ℂ => (r : ℂ) * z) r 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
      have h3 := (h1.comp (0 : ℂ) h2).div_const (r : ℂ)
      rw [one_mul, div_self hrc] at h3
      exact h3.deriv
    obtain ⟨c, hc⟩ := larger ((one_lt_div hr).2 hr1) hg (by rw [hd0]; simp)
    have hsub : ball ((r : ℂ) * c) (r / 24) ⊆ f '' ball 0 1 := by
      intro w hw
      have hw' : w / r ∈ ball c (1 / 24) := by
        rw [mem_ball, dist_eq_norm] at hw ⊢
        have : w / r - c = (w - r * c) / r := by field_simp
        rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_iff₀ hr]
        linarith
      obtain ⟨z, hz, he⟩ := hc hw'
      refine ⟨r * z, hmap z (ball_subset_ball ((one_lt_div hr).2 hr1).le hz), ?_⟩
      have he : f (r * z) / r = w / r := he
      field_simp at he
      exact he
    exact le_iSup_of_le (r * c) (le_iSup_of_le (r / 24) (le_iSup_of_le hsub le_rfl))
  by_contra hlt
  push Not at hlt
  have hfin : R f ≠ ⊤ := ne_top_of_lt hlt
  have h2 : (R f).toReal < 1 / 24 := (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 hlt
  have h3 : 0 ≤ (R f).toReal := ENNReal.toReal_nonneg
  obtain ⟨s, hs1, hs2⟩ := exists_between h2
  have h4 := key (24 * s) (by linarith) (by linarith)
  rw [show 24 * s / 24 = s by ring, ENNReal.ofReal_le_iff_le_toReal hfin] at h4
  linarith

noncomputable def F (z : ℂ) : ℂ := Complex.log ((1 + z) / (1 - z)) / 2

lemma re_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < ((1 + z) / (1 - z)).re := by
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have hne : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz1; simp at hz1
  have hn : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 hne
  have h2 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [Complex.normSq_apply] at h2
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hn
  simp
  nlinarith

lemma F_der {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt F ((((1 : ℂ) * (1 - z) - (1 + z) * (-1)) / (1 - z) ^ 2) / ((1 + z) / (1 - z)) / 2) z := by
  have hp := re_pos hz
  have hne : 1 - z ≠ 0 := by
    intro h; rw [h] at hp; simp at hp
  have h1 : HasDerivAt (fun z : ℂ => 1 + z) 1 z := by simpa using (hasDerivAt_id z).const_add 1
  have h2 : HasDerivAt (fun z : ℂ => 1 - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
  exact ((h1.div h2 hne).clog (Or.inl hp)).div_const 2

lemma upper : landau ≤ ENNReal.ofReal (Real.pi / 4) := by
  have hdiff : DifferentiableOn ℂ F (ball 0 1) := fun z hz => (F_der hz).differentiableAt.differentiableWithinAt
  have hder : deriv F 0 = 1 := by
    rw [(F_der (by simp)).deriv]; norm_num
  refine iInf_le_of_le F (iInf_le_of_le hdiff (iInf_le_of_le hder ?_))
  refine iSup_le fun c => iSup_le fun r => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
  have him : ∀ w ∈ F '' ball 0 1, |w.im| < Real.pi / 4 := by
    rintro w ⟨z, hz, rfl⟩
    have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_pos hz))
    have h2 : (F z).im = Complex.arg ((1 + z) / (1 - z)) / 2 := by
      rw [F, ← Complex.log_im]; simp
    rw [h2, abs_div, abs_two]; linarith
  by_contra hlt
  push Not at hlt
  have hpi := Real.pi_pos
  have hm : ∀ s : ℝ, |s| = Real.pi / 4 → c + s * Complex.I ∈ ball c r := by
    intro s hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hs]
    exact hlt
  have a1 := him _ (h (hm (Real.pi / 4) (abs_of_pos (by positivity))))
  have a2 := him _ (h (hm (-(Real.pi / 4)) (by rw [abs_neg]; exact abs_of_pos (by positivity))))
  simp at a1 a2
  rw [abs_lt] at a1 a2
  linarith [a1.2, a2.1]

lemma kot : Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) =
      (2 : ℝ) ^ (5 / 3 : ℝ) * Real.pi ^ 2 / (3 * Real.Gamma (1 / 3) ^ 3) := by
  have h1 := Real.Gamma_mul_Gamma_one_sub (1 / 6)
  have h2 := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  have h3 := Real.Gamma_mul_Gamma_add_half (1 / 6)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, show Real.pi * (1 / 6) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h1
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h2
  rw [show (1 : ℝ) / 6 + 1 / 2 = 2 / 3 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h3
  have p1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have p2 : 0 < Real.Gamma (1 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have p3 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi := Real.pi_pos
  have t1 : (2 : ℝ) ^ (5 / 3 : ℝ) = 2 * (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
  have t2 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hs3p : 0 < Real.sqrt 3 := by positivity
  set x := Real.Gamma (1 / 3)
  set y := Real.Gamma (1 / 6)
  set u := Real.Gamma (2 / 3)
  set v := Real.Gamma (5 / 6)
  set c := (2 : ℝ) ^ (2 / 3 : ℝ)
  have hv : v = 2 * Real.pi / y := by field_simp at h1 ⊢; linarith
  have h2' : x * u * Real.sqrt 3 = 2 * Real.pi := by field_simp at h2; linarith
  -- y u = x c √π, and x u √3 = 2 π
  have h4 : y * (2 * Real.pi) = x ^ 2 * c * Real.sqrt Real.pi * Real.sqrt 3 := by
    rw [← h2']
    linear_combination (x * Real.sqrt 3) * h3
  have h5 : y ^ 2 * (4 * Real.pi) = 3 * x ^ 4 * c ^ 2 := by
    have h6 : (y * (2 * Real.pi)) ^ 2 = (x ^ 2 * c * Real.sqrt Real.pi * Real.sqrt 3) ^ 2 := by rw [h4]
    have h7 : (y ^ 2 * (4 * Real.pi)) * Real.pi = (3 * x ^ 4 * c ^ 2) * Real.pi := by
      calc _ = (y * (2 * Real.pi)) ^ 2 := by ring
        _ = x ^ 4 * c ^ 2 * Real.sqrt Real.pi ^ 2 * Real.sqrt 3 ^ 2 := by rw [h6]; ring
        _ = _ := by rw [hsp, hs3]; ring
    exact mul_right_cancel₀ hpi.ne' h7
  rw [hv, t1, mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by positivity)]
  have h8 : c * y ^ 2 * Real.pi = 3 * x ^ 4 := by
    have : 4 * (c * y ^ 2 * Real.pi) = 4 * (3 * x ^ 4) := by
      calc _ = c * (y ^ 2 * (4 * Real.pi)) := by ring
        _ = 3 * x ^ 4 * c ^ 3 := by rw [h5]; ring
        _ = _ := by rw [t2]; ring
    linarith
  linear_combination (-2 * Real.pi) * h8

end A081760c2

theorem OMA.solution : type_of% @OMA.S_oeis_a081760_c2.main :=
  ⟨A081760c2.lower, A081760c2.upper, A081760c2.kot⟩
