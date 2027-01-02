import OMAStatements.S_mo_239017_c2
import Mathlib

namespace P239017
open Complex Metric OMA.S_mo_239017_c2

/-- A function holomorphic in the disc with zero real part on the circle is an imaginary constant. -/
lemma const_of_re_zero (g : ℂ → ℂ) (hg : DiffContOnCl ℂ g (ball 0 1))
    (h : ∀ θ : ℝ, (g (exp (θ * I))).re = 0) :
    ∃ c : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, g z = c * I := by
  have hfr : ∀ z ∈ frontier (ball (0 : ℂ) 1), (g z).re = 0 := by
    intro z hz
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have h1 := h (arg z)
    have h2 := norm_mul_exp_arg_mul_I z
    rw [hz] at h2
    rw [ofReal_one, one_mul] at h2
    rwa [h2] at h1
  have hcl : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ closure (ball (0 : ℂ) 1) := by
    intro z hz; rwa [closure_ball _ one_ne_zero]
  have hre : ∀ z ∈ closedBall (0 : ℂ) 1, (g z).re = 0 := by
    intro z hz
    have a := norm_le_of_forall_mem_frontier_norm_le (f := fun w => exp (g w)) (C := 1) isBounded_ball
      (differentiable_exp.comp_diffContOnCl hg)
      (fun w hw => by rw [norm_exp, hfr w hw, Real.exp_zero]) (hcl z hz)
    have b := norm_le_of_forall_mem_frontier_norm_le (f := fun w => exp (-g w)) (C := 1) isBounded_ball
      (differentiable_exp.comp_diffContOnCl hg.neg)
      (fun w hw => by rw [norm_exp, neg_re, hfr w hw, neg_zero, Real.exp_zero]) (hcl z hz)
    rw [norm_exp, Real.exp_le_one_iff] at a b
    rw [neg_re] at b
    linarith
  obtain ⟨c, hc⟩ := AnalyticOnNhd.eq_re_add_const_mul_I_of_re_eq_const (c₀ := 0)
    (hg.differentiableOn.analyticOnNhd isOpen_ball)
    (fun z hz => hre z (ball_subset_closedBall hz)) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos))
  refine ⟨c, fun z hz => ?_⟩
  have : Set.EqOn g (fun _ => (c : ℂ) * I) (closure (ball 0 1)) :=
    Set.EqOn.of_subset_closure (fun z hz => by rw [hc z hz]; simp) hg.continuousOn
      continuousOn_const subset_closure subset_rfl
  exact this (hcl z hz)

lemma gam_re (θ : ℝ) (j : Fin 3) : (Gam (exp (θ * I)) j).re = trefoil θ j := by
  have e2 : exp (θ * I) ^ 2 = exp ((2 * θ : ℝ) * I) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have e3 : exp (θ * I) ^ 3 = exp ((3 * θ : ℝ) * I) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  fin_cases j
  · simp [Gam, trefoil, e2, exp_ofReal_mul_I_re, -ofReal_mul]
  · simp [Gam, trefoil, e2, exp_ofReal_mul_I_im, -ofReal_mul]
  · simp [Gam, trefoil, e3, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re, -ofReal_mul]

lemma gam_diff (j : Fin 3) : Differentiable ℂ (fun z => Gam z j) := by
  fin_cases j <;> (simp [Gam]; try fun_prop)

lemma dgam0 (z : ℂ) : HasDerivAt (fun z => Gam z 0) (1 - 4 * z) z := by
  have := (hasDerivAt_id z).sub (((hasDerivAt_id z).pow 2).const_mul 2)
  refine HasDerivAt.congr_deriv (f := fun z => Gam z _) this ?_
  simp; ring

lemma dgam1 (z : ℂ) : HasDerivAt (fun z => Gam z 1) (-I * (1 + 4 * z)) z := by
  have := ((hasDerivAt_id z).add (((hasDerivAt_id z).pow 2).const_mul 2)).const_mul (-I)
  refine HasDerivAt.congr_deriv (f := fun z => Gam z _) this ?_
  simp; ring

lemma dgam2 (z : ℂ) : HasDerivAt (fun z => Gam z 2) (-6 * I * z ^ 2) z := by
  have := ((hasDerivAt_id z).pow 3).const_mul (-2 * I)
  refine HasDerivAt.congr_deriv (f := fun z => Gam z _) this ?_
  simp; ring

end P239017

open P239017 Complex Metric OMA.S_mo_239017_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_239017_c2.main := by
  refine ⟨⟨fun j => (gam_diff j).diffContOnCl, gam_re⟩, ?_⟩
  rintro f ⟨hf, hre⟩
  have H : ∀ j, ∃ c : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, f z j - Gam z j = c * I := fun j =>
    const_of_re_zero (fun z => f z j - Gam z j) ((hf j).sub (gam_diff j).diffContOnCl)
      (fun θ => by rw [sub_re, hre, gam_re, sub_self])
  choose c hc using H
  have hc' : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, f z j = Gam z j + c j * I := fun z hz j => by
    rw [← hc j z hz]; ring
  have hd : ∀ z ∈ ball (0 : ℂ) 1, ∀ j, deriv (fun w => f w j) z = deriv (fun w => Gam w j) z := by
    intro z hz j
    have : (fun w => f w j) =ᶠ[nhds z] fun w => Gam w j + c j * I := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hc' w (ball_subset_closedBall hw) j
    rw [this.deriv_eq, deriv_add_const]
  have hs : ∀ z ∈ ball (0 : ℂ) 1,
      ∑ j, (deriv (fun w => f w j) z) ^ 2 = -16 * z - 36 * z ^ 4 := by
    intro z hz
    rw [Fin.sum_univ_three, hd z hz, hd z hz, hd z hz, (dgam0 z).deriv, (dgam1 z).deriv,
      (dgam2 z).deriv]
    linear_combination ((1 + 4 * z) ^ 2 + 36 * z ^ 4) * I_sq
  have hz : ∀ z ∈ ball (0 : ℂ) 1,
      (∑ j, (deriv (fun w => f w j) z) ^ 2 = 0 ↔ z = 0 ∨ z ^ 3 = -4 / 9) := by
    intro z hz
    rw [hs z hz]
    constructor
    · intro h
      have : z * (z ^ 3 - -4 / 9) = 0 := by linear_combination (-1 / 36) * h
      exact (mul_eq_zero.mp this).imp id sub_eq_zero.mp
    · rintro (h | h)
      · rw [h]; ring
      · linear_combination (-36 * z) * h
  refine ⟨⟨c, hc'⟩, hs, hz, fun h => ?_⟩
  have hb : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have := h _ hb
  rw [hs _ hb] at this
  norm_num at this
