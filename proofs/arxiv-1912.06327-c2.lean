import OMAStatements.S_arxiv_1912_06327_c2
import Mathlib

namespace W_wd00_d

theorem taylor_ub (F : ℝ → ℝ) (M : ℝ) (h1 : Differentiable ℝ F)
    (h2 : Differentiable ℝ (deriv F)) (hM : ∀ y, deriv (deriv F) y ≤ M) (x y : ℝ) :
    F y ≤ F x + deriv F x * (y - x) + M / 2 * (y - x) ^ 2 := by
  set G : ℝ → ℝ := fun t => F x + deriv F x * (t - x) + M / 2 * (t - x) ^ 2 - F t with hG
  set H : ℝ → ℝ := fun t => deriv F x + M * (t - x) - deriv F t with hH
  have hGd : ∀ t, HasDerivAt G (H t) t := by
    intro t
    have a : HasDerivAt (fun t : ℝ => t - x) 1 t := (hasDerivAt_id' t).sub_const x
    have b := (((a.const_mul (deriv F x)).const_add (F x)).add
      ((a.pow 2).const_mul (M / 2))).sub (h1 t).hasDerivAt
    have e : deriv F x * 1 + M / 2 * ((2 : ℕ) * (t - x) ^ (2 - 1) * 1) - deriv F t = H t := by
      simp only [hH]; push_cast; ring
    rw [← e]
    exact b
  have hHd : ∀ t, HasDerivAt H (M - deriv (deriv F) t) t := by
    intro t
    have a : HasDerivAt (fun t : ℝ => t - x) 1 t := (hasDerivAt_id' t).sub_const x
    have c := ((a.const_mul M).const_add (deriv F x)).sub (h2 t).hasDerivAt
    rw [mul_one] at c
    exact c
  have hGdiff : Differentiable ℝ G := fun t => (hGd t).differentiableAt
  have hHmono : Monotone H := by
    apply monotone_of_deriv_nonneg (fun t => (hHd t).differentiableAt)
    intro t
    rw [(hHd t).deriv]
    linarith [hM t]
  have hHx : H x = 0 := by simp [hH]
  have hGx : G x = 0 := by simp [hG]
  have key : 0 ≤ G y := by
    rcases le_total x y with hxy | hxy
    · have hm : MonotoneOn G (Set.Ici x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici x) hGdiff.continuous.continuousOn
          hGdiff.differentiableOn
        intro t ht
        rw [interior_Ici] at ht
        rw [(hGd t).deriv, ← hHx]
        exact hHmono (le_of_lt ht)
      have := hm ((Set.mem_Ici.mpr le_rfl)) hxy hxy
      linarith
    · have hm : AntitoneOn G (Set.Iic x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic x) hGdiff.continuous.continuousOn
          hGdiff.differentiableOn
        intro t ht
        rw [interior_Iic] at ht
        rw [(hGd t).deriv, ← hHx]
        exact hHmono (le_of_lt ht)
      have := hm hxy ((Set.mem_Iic.mpr le_rfl)) hxy
      linarith
  simp only [hG] at key
  linarith

theorem glaeser (F : ℝ → ℝ) (M : ℝ) (h1 : Differentiable ℝ F)
    (h2 : Differentiable ℝ (deriv F)) (hM : ∀ y, deriv (deriv F) y ≤ M)
    (hF : ∀ y, 0 ≤ F y) (x : ℝ) : deriv F x ^ 2 ≤ 2 * M * F x := by
  have hq : ∀ h : ℝ, 0 ≤ (M / 2) * (h * h) + deriv F x * h + F x := by
    intro h
    have := taylor_ub F M h1 h2 hM x (x + h)
    have := hF (x + h)
    simp only [add_sub_cancel_left] at *
    nlinarith
  have := discrim_le_zero hq
  unfold discrim at this
  linarith

theorem sqrt_bound (F : ℝ → ℝ) (M : ℝ) (h1 : Differentiable ℝ F)
    (h2 : Differentiable ℝ (deriv F)) (hM : ∀ y, deriv (deriv F) y ≤ M) (hM0 : 0 ≤ M)
    (hF : ∀ y, 0 ≤ F y) (x y : ℝ) :
    Real.sqrt (F y) ≤ Real.sqrt (F x) + Real.sqrt (M / 2) * |y - x| := by
  have ht := taylor_ub F M h1 h2 hM x y
  have hg := glaeser F M h1 h2 hM hF x
  set a := Real.sqrt (F x)
  set b := Real.sqrt (M / 2)
  have ha : a ^ 2 = F x := Real.sq_sqrt (hF x)
  have hb : b ^ 2 = M / 2 := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hd : |deriv F x| ≤ 2 * a * b := by
    rw [← Real.sqrt_sq_eq_abs]
    rw [show 2 * a * b = Real.sqrt ((2 * a * b) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hprod : deriv F x * (y - x) ≤ 2 * a * b * |y - x| := by
    calc deriv F x * (y - x) ≤ |deriv F x * (y - x)| := le_abs_self _
      _ = |deriv F x| * |y - x| := abs_mul _ _
      _ ≤ 2 * a * b * |y - x| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have hsq : F y ≤ (a + b * |y - x|) ^ 2 := by
    have : (y - x) ^ 2 = |y - x| ^ 2 := (sq_abs _).symm
    nlinarith
  calc Real.sqrt (F y) ≤ Real.sqrt ((a + b * |y - x|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = a + b * |y - x| := Real.sqrt_sq (by positivity)

end W_wd00_d

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327_c2.main := by
  intro E f F M h1 h2 hM hF hE
  have hM' : ∀ y, deriv (deriv F) y ≤ M := fun y => le_trans (le_abs_self _) (hM y)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  refine ⟨W_wd00_d.glaeser F M h1 h2 hM' hF, ?_, ?_⟩
  · intro x hx y hy
    rw [← hE x hx, ← hE y hy, abs_le]
    have A := W_wd00_d.sqrt_bound F M h1 h2 hM' hM0 hF x y
    have B := W_wd00_d.sqrt_bound F M h1 h2 hM' hM0 hF y x
    rw [abs_sub_comm] at A
    constructor <;> linarith
  · intro x hx y hy h0
    rw [← hE y hy]
    have := W_wd00_d.taylor_ub F M h1 h2 hM' x y
    have hg := W_wd00_d.glaeser F M h1 h2 hM' hF x
    rw [hE x hx, h0] at hg this
    have hd : deriv F x = 0 := by nlinarith [sq_nonneg (deriv F x)]
    rw [hd] at this
    linarith
