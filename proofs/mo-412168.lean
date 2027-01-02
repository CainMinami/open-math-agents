import OMAStatements.S_mo_412168
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Proof of `mo-412168`: addition theorem for `t_k(z) = ∑' n, z ^ (3 * n + k) / (3 * n + k)!`.
Splitting the exponential series modulo 3 gives `exp (r * z) = t 0 z + r * t 1 z + r ^ 2 * t 2 z`
for every cube root of unity `r`. Then `exp_add` gives, for each such `r`, one linear relation
between the two sides of the three rows, and the three relations separate the rows.
-/

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_412168.main := by
  intro x y t
  have key (r z : ℂ) (hr : r ^ 3 = 1) : exp (r * z) = ∑ j : Fin 3, r ^ j.val * t j z := by
    have h := (Nat.divModEquiv 3).symm.hasSum_iff.mpr
      (NormedSpace.expSeries_div_hasSum_exp (r * z))
    rw [exp_eq_exp_ℂ]
    refine (h.prod_fiberwise fun m => hasSum_fintype _).unique (hasSum_sum fun j _ => ?_)
    have e (m : ℕ) : (r * z) ^ (m * 3 + j.val) / (m * 3 + j.val).factorial =
        r ^ j.val * (z ^ (3 * m + j) / (3 * m + j).factorial) := by
      rw [mul_comm m, mul_pow, pow_add r, pow_mul, hr, one_pow, one_mul, mul_div_assoc]
    simp only [Function.comp_apply, Nat.divModEquiv_symm_apply, e]
    refine (Summable.hasSum ?_).mul_left _
    exact (NormedSpace.expSeries_div_summable z).comp_injective (i := fun m => 3 * m + j.val)
      fun a b h => by simpa using h
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 + w + 1 = 0 := ⟨(Real.sqrt 3 * I - 1) / 2, by
    have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (Nat.ofNat_nonneg 3)
    linear_combination (Real.sqrt 3 : ℂ) ^ 2 / 4 * I_sq - h / 4⟩
  have solve (a b c a' b' c' : ℂ)
      (h : ∀ r : ℂ, r ^ 3 = 1 → a + r * b + r ^ 2 * c = a' + r * b' + r ^ 2 * c') :
      a = a' ∧ b = b' ∧ c = c' := by
    have h1 := h 1 (one_pow 3)
    have h2 := h w (by linear_combination (w - 1) * hw)
    have h3 := h (w ^ 2) (by linear_combination (w - 1) * (w ^ 3 + 1) * hw)
    have ha : a = a' := by
      linear_combination (h1 + h2 + h3) / 3 - (b - b' + (w ^ 2 - w + 1) * (c - c')) / 3 * hw
    have hb : b = b' := by
      linear_combination (h1 + w ^ 2 * h2 + w * h3) / 3 -
        (a - a' + 2 * (w - 1) * (b - b') + (w ^ 3 - w + 1) * (c - c')) / 3 * hw
    exact ⟨ha, hb, by linear_combination h1 - ha - hb⟩
  refine solve _ _ _ _ _ _ fun r hr => ?_
  have h := exp_add (r * x) (r * y)
  rw [← mul_add, key _ _ hr, key _ _ hr, key _ _ hr] at h
  simp [Fin.sum_univ_three] at h
  linear_combination h + (t 1 x * t 2 y + t 2 x * t 1 y + r * (t 2 x * t 2 y)) * hr
