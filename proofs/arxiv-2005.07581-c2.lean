import OMAStatements.S_arxiv_2005_07581_c2
import Mathlib

namespace WD04Schr

theorem weight_summable (s : ℝ) (hs : 1 / 2 < s) :
    Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-s)) := by
  have h1 : Summable (fun k : ℤ => |(k : ℝ)| ^ (-(2 * s))) :=
    Real.summable_abs_int_rpow (by linarith)
  have h2 : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h1.add h2)
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, if_true]
    have : (1 + (0 : ℝ) ^ 2) ^ (-s) = 1 := by norm_num
    rw [this]
    have : 0 ≤ |((0 : ℤ) : ℝ)| ^ (-(2 * s)) := by positivity
    simp only [Int.cast_zero] at this
    linarith
  · simp only [hk, if_false, add_zero]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hpos : 0 < (k : ℝ) ^ 2 := by positivity
    have e : |(k : ℝ)| ^ (-(2 * s)) = ((k : ℝ) ^ 2) ^ (-s) := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)

theorem coeff_le (w a : ℝ) (hw : 0 < w) : a ≤ w * a ^ 2 + w⁻¹ := by
  have h : w * (w * a ^ 2 + w⁻¹ - a) = (w * a - 1 / 2) ^ 2 + 3 / 4 := by
    field_simp
    ring
  have h2 : 0 < w * (w * a ^ 2 + w⁻¹ - a) := by rw [h]; positivity
  have h3 : 0 < w * a ^ 2 + w⁻¹ - a := by
    by_contra hc
    push_neg at hc
    nlinarith
  linarith

end WD04Schr

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07581_c2.main := by
  intro s c hs hsum
  have hcs : Summable (fun k : ℤ => ‖c k‖) := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      (hsum.add (WD04Schr.weight_summable s hs))
    have hw : 0 < (1 + (k : ℝ) ^ 2) ^ s := by positivity
    have := WD04Schr.coeff_le ((1 + (k : ℝ) ^ 2) ^ s) ‖c k‖ hw
    rw [Real.rpow_neg (by positivity)]
    exact this
  refine ⟨hcs, fun x => ?_⟩
  have hcont : Continuous (fun t : ℝ => OMA.S_arxiv_2005_07581_c2.sol c t x) := by
    unfold OMA.S_arxiv_2005_07581_c2.sol
    refine continuous_tsum (fun k => ?_) hcs (fun k t => ?_)
    · fun_prop
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hcont.tendsto 0
