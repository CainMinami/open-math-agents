import OMAStatements.S_mo_292482_c2
import Mathlib

namespace W11GN

open MeasureTheory OMA.S_mo_292482_c2

lemma ann_open (d : ℕ) (r R : ℝ) : IsOpen (ann d r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma ann_nonempty (d : ℕ) (hd : 1 ≤ d) (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    (ann d r R).Nonempty := by
  refine ⟨((r + R) / 2) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), ?_⟩
  have : ‖((r + R) / 2) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = (r + R) / 2 := by
    rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  simp only [ann, Set.mem_setOf_eq, this]
  constructor <;> linarith

lemma vol_pos (d : ℕ) (hd : 1 ≤ d) (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    0 < volume.real (ann d r R) := by
  have h1 : volume (ann d r R) ≠ 0 :=
    ((ann_open d r R).measure_pos volume (ann_nonempty d hd r R hr hR)).ne'
  have h2 : volume (ann d r R) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := 0) (r := R)).ne
      (measure_mono fun x hx => ?_)
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact hx.2.le
  exact ENNReal.toReal_pos h1 h2

end W11GN

open MeasureTheory OMA.S_mo_292482_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_292482_c2.main := by
  intro d hd r R p q a τ hr hR hp hq ha ha1 hτ _ C
  refine ⟨fun _ => 1, contDiff_const, ?_⟩
  have hgrad : L (ann d r R) p (fun x => ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) x‖) = 0 := by
    unfold L
    have : ∀ x : EuclideanSpace ℝ (Fin d),
        |‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) x‖| ^ p = 0 := by
      intro x
      rw [fderiv_fun_const, Pi.zero_apply, norm_zero, abs_zero, Real.zero_rpow (by linarith)]
    simp only [this, integral_zero]
    exact Real.zero_rpow (by positivity)
  rw [hgrad, Real.zero_rpow ha.ne', mul_zero, zero_mul]
  unfold L
  simp only [abs_one, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one]
  exact Real.rpow_pos_of_pos (W11GN.vol_pos d hd r R hr hR) _
