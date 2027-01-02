import OMAStatements.S_mo_499720_c2
import Mathlib

open OMA.S_mo_499720_c2

namespace TwistAux

lemma dist3 (x y : Space) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

lemma dist2 (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma shadow_dist (x y : Space) : dist (shadow x) (shadow y) ≤ dist x y := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist3, dist2]
  simp only [shadow]
  simp
  positivity

lemma disc {P : Set Space} {U : Set Plane} {c : Space} {ρ : ℝ} (h0 : 0 ≤ ρ)
    (hc : Metric.closedBall c ρ ⊆ P) (h : TwistPasses P U) : ∃ q, Metric.closedBall q ρ ⊆ U := by
  obtain ⟨φ, hφ, ha, hb, hU⟩ := h
  have hcP : c ∈ P := hc (Metric.mem_closedBall_self h0)
  have hcont : Continuous fun t => (φ t c) 2 := by
    have := hφ c
    fun_prop
  obtain ⟨t, ht⟩ : ∃ t, (φ t c) 2 = 0 := by
    have := isPreconnected_univ.intermediate_value (Set.mem_univ (0 : unitInterval))
      (Set.mem_univ (1 : unitInterval)) hcont.continuousOn
    obtain ⟨t, -, ht⟩ := this ⟨(ha c hcP).le, (hb c hcP).le⟩
    exact ⟨t, ht⟩
  refine ⟨shadow (φ t c), fun q hq => ?_⟩
  let p : Space := !₂[q 0, q 1, 0]
  have hp : dist p (φ t c) ≤ ρ := by
    refine le_of_sq_le_sq ?_ h0
    have h1 : dist q (shadow (φ t c)) ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.1 hq) 2
    rw [dist2] at h1
    rw [dist3, ht]
    simp only [shadow, p] at h1 ⊢
    simp at h1 ⊢
    exact h1
  have hx : (φ t).symm p ∈ P := by
    apply hc
    rw [Metric.mem_closedBall, ← (φ t).dist_eq, IsometryEquiv.apply_symm_apply]
    exact hp
  have := hU t _ hx (by rw [IsometryEquiv.apply_symm_apply]; simp [p])
  rw [IsometryEquiv.apply_symm_apply] at this
  convert this using 1
  ext i
  fin_cases i <;> simp [shadow, p]

lemma straight {U : Set Plane} {c : Space} {ρ : ℝ} (h0 : 0 ≤ ρ) {q : Plane}
    (hq : Metric.closedBall q ρ ⊆ U) : TwistPasses (Metric.closedBall c ρ) U := by
  let a : unitInterval → Space := fun t =>
    !₂[q 0 - c 0, q 1 - c 1, (2 * (t : ℝ) - 1) * (ρ + 1) - c 2]
  have hh : ∀ x ∈ Metric.closedBall c ρ, |x 2 - c 2| ≤ ρ := by
    intro x hx
    refine abs_le_of_sq_le_sq ?_ h0
    have h1 : dist x c ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.1 hx) 2
    rw [dist3] at h1
    nlinarith [sq_nonneg (x 0 - c 0), sq_nonneg (x 1 - c 1)]
  refine ⟨fun t => IsometryEquiv.addRight (a t), ?_, ?_, ?_, ?_⟩
  · intro x
    have : Continuous a := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact continuous_const.add this
  · intro x hx
    have := abs_le.1 (hh x hx)
    simp [a]
    linarith
  · intro x hx
    have := abs_le.1 (hh x hx)
    simp [a]
    linarith
  · intro t x hx _
    apply hq
    rw [Metric.mem_closedBall]
    refine le_of_sq_le_sq ?_ h0
    have h1 : dist x c ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall.1 hx) 2
    rw [dist3] at h1
    rw [dist2]
    simp [shadow, a]
    nlinarith [sq_nonneg (x 2 - c 2)]

end TwistAux

open TwistAux in
theorem OMA.solution : type_of% @OMA.S_mo_499720_c2.main := by
  refine ⟨fun P U c ρ h0 hc h => disc h0 hc h,
    fun U c ρ h0 => ⟨fun h => disc h0 subset_rfl h, fun ⟨q, hq⟩ => straight h0 hq⟩, ?_⟩
  intro U c ρ h0 hU h
  obtain ⟨q, hq⟩ := disc h0.le subset_rfl h
  have hball : Metric.closedBall q ρ ⊆ Metric.ball (shadow c) ρ := by
    rw [← interior_closedBall _ h0.ne']
    refine hq.trans (hU.trans (interior_mono ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact (shadow_dist x c).trans hx
  let e : Plane := !₂[ρ, 0]
  have he : ‖e‖ = ρ := by
    simp [e, EuclideanSpace.norm_eq, Real.sqrt_sq h0.le]
  have h1 := hball (show q + e ∈ _ by simp [he])
  have h2 := hball (show q - e ∈ _ by simp [he])
  have h3 : dist (q + e) (q - e) = 2 * ρ := by
    rw [dist_eq_norm, show q + e - (q - e) = (2 : ℝ) • e by rw [two_smul]; abel, norm_smul, he]
    norm_num
  have h4 := dist_triangle_right (q + e) (q - e) (shadow c)
  rw [Metric.mem_ball] at h1 h2
  linarith
