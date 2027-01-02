import OMAStatements.S_mo_201370_c2

open OMA.S_mo_201370_c2

private lemma focal (p a : Space) (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hz : a 2 = 0) :
    dist (view p a) (focus p) = 1 - inner ℝ a (focus p) := by
  have h : inner ℝ p a ^ 2 + inner ℝ a (focus p) ^ 2 = ‖focus p‖ ^ 2 := by
    have e := real_inner_self_eq_norm_sq a
    rw [ha] at e
    rw [← real_inner_self_eq_norm_sq]
    rw [PiLp.inner_apply] at e
    simp only [PiLp.inner_apply]
    simp [Fin.sum_univ_succ, focus, hz] at e ⊢
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * e
  have hf : inner ℝ p (focus p) = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ, focus]
    ring
  have hb : ‖focus p‖ ^ 2 ≤ 1 := by
    have e := real_inner_self_eq_norm_sq p
    rw [hp] at e
    rw [← real_inner_self_eq_norm_sq]
    rw [PiLp.inner_apply] at e
    simp only [PiLp.inner_apply]
    simp [Fin.sum_univ_succ, focus] at e ⊢
    nlinarith [sq_nonneg (p 2)]
  have b := real_inner_le_norm a (focus p)
  rw [ha] at b
  rw [dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (by nlinarith : 0 ≤ 1 - inner ℝ a (focus p))).mp
  unfold view
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm p a, hf, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ha, hp]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_201370_c2.main := by
  intro p hp _
  constructor
  · simp [PiLp.inner_apply, Fin.sum_univ_succ, focus]
    ring
  intro a ha hz
  constructor
  · simp [view, inner_sub_right, real_inner_smul_right, hp]
  have h := focal p (-a) hp (by simpa) (by simp [hz])
  have v : view p (-a) = -view p a := by simp [view, inner_neg_right, neg_smul, sub_eq_add_neg, add_comm]
  rw [v, inner_neg_left, ← dist_neg_neg, neg_neg] at h
  rw [focal p a hp ha hz, h]
  ring
