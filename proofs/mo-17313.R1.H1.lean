-- Credit: @CainMinami
import OMAReductions.R_mo_17313_R1

open OMA.S_mo_17313 Set Metric

namespace OMA.P_mo_17313_R1_H1

noncomputable section

private def mkP (x y : ℝ) : P :=
  WithLp.toLp 2 ![x, y]

@[simp] private lemma mkP_zero (x y : ℝ) : mkP x y 0 = x := rfl
@[simp] private lemma mkP_one (x y : ℝ) : mkP x y 1 = y := rfl

private lemma norm_sq_P (p : P) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma norm_eq_of_sq {p q : P} (h : ‖p‖ ^ 2 = ‖q‖ ^ 2) : ‖p‖ = ‖q‖ := by
  nlinarith [norm_nonneg p, norm_nonneg q]

private lemma mem_closedBall_iff (p : P) : p ∈ closedBall (0 : P) 1 ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff]
  constructor
  · intro h
    have hsq : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
    rwa [norm_sq_P] at hsq
  · intro h
    rw [← norm_sq_P] at h
    nlinarith [norm_nonneg p]

private def shift : P := mkP (2 / 5) 0

private def trans0 : P ≃ᵢ P where
  toFun p := p - shift
  invFun p := p + shift
  left_inv p := sub_add_cancel p shift
  right_inv p := add_sub_cancel_right p shift
  isometry_toFun := Isometry.of_dist_eq fun p q => dist_sub_right p q shift

@[simp] private lemma trans0_apply (p : P) : trans0 p = p - shift := rfl

private def rot90Fun (p : P) : P := mkP (-p 1) (p 0)
private def rot270Fun (p : P) : P := mkP (p 1) (-p 0)

private def rot90 : P ≃ᵢ P where
  toFun := rot90Fun
  invFun := rot270Fun
  left_inv p := by ext i; fin_cases i <;> simp [rot90Fun, rot270Fun]
  right_inv p := by ext i; fin_cases i <;> simp [rot90Fun, rot270Fun]
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    simp only [dist_eq_norm]
    apply norm_eq_of_sq
    rw [norm_sq_P, norm_sq_P]
    simp [rot90Fun]
    ring

@[simp] private lemma rot90_apply (p : P) : rot90 p = rot90Fun p := rfl
@[simp] private lemma rot90_symm_apply (p : P) : rot90.symm p = rot270Fun p := rfl

private def motion : Fin 5 → P ≃ᵢ P
  | 0 => trans0
  | 1 => IsometryEquiv.neg P
  | 2 => IsometryEquiv.refl P
  | 3 => rot90
  | 4 => rot90.symm

private def shape : Set P :=
  closedBall (0 : P) 1 ∩ {p : P | (1 / 5 : ℝ) ≤ p 0}

private lemma norm_motion_ne_zero (i : Fin 5) (hi : i ≠ 0) (p : P) :
    ‖motion i p‖ = ‖p‖ := by
  fin_cases i
  · exact (hi rfl).elim
  · simp [motion]
  · rfl
  · apply norm_eq_of_sq
    rw [norm_sq_P, norm_sq_P]
    simp [motion, rot90Fun]
    ring
  · apply norm_eq_of_sq
    rw [norm_sq_P, norm_sq_P]
    simp [motion, rot270Fun]
    ring

private lemma compact_shape : IsCompact shape :=
  (isCompact_closedBall (0 : P) 1).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous)

private lemma covers : (⋃ i, motion i '' shape) = closedBall (0 : P) 1 := by
  ext q
  simp only [mem_iUnion, mem_image, shape, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨i, p, ⟨hpB, hp0⟩, rfl⟩
    by_cases hi : i = 0
    · subst hi
      rw [mem_closedBall_iff] at hpB ⊢
      have h0 : (motion 0 p) 0 = p 0 - 2 / 5 := by simp [motion, shift]
      have h1 : (motion 0 p) 1 = p 1 := by simp [motion, shift]
      rw [h0, h1]
      nlinarith
    · rw [mem_closedBall_zero_iff] at hpB ⊢
      rw [norm_motion_ne_zero i hi p]
      exact hpB
  · intro hq
    rw [mem_closedBall_iff] at hq
    by_cases h1 : (1 / 5 : ℝ) ≤ q 0
    · exact ⟨2, q, ⟨(mem_closedBall_iff q).mpr hq, h1⟩, rfl⟩
    · by_cases h2 : q 0 ≤ -(1 / 5 : ℝ)
      · refine ⟨1, -q, ⟨(mem_closedBall_iff (-q)).mpr ?_, ?_⟩, ?_⟩
        · simpa using hq
        · simp; linarith
        · simp [motion]
      · by_cases h3 : (1 / 5 : ℝ) ≤ q 1
        · refine ⟨3, rot90.symm q, ⟨(mem_closedBall_iff _).mpr ?_, ?_⟩, ?_⟩
          · simp [rot270Fun]; linarith
          · simp [rot270Fun]; linarith
          · exact rot90.apply_symm_apply q
        · by_cases h4 : q 1 ≤ -(1 / 5 : ℝ)
          · refine ⟨4, rot90 q, ⟨(mem_closedBall_iff _).mpr ?_, ?_⟩, ?_⟩
            · simp [rot90Fun]; linarith
            · simp [rot90Fun]; linarith
            · exact rot90.symm_apply_apply q
          · refine ⟨0, q + shift, ⟨(mem_closedBall_iff _).mpr ?_, ?_⟩, ?_⟩
            · have h0 : (q + shift) 0 = q 0 + 2 / 5 := by simp [shift]
              have h1' : (q + shift) 1 = q 1 := by simp [shift]
              rw [h0, h1']
              nlinarith
            · have h0 : (q + shift) 0 = q 0 + 2 / 5 := by simp [shift]
              rw [h0]
              linarith
            · simp [motion]

private lemma exclusive :
    ∀ x ∈ ball (0 : P) (1 / 5 : ℝ), ∀ i ≠ (0 : Fin 5), x ∉ motion i '' shape := by
  intro x hx i hi ⟨p, ⟨_, hp0⟩, hpx⟩
  rw [mem_ball_zero_iff] at hx
  change (1 / 5 : ℝ) ≤ p 0 at hp0
  have hnorm : ‖x‖ = ‖p‖ := by rw [← hpx, norm_motion_ne_zero i hi p]
  have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := norm_sq_P p
  nlinarith [norm_nonneg p]

end

end OMA.P_mo_17313_R1_H1

theorem OMA.solution : OMA.R_mo_17313_R1.H1 := by
  unfold OMA.R_mo_17313_R1.H1
  constructor
  constructor
  · exact OMA.P_mo_17313_R1_H1.compact_shape
  · exact OMA.P_mo_17313_R1_H1.covers
  · show 0 < (1 / 5 : ℝ); norm_num
  · norm_num
  · exact OMA.P_mo_17313_R1_H1.exclusive
