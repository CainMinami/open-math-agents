import OMAStatements.S_mo_231095_c2
import Mathlib

namespace Det231095

open OMA.S_mo_231095_c2

theorem det_smul' {n : ℕ} (t : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (t • M).det = t ^ n * M.det := by
  rw [Matrix.det_smul, Fintype.card_fin]

theorem abs_det_φ {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    |(φ n c A).det| = |A.det| ^ (1 + n * c) := by
  have hpos : 0 < |A.det| := abs_pos.mpr hA
  unfold φ
  rw [det_smul', abs_mul, abs_pow, abs_of_pos (Real.rpow_pos_of_pos hpos c),
    ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add_one hpos.ne']
  congr 1
  ring

theorem det_φ_ne {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    (φ n c A).det ≠ 0 := by
  have := abs_det_φ c A hA
  have hpos : 0 < |A.det| := abs_pos.mpr hA
  intro h
  rw [h, abs_zero] at this
  exact (Real.rpow_pos_of_pos hpos _).ne' this.symm

theorem inj {n : ℕ} (c : ℝ) (he : 1 + n * c ≠ 0) (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (h : φ n c A = φ n c B) : A = B := by
  have hpA : 0 < |A.det| := abs_pos.mpr hA
  have hpB : 0 < |B.det| := abs_pos.mpr hB
  have h1 : |A.det| ^ (1 + n * c) = |B.det| ^ (1 + n * c) := by
    rw [← abs_det_φ c A hA, ← abs_det_φ c B hB, h]
  have h2 : |A.det| = |B.det| := by
    have := congrArg (fun x : ℝ => x ^ (1 + n * c)⁻¹) h1
    rwa [Real.rpow_rpow_inv hpA.le he, Real.rpow_rpow_inv hpB.le he] at this
  unfold φ at h
  rw [h2] at h
  exact smul_right_injective _ (Real.rpow_pos_of_pos hpB c).ne' h

theorem not_inj {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (he : 1 + n * c = 0) :
    φ n c (1 : Matrix (Fin n) (Fin n) ℝ) = φ n c ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      (1 : Matrix (Fin n) (Fin n) ℝ) ≠ (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  constructor
  · unfold φ
    rw [det_smul', Matrix.det_one, mul_one, abs_one, Real.one_rpow, one_smul, smul_smul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), ← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    have : (n : ℝ) * c + 1 = 0 := by linarith
    rw [this, Real.rpow_zero, one_smul]
  · intro h
    have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    norm_num [Matrix.one_apply] at this

theorem surj {n : ℕ} (c : ℝ) (he : 1 + n * c ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) : ∃ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 ∧ φ n c A = B := by
  set s := |B.det| with hs
  have hsp : 0 < s := abs_pos.mpr hB
  set t := s ^ (-c / (1 + n * c)) with ht
  have htp : 0 < t := Real.rpow_pos_of_pos hsp _
  refine ⟨t • B, ?_, ?_⟩
  · rw [det_smul']
    exact mul_ne_zero (pow_ne_zero _ htp.ne') hB
  · have hdet : |(t • B).det| = s ^ (1 + n * c)⁻¹ := by
      rw [det_smul', abs_mul, abs_pow, abs_of_pos htp, ← hs, ht,
        ← Real.rpow_mul_natCast hsp.le, ← Real.rpow_add_one hsp.ne']
      congr 1
      have he' : 1 + c * n ≠ 0 := by rw [mul_comm]; exact he
      field_simp
      ring
    unfold φ
    rw [hdet, smul_smul, ← Real.rpow_mul hsp.le, ht, ← Real.rpow_add hsp]
    have : (1 + n * c)⁻¹ * c + -c / (1 + n * c) = 0 := by
      rw [div_eq_mul_inv]; ring
    rw [this, Real.rpow_zero, one_smul]

end Det231095

open Det231095 in
theorem OMA.solution : type_of% @OMA.S_mo_231095_c2.main := by
  intro n hn c
  refine ⟨⟨fun he A B hA hB h => inj c he A B hA hB h, fun H he => ?_⟩, fun he B hB => surj c he B hB⟩
  obtain ⟨h1, h2⟩ := not_inj hn c he
  refine h2 (H _ _ ?_ ?_ h1)
  · simp
  · rw [det_smul']; simp
