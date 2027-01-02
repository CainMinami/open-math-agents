import OMAStatements.S_mo_284826_c2
open Matrix OMA.S_mo_284826_c2
variable {R : Type} [Ring R]

private theorem diagUnit (D : Matrix (Fin 2) (Fin 2) R) :
    IsUnit (fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 D) ↔ IsUnit D := by
  constructor
  · rintro ⟨u, hu⟩
    have h := u.val_inv
    have k := u.inv_val
    rw [hu, ← fromBlocks_toBlocks u.inv, fromBlocks_multiply] at h k
    apply isUnit_iff_exists.mpr
    refine ⟨u.inv.toBlocks₂₂, ?_, ?_⟩
    · simpa only [toBlocks_fromBlocks₂₂, Matrix.zero_mul, Matrix.mul_zero, zero_add] using congrArg toBlocks₂₂ (h.trans (fromBlocks_one (l := Fin 1) (m := Fin 2)).symm)
    · simpa only [toBlocks_fromBlocks₂₂, Matrix.zero_mul, Matrix.mul_zero, zero_add] using congrArg toBlocks₂₂ (k.trans (fromBlocks_one (l := Fin 1) (m := Fin 2)).symm)
  · rintro ⟨u, rfl⟩
    apply isUnit_iff_exists.mpr
    exact ⟨fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 u.inv, by simp [fromBlocks_multiply, fromBlocks_one],
      by simp [fromBlocks_multiply, fromBlocks_one]⟩

private theorem pivot (A P Q : Matrix (Fin 1) (Fin 1) R) (B X : Matrix (Fin 1) (Fin 2) R) (C : Matrix (Fin 2) (Fin 1) R) (D : Matrix (Fin 2) (Fin 2) R)
    (hp : P * Q = 1) (hq : Q * P = 1) (h : P * A + X * C = 1) :
    IsUnit (fromBlocks A B C D) ↔ IsUnit (D - C * (P * B + X * D)) := by
  have up : IsUnit (fromBlocks P X 0 (1 : Matrix (Fin 2) (Fin 2) R)) := by
    apply isUnit_iff_exists.mpr
    refine ⟨fromBlocks Q (-(Q * X)) 0 1, ?_, ?_⟩ <;>
      simp [fromBlocks_multiply, ← Matrix.mul_assoc, hp, hq, fromBlocks_one]
  have lo : IsUnit (fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 (-C) (1 : Matrix (Fin 2) (Fin 2) R)) := by
    apply isUnit_iff_exists.mpr
    refine ⟨fromBlocks 1 0 C 1, ?_, ?_⟩ <;> simp [fromBlocks_multiply, fromBlocks_one]
  let Y := P * B + X * D
  have rt : IsUnit (fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) (-Y) 0 (1 : Matrix (Fin 2) (Fin 2) R)) := by
    apply isUnit_iff_exists.mpr
    refine ⟨fromBlocks 1 Y 0 1, ?_, ?_⟩ <;> simp [fromBlocks_multiply, fromBlocks_one]
  rw [← up.mul_left_iff, ← lo.mul_left_iff, ← rt.mul_right_iff]
  simp [fromBlocks_multiply, h, Y, sub_eq_neg_add, diagUnit]

theorem OMA.solution : type_of% @OMA.S_mo_284826_c2.main := by
  intro R _ _ _ A B C V T
  constructor
  · intro z hz
    have hp : (z⁻¹ • (1 : Matrix (Fin 1) (Fin 1) R)) * (z • (1 : Matrix (Fin 1) (Fin 1) R)) = 1 := by
      rw [Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ hz]
    have hq : (z • (1 : Matrix (Fin 1) (Fin 1) R)) * (z⁻¹ • (1 : Matrix (Fin 1) (Fin 1) R)) = 1 := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_inv_smul₀ hz]
    have e : algebraMap ℂ _ z - three A B C =
        fromBlocks (z • (1 : Matrix (Fin 1) (Fin 1) R)) (-Vᴴ) (-V) (z • (1 : Matrix (Fin 2) (Fin 2) R) - T) := by
      rw [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one (l := Fin 1) (m := Fin 2),
        fromBlocks_smul, three, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      simp [V, T, sub_eq_add_neg]
    rw [spectrum.mem_iff, spectrum.mem_iff, e,
      pivot _ _ _ _ 0 _ _ hp hq (by rw [hp, Matrix.zero_mul, add_zero]),
      Algebra.algebraMap_eq_smul_one]
    simp [Matrix.smul_mul, sub_add_eq_sub_sub]
  · rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, not_not]
    change IsUnit (fromBlocks (0 : Matrix (Fin 1) (Fin 1) R) Vᴴ V T) ↔ _
    have reduce (X : Matrix (Fin 1) (Fin 2) R) (hx : X * V = 1) :
        IsUnit (fromBlocks (0 : Matrix (Fin 1) (Fin 1) R) Vᴴ V T) ↔ IsUnit (T - V * (Vᴴ + X * T)) := by
      simpa using pivot 0 1 1 Vᴴ X V T (one_mul _) (one_mul _) (by simp [hx])
    constructor
    · intro h
      obtain ⟨N, _, hn⟩ := isUnit_iff_exists.mp h
      rw [← fromBlocks_toBlocks N, fromBlocks_multiply] at hn
      have hx : N.toBlocks₁₂ * V = 1 := by
        simpa only [toBlocks_fromBlocks₁₁, Matrix.mul_zero, zero_add] using
          congrArg toBlocks₁₁ (hn.trans (fromBlocks_one (l := Fin 1) (m := Fin 2)).symm)
      exact ⟨_, hx, (reduce _ hx).mp h⟩
    · rintro ⟨X, hx, h⟩
      exact (reduce X hx).mpr h
