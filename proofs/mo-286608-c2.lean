import OMAStatements.S_mo_286608_c2

open Matrix OMA.S_mo_286608_c2

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}

private theorem principal_ne (hB : B.IsHermitian) (hd : B.det = 0)
    (hf : ∀ v, v ≠ 0 → B *ᵥ v = 0 → Flat v) (k : Fin n) :
    B.adjugate k k ≠ 0 := by
  obtain ⟨u, hu, hBu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have nz : ∀ v, v ≠ 0 → B *ᵥ v = 0 → v k ≠ 0 := by
    intro v hv hb hk
    apply hv
    funext i
    exact norm_eq_zero.mp ((hf v hv hb i k).trans (by rw [hk, norm_zero]))
  have left : star u ᵥ* B = 0 := by
    simpa only [star_mulVec, hB.eq, star_zero] using congrArg star hBu
  rw [adjugate_apply, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨w, hw, hw'⟩
  rw [updateRow_mulVec, single_dotProduct, one_mul] at hw'
  have wk : w k = 0 := by simpa using congrFun hw' k
  have supp : B *ᵥ w = Pi.single k ((B *ᵥ w) k) := by
    funext i
    by_cases hi : i = k
    · simp [hi]
    · simpa [hi, Pi.single_apply] using congrFun hw' i
  have orth : star u ⬝ᵥ (B *ᵥ w) = 0 := by
    rw [dotProduct_mulVec, left, zero_dotProduct]
  rw [supp, dotProduct_single, Pi.star_apply] at orth
  have hk := (mul_eq_zero.mp orth).resolve_left (star_ne_zero.mpr (nz u hu hBu))
  exact nz w hw (by rw [supp, hk]; simp) wk

theorem OMA.solution : type_of% @OMA.S_mo_286608_c2.main := by
  intro n hn A hA t ht
  let B := A - (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hd : B.det = 0 := ht.elim (fun h => h.1) (fun h => h.1)
  have hB : B.IsHermitian := hA.sub (by
    unfold Matrix.IsHermitian
    simp)
  have eig (v : Fin n → ℂ) : B *ᵥ v = 0 ↔ A *ᵥ v = (t : ℂ) • v := by
    unfold B
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have ker (k : Fin n) : B *ᵥ B.adjugate.col k = 0 := by
    rw [← mulVec_single_one, mulVec_mulVec, mul_adjugate, hd, zero_smul, zero_mulVec]
  constructor
  · intro h k
    have hf : ∀ v, v ≠ 0 → B *ᵥ v = 0 → Flat v :=
      fun v hv hb => h v hv ((eig v).mp hb)
    have hk := principal_ne hB hd hf k
    exact ⟨hk, hf _ (fun he => hk (congrFun he k)) (ker k)⟩
  · intro h v _ hv
    let k : Fin n := ⟨0, by omega⟩
    obtain ⟨hk, hf⟩ := h k
    change B.adjugate k k ≠ 0 at hk
    let u := B.adjugate.col k
    have hu : u k ≠ 0 := hk
    have eq : u k • v = v k • u := by
      rw [adjugate_apply] at hk
      apply Matrix.mulVec_injective_of_det_ne_zero hk
      rw [updateRow_mulVec, updateRow_mulVec, mulVec_smul, mulVec_smul,
        (eig v).mpr hv, show B *ᵥ u = 0 from ker k, smul_zero, smul_zero,
        single_dotProduct, single_dotProduct, one_mul, one_mul, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    intro i j
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hu)
    have e (a : Fin n) : ‖u k‖ * ‖v a‖ = ‖v k‖ * ‖u a‖ := by
      simpa only [Pi.smul_apply, smul_eq_mul, norm_mul] using congrArg norm (congrFun eq a)
    rw [e i, e j, show ‖u i‖ = ‖u j‖ from hf i j]
