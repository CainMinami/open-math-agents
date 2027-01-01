import OMAStatements.S_mo_195576_c2
import Mathlib

/-!
det : GL₂(F) → Fˣ/(Fˣ)² kills the center (det (u I) = u²), so it factors through PGL₂(F); it is trivial on commutators,
and diag(a, 1) with a a non-square maps to a non-trivial class.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_195576_c2.main := by
  intro F _ _ hF htop
  let Sq : Subgroup Fˣ := (powMonoidHom 2 : Fˣ →* Fˣ).range
  let φ0 : GL (Fin 2) F →* Fˣ ⧸ Sq := (QuotientGroup.mk' Sq).comp GeneralLinearGroup.det
  have hc : Subgroup.center (GL (Fin 2) F) ≤ φ0.ker := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    change (QuotientGroup.mk' Sq) (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) u)) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨u, ?_⟩
    apply Units.ext
    simp [GeneralLinearGroup.scalar, sq]
  let φ := QuotientGroup.lift _ φ0 hc
  letI : CommGroup (Fˣ ⧸ Sq) := QuotientGroup.Quotient.commGroup Sq
  have hker := Abelianization.commutator_subset_ker φ
  rw [htop, top_le_iff, MonoidHom.ker_eq_top_iff] at hker
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  let g : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, 1] (by simp [Matrix.det_fin_two, ha0])
  have h1 := DFunLike.congr_fun hker (QuotientGroup.mk g)
  change (QuotientGroup.mk' Sq) (GeneralLinearGroup.det g) = 1 at h1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  obtain ⟨v, hv⟩ := h1
  apply ha
  refine ⟨(v : F), ?_⟩
  have := congrArg Units.val hv
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val] at this
  have hd : (GeneralLinearGroup.det g : F) = a := by
    simp [g, GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
  rw [hd] at this
  rw [← this, sq]
