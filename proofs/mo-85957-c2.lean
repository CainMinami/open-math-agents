import OMAStatements.S_mo_85957_c2
import Mathlib

namespace FaithfulC2

lemma det_inj : Function.Injective (Matrix.GeneralLinearGroup.det :
    Matrix.GeneralLinearGroup (Fin 1) ℂ →* ℂˣ) := by
  intro A B h
  have h' : (A : Matrix (Fin 1) (Fin 1) ℂ).det = (B : Matrix (Fin 1) (Fin 1) ℂ).det := by
    have := congrArg (fun u : ℂˣ => (u : ℂ)) h
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using this
  rw [Matrix.det_unique, Matrix.det_unique] at h'
  ext i j
  fin_cases i; fin_cases j
  simpa using h'

/-- `ℂˣ → GL₁(ℂ)`, `z ↦ [z]`. -/
noncomputable def toGL : ℂˣ →* Matrix.GeneralLinearGroup (Fin 1) ℂ :=
  Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom

lemma toGL_inj : Function.Injective toGL := by
  intro a b h
  have := congrArg (fun A : Matrix.GeneralLinearGroup (Fin 1) ℂ => (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h
  simp [toGL] at this
  exact Units.ext this

end FaithfulC2

theorem OMA.solution : type_of% @OMA.S_mo_85957_c2.main := by
  intro G _ _
  constructor
  · rintro ⟨ρ, hρ⟩
    let f : G →* ℂ := (Units.coeHom ℂ).comp (Matrix.GeneralLinearGroup.det.comp ρ)
    have hf : Function.Injective f :=
      Units.val_injective.comp (FaithfulC2.det_inj.comp hρ)
    exact isCyclic_of_injective_ringHom f hf
  · intro hc
    have hpos : 0 < Nat.card G := Nat.card_pos
    have : NeZero (Nat.card G) := ⟨hpos.ne'⟩
    let e : G ≃* rootsOfUnity (Nat.card G) ℂ :=
      mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity (Nat.card G)).symm
    refine ⟨FaithfulC2.toGL.comp ((rootsOfUnity (Nat.card G) ℂ).subtype.comp e.toMonoidHom), ?_⟩
    exact FaithfulC2.toGL_inj.comp (Subtype.val_injective.comp e.injective)
