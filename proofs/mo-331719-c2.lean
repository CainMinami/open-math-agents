import OMAStatements.S_mo_331719_c2
import Mathlib

namespace P331719
open OMA.S_mo_331719_c2

private lemma inv_aut {n : ℕ} (φ ψ : (Fin n → ℂ) → (Fin n → ℂ)) (h : IsAut0I φ)
    (h1 : φ ∘ ψ = id) (h2 : ψ ∘ φ = id) : IsAut0I ψ := by
  obtain ⟨χ, hφ, hχ, c1, c2, h0, hd⟩ := h
  have hψχ : ψ = χ := by
    funext x
    have := congrFun c2 (ψ x)
    have h3 := congrFun h1 x
    simp only [Function.comp_apply, id] at this h3
    rw [h3] at this
    exact this.symm
  subst hψχ
  have hψ0 : ψ 0 = 0 := by
    have := congrFun h2 0
    simp only [Function.comp_apply, h0, id] at this
    exact this
  refine ⟨φ, hχ, hφ, h2, h1, hψ0, ?_⟩
  have hc : fderiv ℂ (ψ ∘ φ) 0 = (fderiv ℂ ψ (φ 0)).comp (fderiv ℂ φ 0) :=
    fderiv_comp 0 (hχ _) (hφ _)
  rw [h2, fderiv_id, hd, h0, ContinuousLinearMap.comp_id] at hc
  exact hc.symm

private lemma comp_aut {n : ℕ} (φ ψ : (Fin n → ℂ) → (Fin n → ℂ)) (hφ : IsAut0I φ) (hψ : IsAut0I ψ) :
    IsAut0I (φ ∘ ψ) := by
  obtain ⟨φ', dφ, dφ', a1, a2, a0, ad⟩ := hφ
  obtain ⟨ψ', dψ, dψ', b1, b2, b0, bd⟩ := hψ
  refine ⟨ψ' ∘ φ', dφ.comp dψ, dψ'.comp dφ', ?_, ?_, ?_, ?_⟩
  · funext x
    have e1 := congrFun b1 (φ' x)
    have e2 := congrFun a1 x
    simp only [Function.comp_apply, id] at e1 e2 ⊢
    rw [e1, e2]
  · funext x
    have e1 := congrFun a2 (ψ x)
    have e2 := congrFun b2 x
    simp only [Function.comp_apply, id] at e1 e2 ⊢
    rw [e1, e2]
  · simp [b0, a0]
  · rw [fderiv_comp 0 (dφ _) (dψ _), b0, ad, bd, ContinuousLinearMap.comp_id]

end P331719

open P331719 OMA.S_mo_331719_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_331719_c2.main := by
  intro n
  refine ⟨comp_aut, fun φ ψ h h1 h2 => inv_aut φ ψ h h1 h2, fun F hF => ?_⟩
  obtain ⟨G, hF1, hG1, c1, c2, h0, hd⟩ := hF
  refine ⟨G, inv_aut F G ⟨G, hF1, hG1, c1, c2, h0, hd⟩ c1 c2, fun D ε hD hε => ?_⟩
  have hle : (⨆ x : {x : Fin n → ℂ // ‖x‖ = D}, ‖F (G x)‖) ≤ D := by
    refine Real.iSup_le (fun x => ?_) hD
    have := congrFun c1 x.1
    simp only [Function.comp_apply, id] at this
    rw [this, x.2]
  linarith
