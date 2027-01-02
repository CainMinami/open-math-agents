import OMAReductions.R_arxiv_2203_08178_R2
import Mathlib

-- Target step: arxiv-2203.08178.R2.H1 (OMA.R_arxiv_2203_08178_R2.H1)
namespace OMA.P_arxiv_2203_08178_R2_H1

open MvPolynomial

lemma lin {k : Type} [Field k] (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k) (c : k) (hc : c ≠ 0)
    (w : MvPolynomial (Fin 3) k)
    (hw : ∀ h : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k,
      h (X 1) = X 1 → h (X 2) = X 2 → h w = w)
    (h0 : c • φ (X 0) + φ w = Polynomial.X) : OMA.S_arxiv_2203_08178.Rectifiable φ := by
  let A := AlgEquiv.ofAlgHom (aeval ![c • X 0 + w, X 1, X 2]) (aeval ![c⁻¹ • (X 0 - w), X 1, X 2])
    (by ext1 i; fin_cases i <;> simp [hw, hc]) (by ext1 i; fin_cases i <;> simp [hw, hc])
  let p i := Polynomial.aeval (X 0 : MvPolynomial (Fin 3) k) (φ (X i))
  let B := AlgEquiv.ofAlgHom (aeval ![X 0, X 1 - p 1, X 2 - p 2]) (aeval ![X 0, X 1 + p 1, X 2 + p 2])
    (by ext1 i; fin_cases i <;> simp [p, ← Polynomial.aeval_algHom_apply])
    (by ext1 i; fin_cases i <;> simp [p, ← Polynomial.aeval_algHom_apply])
  exact ⟨B.trans A, by simp [A, B, p, h0, ← Polynomial.aeval_algHom_apply]⟩

end OMA.P_arxiv_2203_08178_R2_H1

open MvPolynomial in
open OMA.P_arxiv_2203_08178_R2_H1 in
theorem OMA.solution : OMA.R_arxiv_2203_08178_R2.H1 := by
  intro k _ _ _ φ hsurj hdeg
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  by_cases ha : a = 0
  · obtain ⟨P, hP⟩ := hsurj Polynomial.X
    let τ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k := aeval ![C b, X 1, X 2]
    have hφτ : φ.comp τ = φ := by ext1 i; fin_cases i <;> simp [τ, hab, ha]
    refine lin φ 1 one_ne_zero (τ P - C b) (fun h e1 e2 => ?_) ?_
    · have : h.comp τ = τ := by ext1 i; fin_cases i <;> simp [τ, e1, e2]
      simp [← AlgHom.comp_apply, this]
    · simp [hab, ha, ← AlgHom.comp_apply, hφτ, hP]
  · rw [Polynomial.C_mul'] at hab
    exact lin φ a⁻¹ (inv_ne_zero ha) (-(a⁻¹ • C b)) (by simp) (by simp [hab, smul_add, ha])
