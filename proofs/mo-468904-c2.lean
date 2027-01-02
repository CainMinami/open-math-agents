import OMAStatements.S_mo_468904_c2
import Mathlib

namespace Y6_468904
open OMA.S_mo_468904_c2 MvPolynomial

/-- The polynomial self-map of the plane dual to `e`. -/
noncomputable def dual (e : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => eval p (e (X i))

lemma cont_dual (e : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) : Continuous (dual e) :=
  continuous_pi fun i => MvPolynomial.continuous_eval _

lemma eval_dual (e : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ)
    (q : MvPolynomial (Fin 2) ℂ) : eval (dual e p) q = eval p (e q) := by
  have : (aeval (dual e p) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) = (aeval p).comp e := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [dual, MvPolynomial.aeval_eq_eval]
  have h := DFunLike.congr_fun this q
  simpa [MvPolynomial.aeval_eq_eval] using h

lemma dual_dual (e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) :
    dual e.toAlgHom (dual e.symm.toAlgHom p) = p := by
  funext i
  change eval (dual e.symm.toAlgHom p) (e (X i)) = p i
  rw [eval_dual]
  simp

lemma pair (p : Fin 2 → ℂ) : ![p 0, p 1] = p := by
  funext i; fin_cases i <;> rfl

lemma cont2 {S : Set (Fin 3 → ℂ)} : Continuous fun s : S => ![s.1 0, s.1 1] := by
  have h (i : Fin 3) : Continuous fun s : S => s.1 i := (continuous_apply i).comp continuous_subtype_val
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact h 0
  · exact h 1

noncomputable def homeoCoord (e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) (n : ℕ) :
    surface (e (X 0)) n ≃ₜ (Fin 2 → ℂ) where
  toFun s := ![s.1 2, dual e.toAlgHom ![s.1 0, s.1 1] 1]
  invFun q := ⟨![dual e.symm.toAlgHom ![q 0 ^ n, q 1] 0, dual e.symm.toAlgHom ![q 0 ^ n, q 1] 1, q 0], by
    change q 0 ^ n = eval ![dual e.symm.toAlgHom ![q 0 ^ n, q 1] 0, dual e.symm.toAlgHom ![q 0 ^ n, q 1] 1] (e (X 0))
    rw [pair, eval_dual]
    simp⟩
  left_inv s := by
    have hs : s.1 2 ^ n = dual e.toAlgHom ![s.1 0, s.1 1] 0 := s.2
    have key : dual e.symm.toAlgHom ![s.1 2 ^ n, dual e.toAlgHom ![s.1 0, s.1 1] 1] = ![s.1 0, s.1 1] := by
      rw [hs, pair]; exact dual_dual e.symm _
    apply Subtype.ext
    funext i
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, key]
    fin_cases i <;> rfl
  right_inv q := by
    simp only [Matrix.cons_val]
    rw [pair, dual_dual]
    exact pair q
  continuous_toFun := by
    have h0 : Continuous fun s : surface (e (X 0)) n => ![s.1 0, s.1 1] := cont2
    have h1 := (continuous_apply 1).comp ((cont_dual e.toAlgHom).comp h0)
    refine continuous_pi fun i => ?_
    fin_cases i
    · have h : Continuous fun s : surface (e (X 0)) n => s.1 2 := (continuous_apply 2).comp continuous_subtype_val
      exact h
    · exact h1
  continuous_invFun := by
    have h0 : Continuous fun q : Fin 2 → ℂ => ![q 0 ^ n, q 1] :=
      continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
    have h1 (i : Fin 2) : Continuous fun q : Fin 2 → ℂ => dual e.symm.toAlgHom ![q 0 ^ n, q 1] i :=
      (continuous_apply i).comp ((cont_dual e.symm.toAlgHom).comp h0)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact h1 0
    · exact h1 1
    · exact continuous_apply 0

noncomputable def homeoOne (f : MvPolynomial (Fin 2) ℂ) : surface f 1 ≃ₜ (Fin 2 → ℂ) where
  toFun s := ![s.1 0, s.1 1]
  invFun q := ⟨![q 0, q 1, eval q f], by
    change (eval q f) ^ 1 = eval ![q 0, q 1] f
    rw [pair, pow_one]⟩
  left_inv s := by
    have hs : s.1 2 ^ 1 = eval ![s.1 0, s.1 1] f := s.2
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (pow_one (s.1 2) ▸ hs).symm
  right_inv q := pair q
  continuous_toFun := cont2
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact MvPolynomial.continuous_eval f

lemma sc {Y : Type} [TopologicalSpace Y] (h : Y ≃ₜ (Fin 2 → ℂ)) :
    Nonempty (Y ≃ₜ (Fin 2 → ℂ)) ∧ SimplyConnectedSpace Y := by
  have : ContractibleSpace Y := h.contractibleSpace
  exact ⟨⟨h⟩, inferInstance⟩

lemma graph (p : Polynomial ℂ) : IsCoordinate (X 1 - Polynomial.aeval (X 0) p) := by
  refine ⟨AlgEquiv.ofAlgHom (aeval ![X 1 - Polynomial.aeval (X 0) p, X 0])
    (aeval ![X 1, X 0 + Polynomial.aeval (X 1) p]) ?_ ?_, by simp⟩
  · refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i
    · simp
    · simp [← Polynomial.aeval_algHom_apply]
  · refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i
    · simp [← Polynomial.aeval_algHom_apply]
    · simp

end Y6_468904

theorem OMA.solution : type_of% @OMA.S_mo_468904_c2.main := by
  refine ⟨?_, Y6_468904.graph⟩
  rintro f n (⟨e, rfl⟩ | rfl)
  · exact Y6_468904.sc (Y6_468904.homeoCoord e n)
  · exact Y6_468904.sc (Y6_468904.homeoOne f)
