import OMAStatements.S_mo_259202_c2
import Mathlib

/-!
Proof: `σ = aeval ![x - 2yΔ - aΔ², y + aΔ]` and `τ = aeval ![x + 2yΔ - aΔ², y - aΔ]` are
inverse (checked on `x`, `y` by `ring`); for `a ≠ 0` the coefficient of `y²` in `σ y` is `a`,
while it is `0` in every affine or triangular image of `y`.
-/

namespace W8MO259202

open MvPolynomial OMA.S_mo_259202_c2

variable {D : Type} [CommRing D]

noncomputable def σ (a : D) : MvPolynomial (Fin 2) D →ₐ[D] MvPolynomial (Fin 2) D :=
  aeval ![X 0 - 2 * X 1 * Δ a - C a * Δ a ^ 2, X 1 + C a * Δ a]

noncomputable def τ (a : D) : MvPolynomial (Fin 2) D →ₐ[D] MvPolynomial (Fin 2) D :=
  aeval ![X 0 + 2 * X 1 * Δ a - C a * Δ a ^ 2, X 1 - C a * Δ a]

lemma στ (a : D) : (σ a).comp (τ a) = AlgHom.id D _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, AlgHom.comp_apply, AlgHom.id_apply, σ, τ, Δ,
      aeval_X, aeval_C, algebraMap_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

lemma τσ (a : D) : (τ a).comp (σ a) = AlgHom.id D _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, AlgHom.comp_apply, AlgHom.id_apply, σ, τ, Δ,
      aeval_X, aeval_C, algebraMap_eq, map_sub, map_add, map_mul, map_pow, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

noncomputable def N (a : D) : MvPolynomial (Fin 2) D ≃ₐ[D] MvPolynomial (Fin 2) D :=
  AlgEquiv.ofAlgHom (σ a) (τ a) (στ a) (τσ a)

lemma m_ne (n : ℕ) : (Finsupp.single (0 : Fin 2) n) ≠ Finsupp.single 1 2 := by
  intro h
  have := congrArg (fun f => f 1) h
  simp at this

lemma coeff_y2 (a : D) : coeff (Finsupp.single 1 2) (X 1 + C a * Δ a) = a := by
  have h1 : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 1 2 := by
    intro h; have := congrArg (fun f => f 1) h; simp at this
  have h0 : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 2 := m_ne 1
  unfold Δ
  rw [coeff_add, coeff_C_mul, coeff_add, coeff_C_mul, coeff_X, coeff_X, coeff_X_pow]
  simp [h1, h0]

lemma coeff_aeval (p : Polynomial D) :
    coeff (Finsupp.single 1 2) (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) D) p) = 0 := by
  rw [Polynomial.aeval_eq_sum_range, coeff_sum]
  apply Finset.sum_eq_zero
  intro n _
  rw [coeff_smul, coeff_X_pow, if_neg (m_ne n), smul_zero]

end W8MO259202

open MvPolynomial OMA.S_mo_259202_c2 W8MO259202 in
theorem OMA.solution : type_of% @OMA.S_mo_259202_c2.main := by
  intro D _ a
  have hX0 : N a (X 0) = X 0 - 2 * X 1 * Δ a - C a * Δ a ^ 2 := by simp [N, σ]
  have hX1 : N a (X 1) = X 1 + C a * Δ a := by simp [N, σ]
  have hs : ∀ p, (N a).symm p = τ a p := fun p => rfl
  refine ⟨N a, hX0, hX1, ?_, ?_, ?_, ?_⟩
  · have : N a (Δ a) = C a * N a (X 0) + N a (X 1) ^ 2 := by
      have hC : N a (C a) = C a := by simp [N, σ]
      simp only [Δ, map_add, map_mul, map_pow, hC]
    rw [this, hX0, hX1]
    unfold Δ
    ring
  · rw [hs]; simp [τ]
  · rw [hs]; simp [τ]
  · intro ha
    have hc := coeff_y2 a
    constructor
    · rintro ⟨a', b, c, d, e, f, -, h⟩
      rw [hX1] at h
      rw [h] at hc
      have h1 : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 1 2 := by
        intro h; have := congrArg (fun f => f 1) h; simp at this
      have h0' : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := by
        intro h; have := congrArg (fun f => f 1) h; simp at this
      simp [coeff_add, coeff_C_mul, coeff_X, coeff_C, m_ne 1, h1, h0'] at hc
      exact ha hc.symm
    · rintro ⟨a', b, c, p, -, h⟩
      rw [hX1] at h
      rw [h, coeff_add, coeff_aeval, coeff_C_mul, coeff_X] at hc
      have h1 : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 1 2 := by
        intro h; have := congrArg (fun f => f 1) h; simp at this
      simp [h1] at hc
      exact ha hc.symm
