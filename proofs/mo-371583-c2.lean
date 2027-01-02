import OMAStatements.S_mo_371583_c2
import Mathlib

open Matrix ComplexOrder OMA.S_mo_371583_c2

namespace Mo371583c2

variable {n : ℕ}

lemma exists_congr (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ (X : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℝ),
      Xᴴ * B * X = 1 ∧ Xᴴ * A * X = diagonal (fun i => (l i : ℂ)) := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin n) (Fin n) ℂ, B = Sᴴ * S := by
    open scoped MatrixOrder in
    obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.posSemidef.nonneg
    exact ⟨S, hS⟩
  have hSu : IsUnit S := by
    have h1 := hB.isUnit
    rw [hS] at h1
    rw [Matrix.isUnit_iff_isUnit_det] at h1 ⊢
    rw [det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  have hSd := (Matrix.isUnit_iff_isUnit_det _).1 hSu
  have hT : ((S⁻¹)ᴴ * A * S⁻¹).IsHermitian := by
    simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  let U : Matrix (Fin n) (Fin n) ℂ := hT.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hT.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose] using this
  refine ⟨S⁻¹ * U, hT.eigenvalues, ?_, ?_⟩
  · have e1 : (S⁻¹)ᴴ * Sᴴ = 1 := by
      rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ hSd, conjTranspose_one]
    calc (S⁻¹ * U)ᴴ * B * (S⁻¹ * U) = Uᴴ * ((S⁻¹)ᴴ * Sᴴ) * (S * S⁻¹) * U := by
          rw [hS]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [e1, Matrix.mul_nonsing_inv _ hSd]; simp [hU]
  · have h := hT.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    have e : (S⁻¹ * U)ᴴ * A * (S⁻¹ * U) = Uᴴ * ((S⁻¹)ᴴ * A * S⁻¹) * U := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [e]
    exact h

lemma sum_mul_apply {A B : Matrix (Fin n) (Fin n) ℂ} {P : ℝ →₀ Matrix (Fin n) (Fin n) ℂ}
    (h : IsPencilResolution A B P) (ν : ℝ) :
    (∑ μ ∈ P.support, (μ : ℂ) • P μ) * P ν = (ν : ℂ) • P ν ∧
    P ν * (∑ μ ∈ P.support, (μ : ℂ) • P μ) = (ν : ℂ) • P ν := by
  classical
  constructor
  · rw [Finset.sum_mul, Finset.sum_eq_single ν]
    · rw [Matrix.smul_mul, h.idem]
    · intro μ _ hμ
      rw [Matrix.smul_mul, h.orth _ _ hμ, smul_zero]
    · intro hν
      simp [Finsupp.notMem_support_iff.1 hν]
  · rw [Finset.mul_sum, Finset.sum_eq_single ν]
    · rw [Matrix.mul_smul, h.idem]
    · intro μ _ hμ
      rw [Matrix.mul_smul, h.orth _ _ hμ.symm, smul_zero]
    · intro hν
      simp [Finsupp.notMem_support_iff.1 hν]

lemma eq_mul_sum {A B : Matrix (Fin n) (Fin n) ℂ} {P : ℝ →₀ Matrix (Fin n) (Fin n) ℂ}
    (h : IsPencilResolution A B P) : A = B * ∑ μ ∈ P.support, (μ : ℂ) • P μ := by
  have := h.resolves 0
  simp only [zero_smul, sub_zero] at this
  rw [this, Finset.mul_sum]
  simp

lemma unique {A B : Matrix (Fin n) (Fin n) ℂ} (hB : B.PosDef)
    {P Q : ℝ →₀ Matrix (Fin n) (Fin n) ℂ}
    (hP : IsPencilResolution A B P) (hQ : IsPencilResolution A B Q) : Q = P := by
  classical
  have hK : ∑ μ ∈ Q.support, (μ : ℂ) • Q μ = ∑ μ ∈ P.support, (μ : ℂ) • P μ :=
    hB.isUnit.mul_left_cancel ((eq_mul_sum hQ).symm.trans (eq_mul_sum hP))
  have hz : ∀ μ ν, μ ≠ ν → Q μ * P ν = 0 := by
    intro μ ν hne
    have h1 := (sum_mul_apply hQ μ).2
    have h2 := (sum_mul_apply hP ν).1
    rw [hK] at h1
    have h3 : (μ : ℂ) • (Q μ * P ν) = (ν : ℂ) • (Q μ * P ν) := by
      rw [← Matrix.smul_mul, ← h1, Matrix.mul_assoc, h2, Matrix.mul_smul]
    have h4 : ((μ : ℂ) - ν) • (Q μ * P ν) = 0 := by rw [sub_smul, h3, sub_self]
    rcases smul_eq_zero.1 h4 with h5 | h5
    · exact absurd (by exact_mod_cast sub_eq_zero.1 h5) hne
    · exact h5
  ext1 μ
  have e1 : Q μ = Q μ * P μ := by
    conv_lhs => rw [← Matrix.mul_one (Q μ), ← hP.total, Finset.mul_sum]
    refine Finset.sum_eq_single μ (fun ν _ h => hz _ _ h.symm) fun h => ?_
    simp [Finsupp.notMem_support_iff.1 h]
  have e2 : P μ = Q μ * P μ := by
    conv_lhs => rw [← Matrix.one_mul (P μ), ← hQ.total, Finset.sum_mul]
    refine Finset.sum_eq_single μ (fun ν _ h => hz _ _ h) fun h => ?_
    simp [Finsupp.notMem_support_iff.1 h]
  rw [e1, ← e2]

/-- The coordinate projection onto the indices with `l i = μ`. -/
noncomputable def E (l : Fin n → ℝ) (μ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => if l i = μ then 1 else 0)

lemma E_eq_zero (l : Fin n → ℝ) (μ : ℝ) : E l μ = 0 ↔ ∀ i, l i ≠ μ := by
  constructor
  · intro h i hi
    have := congrFun (congrFun h i) i
    simp [E, hi] at this
  · intro h
    simp [E, h]

end Mo371583c2

open Mo371583c2 in
theorem OMA.solution : type_of% @OMA.S_mo_371583_c2.main := by
  classical
  intro n A B hA hB
  obtain ⟨X, l, hX, hXA⟩ := exists_congr A B hA hB
  have hYX : Xᴴ * B * X = 1 := hX
  have hXY : X * (Xᴴ * B) = 1 := mul_eq_one_comm.1 hYX
  have hYX' : B * X * Xᴴ = 1 := by
    have := congrArg conjTranspose hXY
    simpa [conjTranspose_mul, hB.isHermitian.eq, Matrix.mul_assoc] using this
  have hBd : B = B * X * (1 : Matrix (Fin n) (Fin n) ℂ) * (Xᴴ * B) := by
    rw [Matrix.mul_one, ← Matrix.mul_assoc, hYX', Matrix.one_mul]
  have hAd : A = B * X * diagonal (fun i => (l i : ℂ)) * (Xᴴ * B) := by
    rw [← hXA]
    calc A = (B * X * Xᴴ) * A * (X * (Xᴴ * B)) := by rw [hYX', hXY]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  let p : ℝ → Matrix (Fin n) (Fin n) ℂ := fun μ => X * E l μ * (Xᴴ * B)
  have hp0 : ∀ μ, p μ = 0 ↔ ∀ i, l i ≠ μ := by
    intro μ
    rw [← E_eq_zero]
    constructor
    · intro h
      calc E l μ = (Xᴴ * B * X) * E l μ * (Xᴴ * B * X) := by rw [hYX]; simp
        _ = Xᴴ * B * p μ * X := by simp only [p, Matrix.mul_assoc]
        _ = 0 := by rw [h]; simp
    · intro h
      simp [p, h]
  let P : ℝ →₀ Matrix (Fin n) (Fin n) ℂ := Finsupp.onFinset (Finset.univ.image l) p (by
    intro μ hμ
    by_contra hm
    exact hμ ((hp0 μ).2 fun i hi => hm (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)))
  have hPp : ∀ μ, P μ = p μ := fun μ => rfl
  have hsub : P.support ⊆ Finset.univ.image l := Finsupp.support_onFinset_subset
  have hsum : ∀ c : ℝ → ℂ, ∑ μ ∈ P.support, c μ • P μ
      = X * diagonal (fun i => c (l i)) * (Xᴴ * B) := by
    intro c
    rw [Finset.sum_subset hsub (fun μ _ h => by rw [Finsupp.notMem_support_iff.1 h, smul_zero])]
    have : diagonal (fun i => c (l i)) = ∑ μ ∈ Finset.univ.image l, c μ • E l μ := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        simp [E]
      · simp [E, hij]
    rw [this, Finset.mul_sum, Finset.sum_mul]
    simp [hPp, p]
  have hpencil : ∀ z : ℂ, A - z • B
      = B * X * diagonal (fun i => (l i : ℂ) - z) * (Xᴴ * B) := by
    intro z
    have : diagonal (fun i => (l i : ℂ) - z)
        = diagonal (fun i => (l i : ℂ)) - z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, ← hAd, Matrix.mul_smul, Matrix.smul_mul, ← hBd]
  have hdet : ∀ z : ℂ, (A - z • B).det = 0 ↔ ∃ i, (l i : ℂ) = z := by
    intro z
    have hdd : (B * X).det * (Xᴴ * B).det ≠ 0 := by
      have h1 := congrArg det hYX'
      have h2 := congrArg det hXY
      rw [det_mul, det_one] at h1 h2
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h2)
    rw [hpencil, det_mul, det_mul, mul_right_comm, mul_eq_zero, or_iff_right hdd, det_diagonal,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hres : IsPencilResolution A B P := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro μ
      rw [hPp]
      calc p μ * p μ = X * E l μ * (Xᴴ * B * X) * E l μ * (Xᴴ * B) := by
            simp only [p, Matrix.mul_assoc]
        _ = p μ := by
            rw [hYX, Matrix.mul_one, Matrix.mul_assoc X]
            have : E l μ * E l μ = E l μ := by
              rw [E, diagonal_mul_diagonal]
              congr 1
              funext i
              by_cases h : l i = μ <;> simp [h]
            rw [this]
    · intro μ ν hne
      rw [hPp, hPp]
      calc p μ * p ν = X * E l μ * (Xᴴ * B * X) * E l ν * (Xᴴ * B) := by
            simp only [p, Matrix.mul_assoc]
        _ = 0 := by
            have : E l μ * E l ν = 0 := by
              rw [E, E, diagonal_mul_diagonal, ← diagonal_zero]
              congr 1
              funext i
              by_cases h : l i = μ
              · simp [h, hne]
              · simp [h]
            rw [hYX, Matrix.mul_one, Matrix.mul_assoc X, this]
            simp
    · have := hsum (fun _ => 1)
      simpa [hXY] using this
    · intro μ
      have hE : (E l μ)ᴴ = E l μ := by
        rw [E, diagonal_conjTranspose]
        congr 1
        funext i
        by_cases h : l i = μ <;> simp [h]
      rw [hPp, IsHermitian]
      simp only [p, conjTranspose_mul, conjTranspose_conjTranspose, hB.isHermitian.eq, hE,
        Matrix.mul_assoc]
    · intro z
      have := hsum (fun μ => (μ : ℂ) - z)
      rw [hpencil, Matrix.mul_assoc B, Matrix.mul_assoc B, ← this, Finset.mul_sum]
      simp
  refine ⟨P, hres, fun Q hQ => unique hB hres hQ, ?_, ?_⟩
  · intro μ
    rw [hdet, hPp, Ne, hp0]
    push Not
    simp
  · intro z hz
    obtain ⟨i, hi⟩ := (hdet z).1 hz
    exact ⟨l i, hi.symm⟩
