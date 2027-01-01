import OMAStatements.S_mo_112289_c2
import Mathlib

/-!
Proof for mo-112289-c2.

The four matrices A0, ..., A3 are twice the matrices of left multiplication, on the
quaternions with basis 1, i, j, k, by the Hurwitz units (-1 + i + j + k)/2, (-1 + i - j - k)/2,
(-1 - i + j - k)/2, (-1 - i - j + k)/2, a conjugacy class of elements of order 3 in the binary
tetrahedral group. Each is a root of x^2 + 2x + 4, has cube 8, is diagonalizable with
eigenvalues -1 + s, -1 - s where s^2 = -3, and the set is closed under conjugation. A monomial
matrix that is a root of x^2 + 2x + 4 is diagonal (look at the entries (i, σ i) and (i, i) of
the relation), so in a common monomial basis A0 and A1 would both be diagonal and would
commute, which they do not.
-/

namespace OMA.P112289c2

open Matrix OMA.S_mo_112289_c2

lemma entry {n : ℕ} (d : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (diagonal d * σ.permMatrix ℂ) i j = if σ i = j then d i else 0 := by
  rw [Matrix.diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp [Equiv.toPEquiv_apply, eq_comm]

lemma entry_sq {n : ℕ} (d : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((diagonal d * σ.permMatrix ℂ) * (diagonal d * σ.permMatrix ℂ)) i j =
      d i * (if σ (σ i) = j then d (σ i) else 0) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · rw [entry, entry]; simp
  · intro b _ hb
    rw [entry, if_neg (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A monomial matrix that is a root of `x^2 + 2x + 4` is diagonal. -/
lemma mono_diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsMonomial M)
    (hq : M * M + (2 : ℂ) • M + (4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 0) :
    ∃ d : Fin n → ℂ, M = diagonal d := by
  obtain ⟨d, σ, rfl⟩ := hM
  have hσ : ∀ i, σ i = i := by
    intro i
    by_contra hne
    have hne2 : σ (σ i) ≠ σ i := fun h => hne (σ.injective h)
    have e1 := congrFun (congrFun hq i) (σ i)
    have e2 := congrFun (congrFun hq i) i
    simp only [Matrix.add_apply, Matrix.smul_apply, entry_sq, entry, Matrix.one_apply,
      Matrix.zero_apply, if_neg hne2, if_neg hne, if_neg (Ne.symm hne), if_true, smul_eq_mul,
      mul_zero, add_zero, zero_add, mul_one] at e1 e2
    have hd : d i = 0 := by
      have : (2 : ℂ) * d i = 0 := by simpa using e1
      simpa using this
    rw [hd] at e2
    norm_num at e2
  refine ⟨d, ?_⟩
  ext i j
  rw [entry, hσ, Matrix.diagonal_apply]

lemma conj_quad {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ) (hC : IsUnit C.det)
    (hA : A * A + (2 : ℂ) • A + (4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 0) :
    (C⁻¹ * A * C) * (C⁻¹ * A * C) + (2 : ℂ) • (C⁻¹ * A * C) +
      (4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  have h1 : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  have h2 : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC
  have e : (C⁻¹ * A * C) * (C⁻¹ * A * C) = C⁻¹ * (A * A) * C := by
    calc (C⁻¹ * A * C) * (C⁻¹ * A * C) = C⁻¹ * A * (C * C⁻¹) * A * C := by
          simp only [Matrix.mul_assoc]
      _ = C⁻¹ * (A * A) * C := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have e2 : (C⁻¹ * A * C) * (C⁻¹ * A * C) + (2 : ℂ) • (C⁻¹ * A * C) +
      (4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      C⁻¹ * (A * A + (2 : ℂ) • A + (4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * C := by
    rw [e]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      h2]
  rw [e2, hA]
  simp

/-- Two non-commuting roots of `x^2 + 2x + 4` are not monomial in a common basis. -/
lemma no_mono {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ)
    (hA : A * A + (2 : ℂ) • A + (4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 0)
    (hB : B * B + (2 : ℂ) • B + (4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 0)
    (hne : A * B ≠ B * A) (hC : IsUnit C.det)
    (h1 : IsMonomial (C⁻¹ * A * C)) (h2 : IsMonomial (C⁻¹ * B * C)) : False := by
  obtain ⟨d1, e1⟩ := mono_diag _ h1 (conj_quad A C hC hA)
  obtain ⟨d2, e2⟩ := mono_diag _ h2 (conj_quad B C hC hB)
  have c1 : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  have hcomm : (C⁻¹ * A * C) * (C⁻¹ * B * C) = (C⁻¹ * B * C) * (C⁻¹ * A * C) := by
    rw [e1, e2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have f : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      C * ((C⁻¹ * X * C) * (C⁻¹ * Y * C)) * C⁻¹ = X * Y := by
    intro X Y
    calc C * ((C⁻¹ * X * C) * (C⁻¹ * Y * C)) * C⁻¹
        = (C * C⁻¹) * X * (C * C⁻¹) * Y * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X * Y := by rw [c1]; simp
  apply hne
  rw [← f A B, ← f B A, hcomm]

lemma diag_of {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (P Q : Matrix (Fin n) (Fin n) ℂ)
    (D : Fin n → ℂ) (h1 : Q * P = 1) (h2 : Q * A * P = diagonal D) : IsDiagonalizable A := by
  refine ⟨P, Matrix.isUnit_det_of_left_inverse h1, ?_⟩
  rw [Matrix.inv_eq_left_inv h1, h2]
  exact Matrix.isDiag_diagonal D

/-- Twice the matrix of left multiplication by a Hurwitz unit of order 3. -/
noncomputable def A0 : Matrix (Fin 4) (Fin 4) ℂ := !![-1, -1, -1, -1; 1, -1, -1, 1; 1, 1, -1, -1; 1, -1, 1, -1]

/-- The inverse of `A0`. -/
noncomputable def X0 : Matrix (Fin 4) (Fin 4) ℂ := !![-1/4, 1/4, 1/4, 1/4; -1/4, -1/4, 1/4, -1/4; -1/4, -1/4, -1/4, 1/4; -1/4, 1/4, -1/4, -1/4]

/-- Twice the matrix of left multiplication by a Hurwitz unit of order 3. -/
noncomputable def A1 : Matrix (Fin 4) (Fin 4) ℂ := !![-1, -1, 1, 1; 1, -1, 1, -1; -1, -1, -1, -1; -1, 1, 1, -1]

/-- The inverse of `A1`. -/
noncomputable def X1 : Matrix (Fin 4) (Fin 4) ℂ := !![-1/4, 1/4, -1/4, -1/4; -1/4, -1/4, -1/4, 1/4; 1/4, 1/4, -1/4, 1/4; 1/4, -1/4, -1/4, -1/4]

/-- Twice the matrix of left multiplication by a Hurwitz unit of order 3. -/
noncomputable def A2 : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 1, -1, 1; -1, -1, 1, 1; 1, -1, -1, 1; -1, -1, -1, -1]

/-- The inverse of `A2`. -/
noncomputable def X2 : Matrix (Fin 4) (Fin 4) ℂ := !![-1/4, -1/4, 1/4, -1/4; 1/4, -1/4, -1/4, -1/4; -1/4, 1/4, -1/4, -1/4; 1/4, 1/4, 1/4, -1/4]

/-- Twice the matrix of left multiplication by a Hurwitz unit of order 3. -/
noncomputable def A3 : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 1, 1, -1; -1, -1, -1, -1; -1, 1, -1, 1; 1, 1, -1, -1]

/-- The inverse of `A3`. -/
noncomputable def X3 : Matrix (Fin 4) (Fin 4) ℂ := !![-1/4, -1/4, -1/4, 1/4; 1/4, -1/4, 1/4, 1/4; 1/4, -1/4, -1/4, -1/4; -1/4, -1/4, 1/4, -1/4]

lemma quad0 : A0 * A0 + (2 : ℂ) • A0 + (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma inv0 : A0 * X0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, X0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma cube0 : A0 ^ 3 = (8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma diag0 : IsDiagonalizable A0 := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = -3 := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by norm_num)
  refine diag_of (!![s, -1, -s, -1; 1, s, 1, -s; 1, 1, 1, 1; 1, -1, 1, -1]) (!![-s/6, 0, 1/4 - s/12, s/12 + 1/4; 0, -s/6, s/12 + 1/4, s/12 - 1/4; s/6, 0, s/12 + 1/4, 1/4 - s/12; 0, s/6, 1/4 - s/12, -s/12 - 1/4]) ![-1 + s, -1 + s, -1 - s, -1 - s] ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
      (try simp only [hs]) <;> (try ring_nf)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A0, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] <;> ring_nf <;>
      (try simp only [hs]) <;> (try ring_nf)

lemma conj00 : A0 * A0 = A0 * A0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, A0, A0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj01 : A0 * A1 = A3 * A0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, A1, A3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj02 : A0 * A2 = A1 * A0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, A2, A1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj03 : A0 * A3 = A2 * A0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, A3, A2, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma quad1 : A1 * A1 + (2 : ℂ) • A1 + (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma inv1 : A1 * X1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, X1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma cube1 : A1 ^ 3 = (8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma diag1 : IsDiagonalizable A1 := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = -3 := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by norm_num)
  refine diag_of (!![s, -1, -s, -1; 1, s, 1, -s; -1, -1, -1, -1; -1, 1, -1, 1]) (!![-s/6, 0, s/12 - 1/4, -s/12 - 1/4; 0, -s/6, -s/12 - 1/4, 1/4 - s/12; s/6, 0, -s/12 - 1/4, s/12 - 1/4; 0, s/6, s/12 - 1/4, s/12 + 1/4]) ![-1 + s, -1 + s, -1 - s, -1 - s] ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
      (try simp only [hs]) <;> (try ring_nf)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] <;> ring_nf <;>
      (try simp only [hs]) <;> (try ring_nf)

lemma conj10 : A1 * A0 = A2 * A1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, A0, A2, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj11 : A1 * A1 = A1 * A1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, A1, A1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj12 : A1 * A2 = A3 * A1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, A2, A3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj13 : A1 * A3 = A0 * A1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A1, A3, A0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma quad2 : A2 * A2 + (2 : ℂ) • A2 + (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma inv2 : A2 * X2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, X2, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma cube2 : A2 ^ 3 = (8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma diag2 : IsDiagonalizable A2 := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = -3 := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by norm_num)
  refine diag_of (!![s, 1, -s, 1; -1, s, -1, -s; 1, -1, 1, -1; -1, -1, -1, -1]) (!![-s/6, 0, 1/4 - s/12, -s/12 - 1/4; 0, -s/6, -s/12 - 1/4, s/12 - 1/4; s/6, 0, s/12 + 1/4, s/12 - 1/4; 0, s/6, s/12 - 1/4, -s/12 - 1/4]) ![-1 + s, -1 + s, -1 - s, -1 - s] ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
      (try simp only [hs]) <;> (try ring_nf)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A2, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] <;> ring_nf <;>
      (try simp only [hs]) <;> (try ring_nf)

lemma conj20 : A2 * A0 = A3 * A2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, A0, A3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj21 : A2 * A1 = A0 * A2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, A1, A0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj22 : A2 * A2 = A2 * A2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, A2, A2, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj23 : A2 * A3 = A1 * A2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A2, A3, A1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma quad3 : A3 * A3 + (2 : ℂ) • A3 + (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma inv3 : A3 * X3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A3, X3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma cube3 : A3 ^ 3 = (8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma diag3 : IsDiagonalizable A3 := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = -3 := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by norm_num)
  refine diag_of (!![s, 1, -s, 1; -1, s, -1, -s; -1, 1, -1, 1; 1, 1, 1, 1]) (!![-s/6, 0, s/12 - 1/4, s/12 + 1/4; 0, -s/6, s/12 + 1/4, 1/4 - s/12; s/6, 0, -s/12 - 1/4, 1/4 - s/12; 0, s/6, 1/4 - s/12, s/12 + 1/4]) ![-1 + s, -1 + s, -1 - s, -1 - s] ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
      (try simp only [hs]) <;> (try ring_nf)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A3, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] <;> ring_nf <;>
      (try simp only [hs]) <;> (try ring_nf)

lemma conj30 : A3 * A0 = A1 * A3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A3, A0, A1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj31 : A3 * A1 = A2 * A3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A3, A1, A2, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj32 : A3 * A2 = A0 * A3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A3, A2, A0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma conj33 : A3 * A3 = A3 * A3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A3, A3, A3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The family of the four matrices. -/
noncomputable def F : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![A0, A1, A2, A3]

lemma F_quad (i : Fin 4) :
    F i * F i + (2 : ℂ) • F i + (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
  fin_cases i
  · exact quad0
  · exact quad1
  · exact quad2
  · exact quad3

lemma F_diag (i : Fin 4) : IsDiagonalizable (F i) := by
  fin_cases i
  · exact diag0
  · exact diag1
  · exact diag2
  · exact diag3

lemma F_cube (i : Fin 4) : F i ^ 3 = (8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases i
  · exact cube0
  · exact cube1
  · exact cube2
  · exact cube3

lemma F_unit (i : Fin 4) : IsUnit (F i).det := by
  fin_cases i
  · exact Matrix.isUnit_det_of_right_inverse inv0
  · exact Matrix.isUnit_det_of_right_inverse inv1
  · exact Matrix.isUnit_det_of_right_inverse inv2
  · exact Matrix.isUnit_det_of_right_inverse inv3

lemma F_ne : F 0 * F 1 ≠ F 1 * F 0 := by
  intro h
  have h2 := congrFun (congrFun h 0) 2
  simp [F, A0, A1, Matrix.mul_apply, Fin.sum_univ_four] at h2
  norm_num at h2

lemma F_inj : Function.Injective F := by
  intro i j h
  have h0 := congrFun (congrFun h 0) 1
  have h1 := congrFun (congrFun h 0) 2
  fin_cases i <;> fin_cases j <;> first | rfl |
    (exfalso; revert h0 h1; simp [F, A0, A1, A2, A3]; try norm_num)

lemma close (i : Fin 4) {X Y : Matrix (Fin 4) (Fin 4) ℂ} (h : F i * X = Y * F i) :
    F i * X * (F i)⁻¹ = Y := by
  rw [h, Matrix.mul_nonsing_inv_cancel_right _ _ (F_unit i)]

lemma F_conj (i j : Fin 4) : ∃ k, F i * F j * (F i)⁻¹ = F k := by
  fin_cases i <;> fin_cases j
  · exact ⟨0, close 0 conj00⟩
  · exact ⟨3, close 0 conj01⟩
  · exact ⟨1, close 0 conj02⟩
  · exact ⟨2, close 0 conj03⟩
  · exact ⟨2, close 1 conj10⟩
  · exact ⟨1, close 1 conj11⟩
  · exact ⟨3, close 1 conj12⟩
  · exact ⟨0, close 1 conj13⟩
  · exact ⟨3, close 2 conj20⟩
  · exact ⟨0, close 2 conj21⟩
  · exact ⟨2, close 2 conj22⟩
  · exact ⟨1, close 2 conj23⟩
  · exact ⟨1, close 3 conj30⟩
  · exact ⟨2, close 3 conj31⟩
  · exact ⟨0, close 3 conj32⟩
  · exact ⟨3, close 3 conj33⟩

lemma F_not (C : Matrix (Fin 4) (Fin 4) ℂ) (hC : IsUnit C.det)
    (h : ∀ i, IsMonomial (C⁻¹ * F i * C)) : False :=
  no_mono (F 0) (F 1) C (F_quad 0) (F_quad 1) F_ne hC (h 0) (h 1)

lemma notA : ¬ ClaimA := by
  intro hA
  obtain ⟨C, hC, h⟩ := hA 4 (Fin 4) F F_diag ⟨fun _ => 3, fun _ => by norm_num, fun i => by
    rw [F_cube]
    exact diag_of 1 1 (fun _ => 8) (by simp) (by
      ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply]), fun i j => by rw [F_cube, F_cube]⟩
  exact F_not C hC h

lemma notB : ¬ ClaimB := by
  intro hB
  obtain ⟨C, hC, h⟩ := hB 4 (Fin 4) F (by simp) F_inj F_unit F_diag F_conj
  exact F_not C hC h

end OMA.P112289c2

theorem OMA.solution : type_of% @OMA.S_mo_112289_c2.main :=
  ⟨OMA.P112289c2.notA, OMA.P112289c2.notB⟩
