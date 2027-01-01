import OMAStatements.S_mo_112289_c2
import Mathlib

/-!
Proof for mo-112289-c2.

The four matrices are twice the matrices of left multiplication, on the quaternions with basis
1, i, j, k, by the Hurwitz units (-1 + i + j + k)/2, (-1 + i - j - k)/2, (-1 - i + j - k)/2,
(-1 - i - j + k)/2, a conjugacy class of elements of order 3 in the binary tetrahedral group.
Each is a root of x^2 + 2x + 4, has cube 8, is -1 plus a skew matrix (so i (A + 1) is Hermitian
and A is diagonalizable), and the set is closed under conjugation. A monomial matrix that is a
root of x^2 + 2x + 4 is diagonal (look at the entries (i, σ i) and (i, i) of the relation), so in
a common monomial basis two of them would commute, which they do not.
-/

namespace OMA.P112289c2

open Matrix OMA.S_mo_112289_c2

/-- A monomial matrix that is a root of `x^2 + 2x + 4` is diagonal. -/
lemma mono_diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsMonomial M)
    (hq : M * M + 2 • M + 4 • 1 = 0) : M.IsDiag := by
  obtain ⟨d, σ, e⟩ := hM
  have h : ∀ i j, M i j = if σ i = j then d i else 0 := by
    simp [e, PEquiv.toMatrix_apply, eq_comm]
  have hσ (i) : σ i = i := by_contra fun hne => by
    have e := congr($hq i (σ i))
    simp [mul_apply, h, hne, Ne.symm hne, ofNat_apply] at e
    have h0 : ∀ j, M i j = 0 := by simp [h, e]
    simpa [mul_apply, h0, ofNat_apply] using congr($hq i i)
  intro i j hij
  simp [h, hσ, hij]

/-- Twice the matrix of left multiplication by `(-1 + a i + b j + c k) / 2`. -/
def M (a b c : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, -a, -b, -c; a, -1, -c, b; b, c, -1, -a; c, -b, a, -1]

/-- The four matrices. -/
def G := ![M 1 1 1, M 1 (-1) (-1), M (-1) 1 (-1), M (-1) (-1) 1]

noncomputable def F (i : Fin 4) := (Int.castRingHom ℂ).mapMatrix (G i)

lemma F_quad (i) : F i * F i + 2 • F i + 4 • 1 = 0 := by
  simpa only [F, map_add, map_mul, map_nsmul, map_one, map_zero] using
    congrArg (Int.castRingHom ℂ).mapMatrix
      ((by decide : ∀ i, G i * G i + 2 • G i + 4 • 1 = 0) i)

lemma F_cube (i) : F i ^ 3 = 8 := by
  simpa only [F, map_pow, map_ofNat] using
    congrArg (Int.castRingHom ℂ).mapMatrix ((by decide : ∀ i, G i ^ 3 = 8) i)

lemma F_unit (i) : IsUnit (F i).det := (isUnit_pow_iff three_ne_zero).1 (by
  rw [← det_pow, F_cube, ← diagonal_ofNat 8, det_diagonal]
  simp)

lemma F_diag (i) : IsDiagonalizable (F i) := by
  have h : (Complex.I • (F i + 1)).IsHermitian := IsHermitian.ext fun a b => by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [F, G, M]
  refine ⟨h.eigenvectorUnitary, UnitaryGroup.det_isUnit _, ?_⟩
  rw [inv_eq_left_inv (Unitary.coe_star_mul_self h.eigenvectorUnitary)]
  have d := isDiag_diagonal (RCLike.ofReal ∘ h.eigenvalues : _ → ℂ)
  rw [← h.conjStarAlgAut_star_eigenvectorUnitary] at d
  simpa [mul_add, add_mul, smul_smul] using (d.smul (-Complex.I)).sub isDiag_one

lemma F_not : ¬ ∃ C : Matrix (Fin 4) (Fin 4) ℂ, IsUnit C.det ∧ ∀ i, IsMonomial (C⁻¹ * F i * C) := by
  rintro ⟨C, hC, h⟩
  have q : ∀ i, IsDiag (C⁻¹ * F i * C) := fun i => mono_diag _ (h i) (by
    have := congr(C⁻¹ * $(F_quad i) * C)
    simpa only [mul_add, add_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ hC,
      nonsing_inv_mul _ hC, mul_smul_comm, smul_mul_assoc, mul_one, mul_zero, zero_mul] using this)
  have c := (commute_diagonal (C⁻¹ * F 0 * C).diag (C⁻¹ * F 1 * C).diag).eq
  rw [(q 0).diagonal_diag, (q 1).diagonal_diag] at c
  have := congr(C * $c * C⁻¹)
  simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ hC, mul_nonsing_inv _ hC, mul_one, F,
    ← map_mul] at this
  exact (by decide : G 0 * G 1 ≠ G 1 * G 0) (map_injective Int.cast_injective this)

end OMA.P112289c2

theorem OMA.solution : type_of% @OMA.S_mo_112289_c2.main :=
  open OMA.P112289c2 Matrix in
  ⟨fun h => F_not (h 4 (Fin 4) F F_diag ⟨fun _ => 3, fun _ => three_pos,
      fun i => ⟨1, by simp, by simp [F_cube, ← diagonal_ofNat]⟩,
      fun i j => by simp [F_cube]⟩),
    fun h => F_not (h 4 (Fin 4) F (by simp)
      ((map_injective Int.cast_injective).comp (by decide : Function.Injective G)) F_unit F_diag
      fun i j => by
        obtain ⟨k, hk⟩ := (by decide : ∀ i j, ∃ k, G i * G j = G k * G i) i j
        exact ⟨k, by
          rw [show F i * F j = F k * F i by
              simpa only [F, map_mul] using congrArg (Int.castRingHom ℂ).mapMatrix hk,
            mul_nonsing_inv_cancel_right _ _ (F_unit i)]⟩)⟩
