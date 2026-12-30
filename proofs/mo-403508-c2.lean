import OMAStatements.S_mo_403508_c2
import Mathlib

-- Credit: @TataSatyaPratheek
-- Proof. Linear algebra: for an alternating n-form v on an n-dimensional space R, an endomorphism T
-- and x : Fin n → R, ∑ⱼ v(x with xⱼ replaced by T xⱼ) = tr(T) · v(x). In a basis, v = v(basis) · det,
-- the j-th term is det(M with column j replaced by A·(column j of M)), which by Cramer's rule is the
-- (j,j) entry of adj(M)·A·M; summing, tr(adj(M)·A·M) = tr(A·M·adj(M)) = det(M)·tr(A). Here T is the
-- map r ↦ (e ⁅a k, b r⁆).2; the hypotheses on e, a, b are not needed.

namespace W57mo403508

open Matrix

theorem key {R : Type} [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R] {n : ℕ}
    (hn : Module.finrank ℝ R = n) (v : R [⋀^Fin n]→ₗ[ℝ] ℝ) (T : R →ₗ[ℝ] R) (x : Fin n → R) :
    ∑ j, v (Function.update x j (T (x j))) = LinearMap.trace ℝ R T * v x := by
  classical
  let bR := Module.finBasisOfFinrankEq ℝ R hn
  let M := bR.toMatrix x
  let A := LinearMap.toMatrix bR bR T
  have hv : ∀ y, v y = v bR * (bR.toMatrix y).det := by
    intro y
    conv_lhs => rw [v.eq_smul_basis_det bR]
    rw [AlternatingMap.smul_apply, Module.Basis.det_apply, smul_eq_mul]
  have hcol : ∀ j, bR.repr (x j) = fun i => M i j := by
    intro j
    funext i
    rfl
  have hterm : ∀ j, (bR.toMatrix (Function.update x j (T (x j)))).det = (M.adjugate * A * M) j j := by
    intro j
    rw [Module.Basis.toMatrix_update, ← LinearMap.toMatrix_mulVec_repr bR bR T, ← cramer_apply,
      cramer_eq_adjugate_mulVec, mulVec_mulVec, hcol j]
    simp only [mulVec, dotProduct, mul_apply]
    rfl
  have hsum : ∑ j, v (Function.update x j (T (x j))) = ∑ j, v bR * (M.adjugate * A * M) j j :=
    Finset.sum_congr rfl fun j _ => by rw [hv (Function.update x j (T (x j))), hterm]
  have htr : ∑ j, (M.adjugate * A * M) j j = A.trace * M.det := by
    change Matrix.trace (M.adjugate * A * M) = _
    rw [trace_mul_comm, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, smul_eq_mul, mul_comm]
  rw [hsum, hv x, ← Finset.mul_sum, htr, LinearMap.trace_eq_matrix_trace ℝ bR T]
  ring

end W57mo403508

theorem OMA.solution : type_of% @OMA.S_mo_403508_c2.main := by
  intro G K R _ _ _ _ _ _ _ _ _ a b e _ _ n hn v k x
  have h := W57mo403508.key hn v ((LinearMap.snd ℝ K R).comp ((e : G →ₗ[ℝ] K × R).comp
    ((LieAlgebra.ad ℝ G (a k)).comp (b : R →ₗ[ℝ] G)))) x
  rw [neg_mul, ← h]
  congr 1
