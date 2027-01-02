import OMAStatements.S_mo_482481_c2
import Mathlib

open Polynomial Matrix

namespace OMA_Helpers

/-- Determinant of a product of linear factors evaluated at a matrix. -/
lemma det_aeval_roots {R : Type} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R)
    (s : Multiset R) :
    (aeval B (s.map fun a => X - C a).prod).det
      = (-1) ^ (n * s.card) * (s.map fun a => B.charpoly.eval a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h : (aeval B (X - C a)).det = (-1) ^ n * B.charpoly.eval a := by
      rw [Matrix.eval_charpoly, map_sub, aeval_X, aeval_C, ← neg_sub, Matrix.det_neg,
        Fintype.card_fin]
      rfl
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Matrix.det_mul, ih, h,
      Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    ring

/-- Over an algebraically closed field, `det q(B) = Res(charpoly B, q)`. -/
lemma det_aeval_closed {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (q : K[X]) :
    (aeval B q).det = B.charpoly.resultant q n q.natDegree := by
  have hq : q.Splits := IsAlgClosed.splits q
  rw [resultant_comm, resultant_eq_prod_eval q B.charpoly n (by simp) hq]
  conv_lhs => rw [hq.eq_prod_roots]
  rw [map_mul, Matrix.det_mul, det_aeval_roots, ← hq.natDegree_eq_card_roots, aeval_C,
    Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal]
  have hc : (∏ i, algebraMap K (Fin n → K) q.leadingCoeff i) = q.leadingCoeff ^ n := by simp
  rw [hc]
  ring

/-- Over any domain, `det q(B) = Res(charpoly B, q)`. -/
lemma det_aeval_domain {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (q : R[X]) :
    (aeval B q).det = B.charpoly.resultant q n q.natDegree := by
  let K := AlgebraicClosure (FractionRing R)
  have hinj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K]
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R _)
  apply hinj
  have h := det_aeval_closed (B.map (algebraMap R K)) (q.map (algebraMap R K))
  rw [natDegree_map_eq_of_injective hinj, Matrix.charpoly_map, resultant_map_map] at h
  rw [← h, RingHom.map_det]
  congr 1
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply (Algebra.ofId R K).mapMatrix B q).symm

/-- Matrix entries of the commutator operator in the standard basis. -/
lemma ad_entry {F : Type} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (i j k l : Fin n) :
    LinearMap.toMatrix (Matrix.stdBasis F (Fin n) (Fin n)) (Matrix.stdBasis F (Fin n) (Fin n))
      (LinearMap.mulLeft F A - LinearMap.mulRight F A) (i, j) (k, l)
      = A i k * (1 : Matrix (Fin n) (Fin n) F) j l
        - (1 : Matrix (Fin n) (Fin n) F) i k * A l j := by
  rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  simp [Matrix.stdBasis, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, ite_and,
    eq_comm]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_482481_c2.main := by
  intro F _ n A
  dsimp only
  set p : F[X][X] := A.charpoly.map C with hp
  have hpB : (Aᵀ.map (C : F →+* F[X])).charpoly = p := by
    rw [Matrix.charpoly_map, Matrix.charpoly_transpose]
  have hdeg : (p.comp (X + C X)).natDegree = n := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hp,
      natDegree_map_eq_of_injective C_injective]
    simp
  have key := OMA_Helpers.det_aeval_domain (Aᵀ.map (C : F →+* F[X])) (p.comp (X + C X))
  rw [hdeg, hpB] at key
  rw [← key, ← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin n) (Fin n))]
  let N : Matrix (Fin n) (Fin n) F[X][X] :=
    Matrix.scalar (Fin n) (X + C X) - (A.map (C : F →+* F[X])).map (C : F[X] →+* F[X][X])
  have hN : p.comp (X + C X) = N.det := by
    have h := Matrix.eval_charpoly ((A.map (C : F →+* F[X])).map (C : F[X] →+* F[X][X])) (X + C X)
    rw [Matrix.charpoly_map, Matrix.charpoly_map, eval_map] at h
    exact h
  rw [hN]
  have hd := Matrix.det_det (M := N)
    (f := (aeval (R := F[X]) (Aᵀ.map (C : F →+* F[X]))).toRingHom)
  refine Eq.trans ?_ hd.symm
  unfold Matrix.charpoly
  congr 1
  ext1 ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.charmatrix_apply, OMA_Helpers.ad_entry]
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [N, hik, hjl, Matrix.one_apply, Matrix.algebraMap_matrix_apply]
  all_goals ring
