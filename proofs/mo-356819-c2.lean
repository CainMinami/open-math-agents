import OMAStatements.S_mo_356819_c2
import Mathlib

open OMA.S_mo_356819_c2 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_356819_c2.main := by
  intro F _ n M hM hd k
  set d : Fin n → F := fun i => M i i
  have hinj : Set.InjOn d (Finset.univ : Finset (Fin n)) := hd.injOn
  have hup : M.IsUpperTriangular := fun i j h => hM i j h
  have hchi : M.charpoly = Lagrange.nodal Finset.univ d := by
    rw [Matrix.charpoly_of_isUpperTriangular M hup, Lagrange.nodal_eq]
  have hmon : (Lagrange.nodal Finset.univ d).Monic := Lagrange.nodal_monic
  set r := (X ^ k : F[X]) %ₘ Lagrange.nodal Finset.univ d
  have hr : r = Lagrange.interpolate Finset.univ d fun i => d i ^ k := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ fun i _ => ?_
    · have := degree_modByMonic_lt (X ^ k : F[X]) hmon
      rwa [Lagrange.degree_nodal] at this
    · have h := modByMonic_add_div (X ^ k : F[X]) (Lagrange.nodal Finset.univ d)
      have h2 := congrArg (eval (d i)) h
      rw [eval_add, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ i), zero_mul, add_zero,
        eval_pow, eval_X] at h2
      exact h2
  have hMk : M ^ k = aeval M r := by
    have h := modByMonic_add_div (X ^ k : F[X]) (Lagrange.nodal Finset.univ d)
    have h2 := congrArg (aeval M) h
    rw [map_add, map_mul, ← hchi, Matrix.aeval_self_charpoly, zero_mul, add_zero, map_pow, aeval_X] at h2
    rw [hchi] at h2
    exact h2.symm
  rw [hMk, hr, Lagrange.interpolate_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  congr 1
  have hl : Finset.univ.erase i = ((List.finRange n).filter (· ≠ i)).toFinset := by
    ext j; simp
  rw [Lagrange.basis, hl, List.prod_toFinset _ ((List.nodup_finRange n).filter _), map_list_prod,
    List.map_map]
  unfold proj
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [Lagrange.basisDivisor, map_mul, aeval_C, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
