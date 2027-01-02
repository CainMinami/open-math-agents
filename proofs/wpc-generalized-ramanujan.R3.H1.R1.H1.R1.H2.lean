import OMAReductions.R_wpc_generalized_ramanujan_R3_H1_R1_H1_R1

-- Step wpc-generalized-ramanujan.R3.H1.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Polynomial

namespace RamanujanTrace

lemma prod_swap (s t : List ℂ) (f : ℂ → ℂ → ℂ) :
    (s.map (fun x => (t.map (fun y => f x y)).prod)).prod =
    (t.map (fun y => (s.map (fun x => f x y)).prod)).prod := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    exact (List.prod_map_mul).symm

lemma prod_neg (s : List ℂ) (f : ℂ → ℂ) :
    (s.map (fun x => -f x)).prod = (-1 : ℂ) ^ s.length * (s.map f).prod := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
    ring

lemma eval_list (s : List ℂ) (f : ℂ → ℂ[X]) (t : ℂ) :
    eval t (s.map f).prod = (s.map (fun z => eval t (f z))).prod := by
  induction s with
  | nil => simp
  | cons x s ih => simp [ih]

end RamanujanTrace

theorem OMA.solution : OMA.R_wpc_generalized_ramanujan_R3_H1_R1_H1_R1.H2 := by
  intro n M a hM k
  let A : List ℂ := a.toList
  have hA : (A : Multiset ℂ) = a := Multiset.coe_toList a
  have hcard : A.length = n := by
    have h1 := Matrix.charpoly_natDegree_eq_dim M
    have h2 := (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm
    rw [hM, Polynomial.roots_multiset_prod_X_sub_C] at h2
    rw [hM] at h1
    have : A.length = a.card := by simp [A]
    rw [this, h2, ← hM]
    simpa [hM] using h1
  have hchar : (M ^ k).charpoly =
      ((a.map (fun z => z ^ k)).map (fun z => X - C z)).prod := by
    by_cases hk : k = 0
    · subst hk
      have hc : a.card = n := by simpa [A] using hcard
      simp [Matrix.charpoly_one, hc]
    · apply Polynomial.funext
      intro t
      rw [Matrix.eval_charpoly]
      let P : ℂ[X] := X ^ k - C t
      let R : List ℂ := P.roots.toList
      have hP : P = (R.map (fun r => X - C r)).prod := by
        have h := (IsAlgClosed.splits P).eq_prod_roots_of_monic
          (Polynomial.monic_X_pow_sub_C t hk)
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
        exact h
      have hscalar : ∀ z : ℂ, z ^ k - t = (R.map (fun r => z - r)).prod := by
        intro z
        have h := congrArg (Polynomial.eval z) hP
        simpa [P, Polynomial.eval_list_prod, List.map_map, Function.comp_def] using h
      have hmatrix : M ^ k - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t =
          (R.map (fun r => M - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) r)).prod := by
        have h := congrArg (Polynomial.aeval M) hP
        simpa [P, map_list_prod, List.map_map, Function.comp_def] using h
      have halg : ∀ r : ℂ, algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) r =
          Matrix.scalar (Fin n) r := by
        intro r
        ext i j
        simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      have hbase : ∀ r : ℂ,
          (M - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) r).det =
            (A.map (fun z => z - r)).prod := by
        intro r
        have h := congrArg (Polynomial.eval r) hM
        rw [Matrix.eval_charpoly] at h
        have hr : (Matrix.scalar (Fin n) r - M).det = (A.map (fun z => r - z)).prod := by
          rw [h, ← hA]
          simp [RamanujanTrace.eval_list, Multiset.map_coe, Function.comp_def]
        have e1 : M - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) r =
            -(Matrix.scalar (Fin n) r - M) := by
          rw [halg]
          abel
        rw [e1, Matrix.det_neg, hr, Fintype.card_fin, ← hcard]
        rw [← RamanujanTrace.prod_neg]
        congr 1
        apply List.map_congr_left
        intro z _
        ring
      have hdetprod : ∀ L : List (Matrix (Fin n) (Fin n) ℂ),
          L.prod.det = (L.map Matrix.det).prod := by
        intro L
        induction L with
        | nil => simp
        | cons x L ih => simp [Matrix.det_mul, ih]
      have hmain : (M ^ k - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t).det =
          (A.map (fun z => z ^ k - t)).prod := by
        rw [hmatrix, hdetprod, List.map_map]
        simp only [Function.comp_def, hbase]
        rw [RamanujanTrace.prod_swap]
        congr 1
        apply List.map_congr_left
        intro z _
        exact (hscalar z).symm
      have e2 : Matrix.scalar (Fin n) t - M ^ k =
          -(M ^ k - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) t) := by
        rw [halg]
        abel
      rw [e2, Matrix.det_neg, hmain, Fintype.card_fin, ← hcard]
      rw [← RamanujanTrace.prod_neg]
      rw [← hA]
      simp [RamanujanTrace.eval_list, Multiset.map_coe, Function.comp_def]
  rw [Matrix.trace_eq_sum_roots_charpoly, hchar, Polynomial.roots_multiset_prod_X_sub_C]
  change (a.map (fun z => z ^ k)).sum = _
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
