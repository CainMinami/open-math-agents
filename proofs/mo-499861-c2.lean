import OMAStatements.S_mo_499861_c2

open OMA.S_mo_499861_c2
open LieAlgebra.Orthogonal

namespace WalkProof

variable {n m p q : ℕ} (F : Family n m)

private theorem skew (k : Fin m) : (gen F k).transpose = -gen F k := by
  simp only [gen, Matrix.transpose_sum, Matrix.transpose_sub, Matrix.transpose_single,
    ← Finset.sum_neg_distrib, neg_sub]

private theorem inside : alg F ≤ so (Fin n) ℝ := by
  apply LieSubalgebra.lieSpan_le.mpr
  rintro _ ⟨k, rfl⟩
  exact (mem_so (Fin n) ℝ _).2 (skew F k)

private theorem walk (k : Fin m) (A : Mat n) : step F k A = ⁅gen F k, A⁆ := by
  change step F k A = gen F k * A - A * gen F k
  ext i j
  simp only [step, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have h : gen F k j t = -gen F k t j := congrArg (fun B : Mat n => B t j) (skew F k)
  rw [h, neg_mul, mul_comm (gen F k t j), sub_eq_add_neg]

private theorem finiteTables (d : ℕ) : (tables F d).Finite := by
  induction d with
  | zero => exact Set.finite_range _
  | succ d ih => exact ih.union (Set.finite_iUnion fun k => ih.image (step F k))

private def V (d : ℕ) := Submodule.span ℝ (tables F d)

private theorem increasing : Monotone (V F) := by
  apply monotone_nat_of_le_succ
  intro d
  exact Submodule.span_mono (fun _ h => Set.mem_union_left _ h)

private theorem bound (d : ℕ) : V F d ≤ (alg F).toSubmodule := by
  apply Submodule.span_le.mpr
  induction d with
  | zero => exact LieSubalgebra.subset_lieSpan
  | succ d ih =>
    rintro A (h | h)
    · exact ih h
    obtain ⟨k, B, hB, rfl⟩ := Set.mem_iUnion.mp h
    rw [walk]
    exact (alg F).lie_mem (LieSubalgebra.subset_lieSpan (Set.mem_range_self k)) (ih hB)

private theorem stationary : ∃ d ≤ n * n, V F (d+1) ≤ V F d := by
  by_contra! h
  have grow : ∀ i ≤ n * n + 1, i ≤ Module.finrank ℝ (V F i) := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro hi
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (increasing F (Nat.le_succ i)) (h i (by omega)))))
  have bad := (grow _ le_rfl).trans (V F _).finrank_le
  simp [Mat, Module.finrank_matrix] at bad

private theorem stable (d : ℕ) (hd : V F (d+1) ≤ V F d) (k : Fin m)
    (A : Mat n) (hA : A ∈ V F d) : ⁅gen F k, A⁆ ∈ V F d := by
  induction hA using Submodule.span_induction with
  | mem B h =>
    rw [← walk]
    exact hd (Submodule.subset_span (Set.mem_union_right _
      (Set.mem_iUnion.mpr ⟨k, B, h, rfl⟩)))
  | zero => rw [lie_zero]; exact (V F d).zero_mem
  | add x y _ _ hx hy => rw [lie_add]; exact (V F d).add_mem hx hy
  | smul a x _ hx => rw [lie_smul]; exact (V F d).smul_mem a hx

private theorem compute : (alg F).toSubmodule = space F := by
  refine le_antisymm ?_ (bound F (n*n))
  obtain ⟨d, hd, hs⟩ := stationary F
  intro A hA
  apply increasing F hd
  have aux : A ∈ V F d ∧ ∀ B ∈ V F d, ⁅A, B⁆ ∈ V F d := by
    change A ∈ LieSubalgebra.lieSpan ℝ (Mat n) (Set.range (gen F)) at hA
    induction hA using LieSubalgebra.lieSpan_induction ℝ with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨increasing F (Nat.zero_le d) (Submodule.subset_span (Set.mem_range_self k)),
        stable F d hs k⟩
    | zero =>
      refine ⟨(V F d).zero_mem, fun B _ => ?_⟩
      rw [zero_lie]
      exact (V F d).zero_mem
    | add x y _ _ hx hy =>
      refine ⟨(V F d).add_mem hx.1 hy.1, fun B hB => ?_⟩
      rw [add_lie]
      exact (V F d).add_mem (hx.2 B hB) (hy.2 B hB)
    | smul a x _ hx =>
      refine ⟨(V F d).smul_mem a hx.1, fun B hB => ?_⟩
      rw [smul_lie]
      exact (V F d).smul_mem a (hx.2 B hB)
    | lie x y _ _ hx hy =>
      refine ⟨hx.2 y hy.1, fun B hB => ?_⟩
      rw [lie_lie]
      exact (V F d).sub_mem (hx.2 _ (hy.2 B hB)) (hy.2 _ (hx.2 B hB))
  exact aux.1

variable (G : Family p q)

private theorem inAlg {A : Mat n} (h : A ∈ cols F) : A ∈ alg F := by
  change A ∈ (alg F).toSubmodule
  rw [compute]
  exact Submodule.subset_span h

private theorem extendMap (e : LieEquiv ℝ (alg F) (alg G)) :
    ∃ u : Mat n →ₗ[ℝ] Mat p, ∀ x : alg F, u x = (e x : Mat p) := by
  let f : (alg F).toSubmodule →ₗ[ℝ] Mat p :=
    (alg G).toSubmodule.subtype.comp e.toLinearEquiv.toLinearMap
  obtain ⟨u, hu⟩ := f.exists_extend
  exact ⟨u, fun x => DFunLike.congr_fun hu x⟩

private theorem necessary (e : LieEquiv ℝ (alg F) (alg G)) : compatible F G := by
  obtain ⟨u, hu⟩ := extendMap F G e
  obtain ⟨v, hv⟩ := extendMap G F e.symm
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro A hA
    let x : alg F := ⟨A, inAlg F hA⟩
    change u x ∈ space G ∧ v (u x) = (x : Mat n)
    rw [hu, hv, e.symm_apply_apply, ← compute]
    exact ⟨(e x).property, rfl⟩
  · intro B hB
    let y : alg G := ⟨B, inAlg G hB⟩
    change v y ∈ space F ∧ u (v y) = (y : Mat p)
    rw [hv, hu, e.apply_symm_apply, ← compute]
    exact ⟨(e.symm y).property, rfl⟩
  · intro A hA B hB
    let x : alg F := ⟨A, inAlg F hA⟩
    let y : alg F := ⟨B, inAlg F hB⟩
    change u (⁅x, y⁆ : alg F) = ⁅u x, u y⁆
    rw [hu, hu, hu, e.map_lie]
    rfl

private theorem liftInverse (u : Mat n →ₗ[ℝ] Mat p) (v : Mat p →ₗ[ℝ] Mat n)
    (h : ∀ A ∈ cols F, u A ∈ space G ∧ v (u A) = A)
    (A : Mat n) (hA : A ∈ (alg F).toSubmodule) :
    u A ∈ (alg G).toSubmodule ∧ v (u A) = A := by
  rw [compute] at hA ⊢
  induction hA using Submodule.span_induction with
  | mem => apply h; assumption
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, hx.2, hy.2]
    exact ⟨(space G).add_mem hx.1 hy.1, rfl⟩
  | smul a x _ hx =>
    rw [map_smul, map_smul, hx.2]
    exact ⟨(space G).smul_mem a hx.1, rfl⟩

private theorem liftBracket (u : Mat n →ₗ[ℝ] Mat p)
    (h : ∀ A ∈ cols F, ∀ B ∈ cols F, u ⁅A, B⁆ = ⁅u A, u B⁆)
    (A B : Mat n) (hA : A ∈ (alg F).toSubmodule) (hB : B ∈ (alg F).toSubmodule) :
    u ⁅A, B⁆ = ⁅u A, u B⁆ := by
  rw [compute] at hA hB
  induction hA using Submodule.span_induction with
  | mem x hx =>
    induction hB using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add, map_add, hy, hz, map_add, lie_add]
    | smul a y _ hy => rw [lie_smul, map_smul, hy, map_smul, lie_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [add_lie, map_add, hx, hy, map_add, add_lie]
  | smul a x _ hx => rw [smul_lie, map_smul, hx, map_smul, smul_lie]

private theorem sufficient (h : compatible F G) :
    Nonempty (LieEquiv ℝ (alg F) (alg G)) := by
  obtain ⟨u, v, hu, hv, hb⟩ := h
  have U := liftInverse F G u v hu
  have W := liftInverse G F v u hv
  exact ⟨{
    toFun := fun x => ⟨u x, (U x x.property).1⟩
    invFun := fun y => ⟨v y, (W y y.property).1⟩
    left_inv := fun x => Subtype.ext (U x x.property).2
    right_inv := fun y => Subtype.ext (W y y.property).2
    map_add' := fun x y => Subtype.ext (map_add u (x : Mat n) (y : Mat n))
    map_smul' := fun a x => Subtype.ext (map_smul u a (x : Mat n))
    map_lie' := fun {x y} => Subtype.ext (liftBracket F u hb x y x.property y.property)
  }⟩

end WalkProof

open WalkProof

theorem OMA.solution : type_of% @OMA.S_mo_499861_c2.main := by
  intro n m F
  refine ⟨inside F, finiteTables F _, compute F, ?_⟩
  intro p q G
  exact ⟨fun ⟨e⟩ => necessary F G e, sufficient F G⟩
