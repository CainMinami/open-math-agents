import OMAStatements.S_mo_388967

-- Credit: @sashaMSU

open OMA.S_mo_388967
open Matrix Finset
open scoped BigOperators

namespace MinimalSpan

lemma rankOneFactor {n : ℕ} (A : Sq n) (h : A.rank = 1) :
    ∃ u v : Fin n → ℂ, A = Matrix.vecMulVec u v := by
  classical
  let S := Submodule.span ℂ (Set.range A.col)
  have hd : Module.finrank ℂ S = 1 := A.rank_eq_finrank_span_cols.symm.trans h
  obtain ⟨u, -, hu⟩ := finrank_eq_one_iff'.mp hd
  have hcol (j : Fin n) : A.col j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  choose v hv using fun j => hu (⟨A.col j, hcol j⟩ : S)
  refine ⟨u, v, ?_⟩
  ext i j
  have hij := congrFun (congrArg Subtype.val (hv j)) i
  change v j * u.val i = A i j at hij
  simpa [Matrix.vecMulVec, mul_comm] using hij.symm

noncomputable def model (n : ℕ) (q : ℕ) : Sq n :=
  Matrix.vecMulVec (fun i => (q : ℂ) ^ i.val) (fun i => (q : ℂ) ^ i.val)

lemma model_admissible (n : ℕ) (hn : 0 < n) : Admissible n (model n) := by
  classical
  constructor
  · intro q
    apply le_antisymm (rank_vecMulVec_le _ _)
    let j : Fin n := ⟨0, hn⟩
    have hne : ((model n q).col j) ≠ 0 := by
      intro h
      have he := congrFun h j
      norm_num [j, model, Matrix.vecMulVec, Matrix.col] at he
    rw [Matrix.rank_eq_finrank_span_cols]
    have hc : (model n q).col j ∈ Submodule.span ℂ (Set.range (model n q).col) :=
      Submodule.subset_span ⟨j, rfl⟩
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hc⟩, by
      intro h
      exact hne (congrArg Subtype.val h)⟩
  · intro s hs
    let e := (equivFinOfCardEq hs).symm
    let x := fun i : Fin n => ((e i).val : ℂ)
    have h : Function.Injective x := fun _ _ he =>
      e.injective (Subtype.ext (Nat.cast_injective (R := ℂ) he))
    have hu := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr h)
    have eq : ∑ i ∈ s, model n i = (vandermonde x)ᵀ * vandermonde x := by
      rw [← sum_coe_sort, ← Equiv.sum_comp e]
      ext i j
      simp [model, Matrix.sum_apply, vecMulVec, Matrix.mul_apply, vandermonde_apply, x]
    rw [eq, det_mul, det_transpose]
    exact hu.mul hu

lemma model_finrank_le (n : ℕ) (hn : 0 < n) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (model n))) ≤ 2 * n - 1 := by
  classical
  let coord (i j : Fin n) : Fin (2 * n - 1) := ⟨i.val + j.val, by omega⟩
  let Hankel : (Fin (2 * n - 1) → ℂ) →ₗ[ℂ] Sq n :=
    { toFun := fun p => Matrix.of fun i j => p (coord i j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hspan : Submodule.span ℂ (Set.range (model n)) ≤ LinearMap.range Hankel := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    refine ⟨fun t => (q : ℂ) ^ t.val, ?_⟩
    ext i j
    exact pow_add _ _ _
  exact (Submodule.finrank_mono hspan).trans (by simpa using Hankel.finrank_range_le)

def project {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] ℂ) : Sq n →ₗ[ℂ] Fin n → ℂ where
  toFun A j := f (A.col j)
  map_add' A B := by
    funext j
    change f (A.col j + B.col j) = _
    rw [map_add]
    rfl
  map_smul' c A := by
    funext j
    change f (c • A.col j) = _
    rw [map_smul]
    rfl

lemma project_outer {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] ℂ) (u v : Fin n → ℂ) :
    project f (Matrix.vecMulVec u v) = f u • v := by
  funext j
  have hcol : (Matrix.vecMulVec u v).col j = v j • u := by
    funext i
    simp [Matrix.col, Matrix.vecMulVec, mul_comm]
  change f ((Matrix.vecMulVec u v).col j) = f u * v j
  rw [hcol, map_smul]
  exact mul_comm _ _

-- Kill n-1 terms avoiding an arbitrary pivot. The n surviving right
-- factors are independent, so the coefficient at the pivot must vanish.
lemma lower (n : ℕ) (hn : 0 < n) (A : ℕ → Sq n) (hA : Admissible n A) :
    2 * n - 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range A)) := by
  classical
  choose u v huv using fun i => rankOneFactor (A i) (hA.1 i)
  have bases (s : Finset ℕ) (hs : s.card = n) :
      LinearIndepOn ℂ u s ∧ LinearIndepOn ℂ v s := by
    let e := (equivFinOfCardEq hs).symm
    let U : Sq n := Matrix.of fun i j => u (e j) i
    let V : Sq n := Matrix.of fun i j => v (e i) j
    have eq : ∑ i ∈ s, A i = U * V := by
      rw [← sum_coe_sort, ← Equiv.sum_comp e]
      simp_rw [huv]
      ext i j
      simp [U, V, Matrix.mul_apply, Matrix.vecMulVec, Matrix.sum_apply]
    have h := hA.2 s hs
    rw [eq, det_mul, isUnit_iff_ne_zero] at h
    exact ⟨(linearIndependent_equiv e).mp (Matrix.linearIndependent_cols_of_det_ne_zero
      (show U.det ≠ 0 from left_ne_zero_of_mul h)),
      (linearIndependent_equiv e).mp (Matrix.linearIndependent_rows_of_det_ne_zero
      (show V.det ≠ 0 from right_ne_zero_of_mul h))⟩
  let s := range (2*n-1)
  have hs : s.card = 2*n-1 := card_range _
  have li : LinearIndepOn ℂ A s := by
    refine linearIndepOn_finset_iff.mpr ?_
    intro c hc i hi
    obtain ⟨t,ht,ct⟩ := exists_subset_card_eq
      (show n-1 ≤ (s.erase i).card by rw [card_erase_of_mem hi]; omega)
    have ni := notMem_mono ht (notMem_erase i s)
    have sub := ht.trans (erase_subset i s)
    have left := (bases (insert i t) (by rw [card_insert_of_notMem ni]; omega)).1
    have right := (bases (s \ t) (by rw [card_sdiff_of_subset sub]; omega)).2
    obtain ⟨f,fi,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (left.notMem_span (show i ∈ (↑(insert i t) : Set ℕ) from mem_insert_self _ _)) inferInstance
    have hp := congrArg (project f) hc
    simp only [map_sum, map_smul, map_zero, huv, project_outer, smul_smul] at hp
    have hz : ∑ j ∈ s \ t, (c j * f (u j)) • v j = 0 := by
      refine Eq.trans (sum_subset sdiff_subset ?_) hp
      intro j hj h
      have jt : j ∈ t := Classical.byContradiction fun nt => h (mem_sdiff.mpr ⟨hj,nt⟩)
      have z : f (u j) = 0 := by
        apply Submodule.mem_bot ℂ |>.mp
        rw [← hf]
        exact Submodule.mem_map_of_mem (Submodule.subset_span
          ⟨j, ⟨mem_insert_of_mem jt, (mem_erase.mp (ht jt)).1⟩, rfl⟩)
      simp [z]
    exact (mul_eq_zero.mp (linearIndepOn_finset_iff.mp right _ hz i
      (mem_sdiff.mpr ⟨hi,ni⟩))).resolve_right fi
  have b : Submodule.span ℂ (Set.range (fun i : s => A i)) ≤ Submodule.span ℂ (Set.range A) :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)
  have h := Submodule.finrank_mono b
  rw [finrank_span_eq_card (show LinearIndependent ℂ (fun i : s => A i) from li),
    Fintype.card_coe, hs] at h
  exact h

end MinimalSpan

open MinimalSpan in
theorem OMA.solution : type_of% @OMA.S_mo_388967.main := by
  intro n hn
  constructor
  · exact ⟨model n, model_admissible n hn,
      le_antisymm (model_finrank_le n hn) (lower n hn _ (model_admissible n hn))⟩
  · rintro d ⟨A, ha, rfl⟩
    exact lower n hn A ha

