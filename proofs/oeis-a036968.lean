import OMAStatements.S_oeis_a036968

/-!
Fu, Lin, and Sun proved this identity in *Permanent identities, combinatorial sequences,
and permutation statistics*, https://arxiv.org/abs/2109.11506, Section 2.1.

Here a translation identity on polynomials gives the matching recurrence for Genocchi numbers.
-/

namespace A036968

open Equiv Finset

section Semiring

variable {R : Type*} [CommSemiring R]

/-- Expansion of a permanent at the initial column. -/
theorem permanent_column_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.permanent = ∑ i : Fin (n+1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Fin.succAbove_zero, Equiv.coe_refl, id, Matrix.submatrix_apply]
  · calc
      _ = A j.succ 0 * ((A.submatrix j.succ.succAbove Fin.succ).submatrix j.cycleRange id).permanent := by
        rw [Matrix.permanent, mul_sum]
        apply sum_congr rfl
        intro σ _
        simp only [Fin.prod_univ_succ, Fin.succAbove_cycleRange,
          Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
          Matrix.submatrix_apply, id_eq]
      _ = _ := by rw [Matrix.permanent_permute_cols]

/-- Expansion of a permanent at the initial row. -/
theorem permanent_row_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.permanent = ∑ j : Fin (n+1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, permanent_column_zero]
  apply sum_congr rfl
  intro j _
  rw [← Matrix.permanent_transpose (A.submatrix Fin.succ j.succAbove)]
  simp only [Matrix.transpose_apply, Matrix.transpose_submatrix]

/-- A permanent can be written with the permutation acting on columns. -/
theorem permanent_apply_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    A.permanent = ∑ σ : Equiv.Perm ι, ∏ i, A i (σ i) := by
  rw [← Matrix.permanent_transpose A, Matrix.permanent]
  rfl

/-- Zero rows give a zero permanent. -/
theorem permanent_of_zero_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (i : ι) (hi : ∀ j, A i j = 0) : A.permanent = 0 := by
  rw [permanent_apply_rows]
  apply sum_eq_zero
  intro σ _
  exact prod_eq_zero (mem_univ i) (hi (σ i))

/-- The permanent of the all-one matrix is the factorial of its dimension. -/
theorem permanent_all_ones (n : ℕ) :
    (Matrix.of (fun _ _ : Fin n => (1 : R))).permanent = (n.factorial : R) := by
  simp [Matrix.permanent, Fintype.card_perm]

/-- Permuting the entries independently in both index sets preserves the permanent. -/
theorem permanent_change_indices {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix β β R) :
    (A.submatrix e e).permanent = A.permanent := by
  classical
  unfold Matrix.permanent
  apply Fintype.sum_equiv (e.permCongr)
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp [Equiv.permCongr_apply]

/-- Pull a scalar from every row of a matrix. -/
theorem permanent_mul_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (f : ι → R) :
    (Matrix.of (fun i j => f i * A i j)).permanent = (∏ i, f i) * A.permanent := by
  rw [permanent_apply_rows, permanent_apply_rows, mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply, prod_mul_distrib]

end Semiring

/-- Subtracting one row from another subtracts their individual permanents. -/
theorem permanent_update_row_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (i : ι) (v w : ι → ℤ) :
    (A.updateRow i (v-w)).permanent = (A.updateRow i v).permanent - (A.updateRow i w).permanent := by
  simp only [permanent_apply_rows, ← mul_prod_erase _ _ (mem_univ i), Matrix.updateRow_self]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  have hj (u : ι → ℤ) : (∏ j ∈ (univ.erase i), A.updateRow i u j (σ j)) =
      ∏ j ∈ (univ.erase i), A j (σ j) := by
    apply prod_congr rfl
    intro j hj
    rw [Matrix.updateRow_ne (ne_of_mem_erase hj)]
  rw [hj, hj, hj, Pi.sub_apply, sub_mul]

end A036968

namespace A036968

open Finset Equiv

/-- The alternating half-line restrictions, followed by the carried all-one rows. -/
def blockEntry (m r i j : ℕ) : ℤ :=
  if i < 2*m then
    if i%2=0 then if r+i ≤ j then 1 else 0
    else if j < r+i then 1 else 0
  else 1

/-- Matrix with `m` alternating row pairs and `r` carried all-one rows. -/
def blockMatrix (n m r : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => blockEntry m r i.val j.val

def blockPermanent (m r : ℕ) : ℤ := (blockMatrix (r+2*m) m r).permanent

@[simp] theorem blockPermanent_zero (r : ℕ) : blockPermanent 0 r = (r.factorial : ℤ) := by
  simpa [blockPermanent, blockMatrix, blockEntry] using (permanent_all_ones (R := ℤ) r)

private def growingBlock (m r : ℕ) : Matrix (Fin (r+2*m+2)) (Fin (r+2*m+2)) ℤ :=
  blockMatrix (r+2*m+2) (m+1) r

private def plusBlock (m r : ℕ) : Matrix (Fin (r+2*m+2)) (Fin (r+2*m+2)) ℤ :=
  (growingBlock m r).updateRow 0 (fun _ => 1)

private def minusBlock (m r : ℕ) : Matrix (Fin (r+2*m+2)) (Fin (r+2*m+2)) ℤ :=
  (growingBlock m r).updateRow 0 (fun j => if j.val<r then 1 else 0)

private theorem growingBlock_row_one (m r : ℕ) (j : Fin (r+2*m+2)) :
    growingBlock m r ⟨1, by omega⟩ j = if j.val < r+1 then 1 else 0 := by
  simp [growingBlock, blockMatrix, blockEntry, show 1<2*(m+1) by omega]

private theorem growingBlock_subtraction (m r : ℕ) :
    (growingBlock m r).permanent = (plusBlock m r).permanent - (minusBlock m r).permanent := by
  have he : growingBlock m r = (growingBlock m r).updateRow 0
      ((fun _ => (1 : ℤ)) - (fun j : Fin (r+2*m+2) => if j.val<r then 1 else 0)) := by
    ext i j
    by_cases hi : i=0
    · subst i
      rw [Matrix.updateRow_self, Pi.sub_apply]
      by_cases hj : j.val < r
      · simp [growingBlock, blockMatrix, blockEntry, show 0 < 2*(m+1) by omega, hj,
          Nat.not_le_of_gt hj]
      · simp [growingBlock, blockMatrix, blockEntry, show 0 < 2*(m+1) by omega, hj,
          Nat.le_of_not_gt hj]
    · rw [Matrix.updateRow_ne hi]
  unfold plusBlock minusBlock
  rw [← permanent_update_row_sub, ← he]

/-- Deleting a column below a given threshold lowers the threshold by one. -/
theorem succAbove_lt_threshold {n t : ℕ} (pivot : Fin (n+1)) (j : Fin n) (h : pivot.val<t) :
    (pivot.succAbove j).val < t ↔ j.val < t-1 := by
  by_cases hlt : j.castSucc < pivot
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have := Fin.lt_def.mp hlt
    simp only [Fin.val_castSucc] at this ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)]
    simp only [Fin.val_succ]
    omega

private theorem blockEntry_shift (m r u i x y : ℕ)
    (h : x < r+i+2 ↔ y < u+i) : blockEntry (m+1) r (i+2) x = blockEntry m u i y := by
  have hr : i+2 < 2*(m+1) ↔ i < 2*m := by omega
  have hp : (i+2)%2=i%2 := by omega
  have ht : r+(i+2)=r+i+2 := by omega
  have hle : r+i+2 ≤ x ↔ u+i ≤ y := by omega
  simp [blockEntry, hr, hp, ht, h, hle]

private theorem sum_fin_threshold (n t : ℕ) (ht : t≤n) (c : ℤ) :
    (∑ j : Fin n, if j.val<t then c else 0) = (t : ℤ)*c := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j<t then c else 0) n, ← sum_filter]
  have hf : (range n).filter (fun j => j<t) = range t := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [hf, sum_const, card_range, nsmul_eq_mul]

private theorem minusBlock_minor (m r : ℕ) (j : Fin (r+2*m+2)) (hj : j.val<r)
    (k : Fin (r+2*m+1)) (hk : k.val<r) :
    ((minusBlock m r).submatrix Fin.succ j.succAbove).submatrix Fin.succ k.succAbove =
      blockMatrix (r+2*m) m r := by
  ext i c
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
  unfold minusBlock
  rw [Matrix.updateRow_ne (Fin.succ_ne_zero _)]
  change blockEntry (m+1) r (i.val+2) (j.succAbove (k.succAbove c)).val =
    blockEntry m r i.val c.val
  apply blockEntry_shift
  have hj' : j.val<r+i.val+2 := by omega
  have hk' : k.val<r+i.val+2-1 := by omega
  rw [succAbove_lt_threshold _ _ hj', succAbove_lt_threshold _ _ hk']
  simp

private theorem minusBlock_first_minor (m r : ℕ) (j : Fin (r+2*m+2)) (hj : j.val<r) :
    ((minusBlock m r).submatrix Fin.succ j.succAbove).permanent = (r : ℤ)*blockPermanent m r := by
  rw [permanent_row_zero]
  trans ∑ k : Fin (r+2*m+1), if k.val<r then blockPermanent m r else 0
  · apply sum_congr rfl
    intro k _
    have hc : (j.succAbove k).val < r+1 ↔ k.val<r := by
      simpa using succAbove_lt_threshold j k (show j.val<r+1 by omega)
    have he : ((minusBlock m r).submatrix Fin.succ j.succAbove) 0 k =
        if k.val<r then 1 else 0 := by
      rw [Matrix.submatrix_apply, minusBlock, Matrix.updateRow_ne (Fin.succ_ne_zero _)]
      change growingBlock m r ⟨1, by omega⟩ (j.succAbove k) = _
      simp only [growingBlock_row_one, hc]
    rw [he]
    split_ifs with hk
    · rw [one_mul, minusBlock_minor _ _ _ hj _ hk]
      rfl
    · rw [zero_mul]
  · exact sum_fin_threshold _ _ (by omega) _

private theorem minusBlock_permanent (m r : ℕ) :
    (minusBlock m r).permanent = (r : ℤ)^2 * blockPermanent m r := by
  rw [permanent_row_zero]
  trans ∑ j : Fin (r+2*m+2), if j.val<r then (r : ℤ)*blockPermanent m r else 0
  · apply sum_congr rfl
    intro j _
    rw [minusBlock, Matrix.updateRow_self]
    split_ifs with hj
    · rw [one_mul, ← minusBlock, minusBlock_first_minor m r j hj]
    · rw [zero_mul]
  · rw [sum_fin_threshold _ _ (by omega), pow_two, mul_assoc]

private def swapFirstTwo (n : ℕ) : Perm (Fin (n+2)) := Equiv.swap 0 ⟨1, by omega⟩

private theorem swapFirstTwo_succ_succ (n : ℕ) (i : Fin n) :
    swapFirstTwo n i.succ.succ = i.succ.succ := by
  unfold swapFirstTwo
  apply swap_apply_of_ne_of_ne
  · exact Fin.succ_ne_zero _
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_succ] at this
    omega

private theorem plusBlock_minor (m r : ℕ) (j : Fin (r+2*m+2)) (hj : j.val <r+1) :
    ((((plusBlock m r).submatrix (swapFirstTwo (r+2*m)) id).submatrix Fin.succ j.succAbove).submatrix
      (finRotate (r+2*m+1)) id) = blockMatrix (r+2*m+1) m (r+1) := by
  ext i c
  simp only [Matrix.submatrix_apply, id_eq]
  by_cases hi : i=Fin.last (r+2*m)
  · subst i
    rw [finRotate_last]
    change (plusBlock m r) (swapFirstTwo (r+2*m) ⟨1, by omega⟩) (j.succAbove c) = _
    rw [swapFirstTwo, swap_apply_right, plusBlock, Matrix.updateRow_self]
    simp [blockMatrix, blockEntry, show ¬ r+2*m<2*m by omega]
  · have hi' : i.val < r+2*m := by
      have h := i.isLt
      rw [Fin.ext_iff, Fin.val_last] at hi
      omega
    let i' : Fin (r+2*m) := ⟨i.val, hi'⟩
    have hrot : finRotate (r+2*m+1) i = i'.succ :=
      Fin.ext (by rw [coe_finRotate_of_ne_last hi]; rfl)
    rw [hrot, swapFirstTwo_succ_succ, plusBlock,
      Matrix.updateRow_ne (Fin.succ_ne_zero _)]
    change blockEntry (m+1) r (i.val+2) (j.succAbove c).val = blockEntry m (r+1) i.val c.val
    apply blockEntry_shift
    have hc := succAbove_lt_threshold j c (show j.val<r+i.val+2 by omega)
    rw [show r+i.val+2-1=r+1+i.val by omega] at hc
    exact hc

private theorem plusBlock_permanent (m r : ℕ) :
    (plusBlock m r).permanent = (r+1 : ℕ) * blockPermanent m (r+1) := by
  rw [← Matrix.permanent_permute_cols (swapFirstTwo (r+2*m)) (plusBlock m r), permanent_row_zero]
  trans ∑ j : Fin (r+2*m+2), if j.val<r+1 then blockPermanent m (r+1) else 0
  · apply sum_congr rfl
    intro j _
    rw [Matrix.submatrix_apply, id_eq]
    have he : (plusBlock m r) (swapFirstTwo (r+2*m) 0) j = if j.val<r+1 then 1 else 0 := by
      have hne : (⟨1, by omega⟩ : Fin (r+2*m+2)) ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        change (1 : ℕ) = 0 at hv
        omega
      rw [swapFirstTwo, swap_apply_left, plusBlock, Matrix.updateRow_ne hne, growingBlock_row_one]
    rw [he]
    split_ifs with hj
    · rw [one_mul, ← Matrix.permanent_permute_cols (finRotate (r+2*m+1)), plusBlock_minor m r j hj]
      unfold blockPermanent
      exact congrArg (fun n => (blockMatrix n m (r+1)).permanent) (by omega)
    · rw [zero_mul]
  · exact sum_fin_threshold _ _ (by omega) _

/-- Each alternating pair either transfers one all-one row or uses two restricted columns. -/
theorem blockPermanent_succ (m r : ℕ) :
    blockPermanent (m+1) r = (r+1 : ℕ)*blockPermanent m (r+1) - (r : ℤ)^2 * blockPermanent m r := by
  change (growingBlock m r).permanent = _
  rw [growingBlock_subtraction, plusBlock_permanent, minusBlock_permanent]

end A036968

namespace A036968

open Finset

/-- The floor matrix in the statement, written with zero-based indices. -/
def floorMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (2*((i : ℤ)+1)-((j : ℤ)+1))/(n : ℤ)

theorem floorPermanent_even (m : ℕ) (hm : 0 < m) :
    (floorMatrix (2*m)).permanent = 0 := by
  apply permanent_of_zero_row _ (⟨m-1, by omega⟩ : Fin (2*m))
  intro j
  change (2*((((m-1 : ℕ) : ℤ))+1)-((j.val : ℤ)+1))/((2*m : ℕ) : ℤ) = 0
  have hj := j.isLt
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private def rowSign (m i : ℕ) : ℤ := if i < m then -1 else 1

private def absMatrix (m : ℕ) : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℤ :=
  Matrix.of fun i j => rowSign m i.val * floorMatrix (2*m+1) i j

private theorem absMatrix_early {m : ℕ} (i j : Fin (2*m+1)) (hi : i.val < m) :
    absMatrix m i j = if 2*i.val+1 < j.val then 1 else 0 := by
  have hj := j.isLt
  have hd : 0 < ((2*m+1 : ℕ) : ℤ) := by omega
  change rowSign m i.val * ( (2*((i.val : ℤ)+1)-((j.val : ℤ)+1))/((2*m+1 : ℕ) : ℤ) ) = _
  rw [rowSign, if_pos hi]
  split_ifs with h
  · rw [show (2*((i.val : ℤ)+1)-((j.val : ℤ)+1))/((2*m+1 : ℕ) : ℤ) = -1 from
      (Int.ediv_eq_iff_of_pos hd).mpr (by simp only [neg_one_mul]; omega)]
    decide
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), mul_zero]

private theorem absMatrix_late {m : ℕ} (i j : Fin (2*m+1)) (hi : m ≤ i.val) :
    absMatrix m i j = if 2*m+j.val ≤ 2*i.val then 1 else 0 := by
  have hj := j.isLt
  have hi' := i.isLt
  have hd : 0 < ((2*m+1 : ℕ) : ℤ) := by omega
  change rowSign m i.val * ( (2*((i.val : ℤ)+1)-((j.val : ℤ)+1))/((2*m+1 : ℕ) : ℤ) ) = _
  rw [rowSign, if_neg (Nat.not_lt.mpr hi), one_mul]
  split_ifs with h
  · exact (Int.ediv_eq_iff_of_pos hd).mpr (by simp only [one_mul]; omega)
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private theorem floorPermanent_signed (m : ℕ) :
    (floorMatrix (2*m+1)).permanent = (-1 : ℤ)^m * (absMatrix m).permanent := by
  have he : floorMatrix (2*m+1) = Matrix.of (fun i j =>
      rowSign m i.val * absMatrix m i j) := by
    ext i j
    change floorMatrix (2*m+1) i j = rowSign m i.val *
      (rowSign m i.val * floorMatrix (2*m+1) i j)
    by_cases h : i.val < m <;> simp [rowSign,h]
  rw [he, permanent_mul_rows, Fin.prod_univ_eq_prod_range (rowSign m)]
  simp only [rowSign]
  have hfilter : (range (2*m+1)).filter (fun i => i < m) = range m := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← prod_filter, hfilter, prod_const, card_range]

/-- Move the two forced rows to the front, and interleave the remaining two row types. -/
private def arrangedValue (k i : ℕ) : ℕ :=
  if i=0 then k
  else if i=1 then k+1
  else if i-2 < 2*k then
    if (i-2)%2=0 then (i-2)/2 else k+2+(i-2)/2
  else 2*k+2

private def arrangedRow (k : ℕ) (i : Fin (2*k+3)) : Fin (2*k+3) :=
  ⟨arrangedValue k i.val, by have := i.isLt; unfold arrangedValue; split_ifs <;> omega⟩

private theorem arrangedRow_injective (k : ℕ) : Function.Injective (arrangedRow k) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have he := congrArg Fin.val h
  change arrangedValue k i.val = arrangedValue k j.val at he
  unfold arrangedValue at he
  split_ifs at he <;> omega

private noncomputable def arrangedPerm (k : ℕ) : Equiv.Perm (Fin (2*k+3)) :=
  Equiv.ofBijective (arrangedRow k) (Finite.injective_iff_bijective.mp (arrangedRow_injective k))

private noncomputable def arrangedMatrix (k : ℕ) :
    Matrix (Fin (2*k+3)) (Fin (2*k+3)) ℤ :=
  (absMatrix (k+1)).submatrix (arrangedPerm k) id

private theorem arranged_apply (k : ℕ) (i j : Fin (2*k+3)) :
    arrangedMatrix k i j = absMatrix (k+1) (arrangedRow k i) j := rfl

private theorem initial_forced {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (p : Fin (n+1))
    (h : ∀ j, A 0 j = if j=p then 1 else 0) :
    A.permanent = (A.submatrix Fin.succ p.succAbove).permanent := by
  rw [permanent_row_zero, sum_eq_single p]
  · rw [h, if_pos rfl, one_mul]
  · intro j _ hj
    rw [h, if_neg hj, zero_mul]
  · simp

private theorem arranged_forced_last (k : ℕ) (j : Fin (2*k+3)) :
    arrangedMatrix k 0 j = if j=Fin.last (2*k+2) then 1 else 0 := by
  rw [arranged_apply, absMatrix_early _ _ (by simp [arrangedRow, arrangedValue])]
  have hj := j.isLt
  have ht : 2*(arrangedRow k 0).val+1 < j.val ↔ j=Fin.last (2*k+2) := by
    rw [Fin.ext_iff]
    simp [arrangedRow, arrangedValue]
    omega
  simp only [ht]

private theorem arranged_forced_first (k : ℕ) (j : Fin (2*k+2)) :
    ((arrangedMatrix k).submatrix Fin.succ (Fin.last (2*k+2)).succAbove) 0 j =
      if j=0 then 1 else 0 := by
  rw [Matrix.submatrix_apply, Fin.succAbove_last, arranged_apply,
    absMatrix_late _ _ (by simp [arrangedRow, arrangedValue])]
  have ht : 2*(k+1)+j.castSucc.val ≤ 2*(arrangedRow k (0 : Fin (2*k+2)).succ).val ↔ j=0 := by
    rw [Fin.ext_iff]
    simp [arrangedRow, arrangedValue]
  simp only [ht]

private theorem arranged_remaining (k : ℕ) :
    (((arrangedMatrix k).submatrix Fin.succ (Fin.last (2*k+2)).succAbove).submatrix
      Fin.succ (0 : Fin (2*k+2)).succAbove) = blockMatrix (2*k+1) k 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, arranged_apply]
  change absMatrix (k+1) (arrangedRow k i.succ.succ) j.succ.castSucc = blockEntry k 1 i.val j.val
  have hi := i.isLt
  have hj := j.isLt
  have hv : (arrangedRow k i.succ.succ).val =
      if i.val < 2*k then if i.val%2=0 then i.val/2 else k+2+i.val/2 else 2*k+2 := by
    simp [arrangedRow, arrangedValue]
  by_cases he : i.val<2*k
  · by_cases hp : i.val%2=0
    · simp only [he, hp, if_true] at hv
      rw [absMatrix_early _ _ (by omega)]
      simp only [blockEntry, he, hp, if_true, hv, Fin.val_castSucc, Fin.val_succ]
      have ht : 2*(i.val/2)+1 < j.val+1 ↔ 1+i.val ≤ j.val := by omega
      simp only [ht]
    · simp only [he, hp, if_true, if_false] at hv
      rw [absMatrix_late _ _ (by omega)]
      simp only [blockEntry, he, hp, if_true, if_false, hv, Fin.val_castSucc, Fin.val_succ]
      have ht : 2*(k+1)+(j.val+1) ≤ 2*(k+2+i.val/2) ↔ j.val<1+i.val := by omega
      simp only [ht]
  · rw [if_neg he] at hv
    rw [absMatrix_late _ _ (by omega)]
    simp only [blockEntry, he, if_false, hv, Fin.val_castSucc, Fin.val_succ]
    exact if_pos (by omega)

theorem floorPermanent_odd_block (m : ℕ) :
    (floorMatrix (2*m+1)).permanent = (-1 : ℤ)^m * blockPermanent m 0 := by
  cases m with
  | zero =>
    change (floorMatrix 1).permanent = (-1 : ℤ)^0 * blockPermanent 0 0
    rw [Matrix.permanent_unique, pow_zero, one_mul, blockPermanent_zero]
    decide
  | succ k =>
    rw [floorPermanent_signed]
    congr 1
    rw [← Matrix.permanent_permute_cols (arrangedPerm k) (absMatrix (k+1))]
    change (arrangedMatrix k).permanent = _
    rw [initial_forced _ (Fin.last (2*k+2)) (arranged_forced_last k),
      initial_forced _ (0 : Fin (2*k+2)) (arranged_forced_first k), arranged_remaining,
      blockPermanent_succ]
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, one_mul, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_zero]
    exact congrArg (fun n => (blockMatrix n k 1).permanent) (by omega)

end A036968

namespace A036968

open Finset

noncomputable section
section
open PowerSeries
private def G : ℚ⟦X⟧ := 2 * (bernoulliPowerSeries ℚ - rescale (2 : ℚ) (bernoulliPowerSeries ℚ))

private theorem G_relation : G * (PowerSeries.exp ℚ + 1) = 2 * X := by
  let B := bernoulliPowerSeries ℚ
  let E := PowerSeries.exp ℚ
  have hB : B * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hB2 : rescale (2 : ℚ) B * (E^2 - 1) = 2 * X := by
    have h := congrArg (rescale (2 : ℚ)) hB
    have he : rescale (2 : ℚ) E = E^2 := (exp_pow_eq_rescale_exp (A := ℚ) 2).symm
    rw [map_mul, map_sub, map_one, he, rescale_X, map_ofNat] at h
    exact h
  have hne : E - 1 ≠ 0 := by
    intro hf
    have h1 := congrArg (coeff 1) hf
    norm_num [E, coeff_exp] at h1
  apply mul_right_cancel₀ hne
  change 2 * (B - rescale (2 : ℚ) B) * (E + 1) * (E - 1) = (2 * X) * (E - 1)
  linear_combination 2 * (E + 1) * hB - 2 * hB2

theorem coeff_G (n : ℕ) : coeff n G = OMA.S_oeis_a036968.a n / (n.factorial : ℚ) := by
  unfold G OMA.S_oeis_a036968.a
  rw [← map_ofNat C 2, coeff_C_mul, map_sub, coeff_rescale]
  simp [bernoulliPowerSeries]
  ring

end

open Polynomial OMA.S_oeis_a036968

-- Take moments μ(Xⁿ) = -Gₙ. The exponential generating function gives
-- μ(f(X+1)+f(X)) = -2 f'(0) without introducing an inverse series.
private noncomputable def μ : ℚ[X] →ₗ[ℚ] ℚ :=
  lsum fun i => (-a i) • LinearMap.id

private lemma mon (n : ℕ) : μ (X^n) = -a n := by
  rw [← one_mul (X^n : ℚ[X]),← map_one (C (R := ℚ)),C_mul_X_pow_eq_monomial,
    μ,lsum_apply,sum_monomial_index]
  · simp
  · simp

private lemma scalar (q : ℚ) (f : ℚ[X]) : μ (C q * f) = q * μ f := by
  rw [C_mul',map_smul,smul_eq_mul]

private lemma translate (f : ℚ[X]) :
    μ (taylor 1 f) + μ f = -2 * f.coeff 1 := by
  have aux (n) : μ (taylor 1 (X^n)) + μ (X^n) = -2 * (X^n : ℚ[X]).coeff 1 := by
    have h := congrArg (PowerSeries.coeff n) G_relation
    rw [mul_add,mul_one,map_add,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i G * PowerSeries.coeff j (PowerSeries.exp ℚ)),
      ← map_ofNat (PowerSeries.C (R := ℚ)),PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X,coeff_G] at h
    rw [taylor_X_pow,map_one,add_pow,map_sum,mon,coeff_X_pow]
    have e : ∀ i ∈ range (n+1), μ ((X:ℚ[X])^i * 1^(n-i) * (n.choose i : ℚ[X])) =
        -(n.factorial : ℚ) * (PowerSeries.coeff i G * PowerSeries.coeff (n-i) (PowerSeries.exp ℚ)) := by
      intro i hi
      rw [one_pow,mul_one,mul_comm,← map_natCast (C (R := ℚ)),scalar,mon,coeff_G,PowerSeries.coeff_exp,Algebra.algebraMap_self,RingHom.id_apply]
      have he := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by simpa using hi)
      field_simp
      rw [← he]
      push_cast
      ring
    rw [sum_congr rfl e,← mul_sum]
    by_cases hn : n = 1
    · subst n
      norm_num at h ⊢
      linarith
    simp only [if_neg hn,if_neg (Ne.symm hn),mul_zero] at h ⊢
    field_simp at h
    linarith
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,map_add,coeff_add]
    linarith
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,taylor_mul,taylor_C,scalar,scalar,coeff_C_mul]
    linear_combination c * aux n

-- Q r has the consecutive integer roots -r,...,r. Translation shifts
-- both endpoints by one, so the moment collapses to one coefficient.
private noncomputable def Q : ℕ → ℚ[X]
  | 0 => X
  | r+1 => Q r * (X^2 - C ((r:ℚ)+1)^2)

private lemma shiftQ (r : ℕ) :
    taylor 1 (Q r) * (X-C (r:ℚ)) = Q r * (X+C ((r:ℚ)+1)) := by
  induction r with
  | zero => simp [Q,taylor_X];ring
  | succ r ih =>
    rw [Q,taylor_mul,map_sub,taylor_pow,taylor_X,taylor_pow,taylor_C]
    push_cast
    simp only [map_add,map_one] at ih ⊢
    linear_combination (X+1+C (r:ℚ)+1)*(X-C (r:ℚ)-1)*ih

private lemma moment (r : ℕ) :
    μ (X*Q r) = (-1:ℚ)^r * (r+1) * (r.factorial:ℚ)^2 := by
  have coef : (Q r).coeff 0 = 0 ∧ (Q r).coeff 1 = (-1:ℚ)^r * (r.factorial:ℚ)^2 := by
    induction r with
    | zero => simp [Q]
    | succ r ih =>
      rw [Q,mul_sub,mul_comm _ (C _ ^ 2),← map_pow,sq (X:ℚ[X]),← mul_assoc (Q r) X X]
      simp only [coeff_sub,coeff_C_mul,ih.1,ih.2]
      simp [coeff_mul_X,Nat.factorial_succ,pow_succ]
      ring
  have t := translate ((X-C ((r:ℚ)+1))*Q r)
  have e : taylor 1 ((X-C ((r:ℚ)+1))*Q r) = Q r * (X+C ((r:ℚ)+1)) := by
    rw [taylor_mul,map_sub,taylor_X,taylor_C,← shiftQ,mul_comm]
    simp
  rw [e,mul_comm (Q r),add_mul,sub_mul,map_add,map_sub,coeff_sub,coeff_C_mul,
    coeff_X_mul,coef.1,coef.2] at t
  linarith

private noncomputable def P : ℕ → ℚ[X]
  | 0 => 1
  | r+1 => X * Q r

private lemma grow (r : ℕ) : P (r+1) = P r * (X^2 - C (r:ℚ)^2) := by
  cases r with
  | zero => simp [P,Q,sq]
  | succ r => simp [P,Q,mul_assoc]

private lemma initial (r : ℕ) : μ (X^2 * P r) = (-1:ℚ)^r * (r.factorial:ℚ)^2 := by
  rw [show X^2 * P r = P (r+1) + C ((r:ℚ)^2) * P r by rw [grow,map_pow]; ring,
    map_add,scalar,P,moment]
  cases r with
  | zero => simp
  | succ r =>
    rw [P,moment,Nat.factorial_succ,pow_succ]
    push_cast
    ring

-- The same recurrence and the same initial values as the matrix blocks.
private lemma blocks (m r : ℕ) :
    μ (X^(2*m+2) * P r) =
      (-1:ℚ)^(m+r) * r.factorial * (blockPermanent m r : ℚ) := by
  induction m generalizing r with
  | zero => simp [initial,blockPermanent_zero]; ring
  | succ m ih =>
    have e : X^(2*(m+1)+2)*P r =
        X^(2*m+2)*P (r+1) + C ((r:ℚ)^2)*(X^(2*m+2)*P r) := by rw [grow,map_pow];ring
    rw [e,map_add,scalar,ih,ih,blockPermanent_succ,Nat.factorial_succ]
    push_cast
    rw [show m+(r+1) = m+r+1 by omega,show m+1+r=m+r+1 by omega,pow_succ]
    ring

end
end A036968

open OMA.S_oeis_a036968 A036968 in
theorem OMA.solution : type_of% @OMA.S_oeis_a036968.main := by
  intro n hn
  change -a (n+1) = ((floorMatrix n).permanent : ℚ)
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,rfl⟩
  · rw [show n = 2*m by omega, floorPermanent_even m (by omega)]
    simp [a,bernoulli_eq_zero_of_odd (show Odd (2*m+1) from ⟨m,rfl⟩) (by omega)]
  rw [floorPermanent_odd_block]
  simpa [P,mon] using blocks m 0
