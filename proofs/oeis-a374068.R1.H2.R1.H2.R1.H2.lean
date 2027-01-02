import OMAReductions.R_oeis_a374068_R1_H2_R1_H2_R1

-- Step oeis-a374068.R1.H2.R1.H2.R1.H2
-- Credit: @younisdalloul88-lgtm (submitted with Codex)
-- Source: https://oeis.org/A374068 (Stefano Spezia).
-- Statement by @jarrettbranch. Reduction by @iKzN.
-- The expansion along column zero below is due to @sobrien032.
-- Each v indexed by a row set evaluates its minor on the last columns.
-- The permutation checks fix the first image and swap it out of the tail.

open OMA.S_oeis_a374068 Matrix Finset Equiv
namespace FiniteBands

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd6afaf9bcd7b398f33d1334c837fd15f2fd845d/proofs/OeisA2454.conjecture.lean#L3981-L4003 (via LTS Wiki)
lemma permanent_succ_column_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    A.permanent =
      ∑ i, A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [permanent, univ_perm_fin_succ, ← univ_product_univ]
  simp only [sum_map, Equiv.toEmbedding_apply, sum_product]
  refine sum_congr rfl fun i _ => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [permanent, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_succ]
    simp [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ,
      Fin.succAbove_zero]
  · have hr :
        (A.submatrix i.succ.succAbove Fin.succ).permanent =
          ((A.submatrix i.succ.succAbove Fin.succ).submatrix (Fin.cycleRange i) id).permanent :=
      (permanent_permute_cols (Fin.cycleRange i) _).symm
    rw [hr]
    simp only [permanent, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_succ, Perm.decomposeFin_symm_apply_zero]
    simp_rw [Perm.decomposeFin_symm_apply_succ, ← Fin.succAbove_cycleRange]
    rfl

private def minor {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) (r c : Fin n → Fin m) : ℕ :=
  (A.submatrix r c).permanent

private theorem start {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) :
    A.permanent = minor A id id := by rw [minor, Matrix.submatrix_id_id]

set_option maxHeartbeats 3000000 in
private theorem expand1 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ)
    (r0 c0 : Fin m) :
    minor A ![r0] ![c0] =
    A r0 c0 := by
  exact Matrix.permanent_unique _

set_option maxHeartbeats 3000000 in
private theorem expand2 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ)
    (r0 r1 c0 c1 : Fin m) :
    minor A ![r0, r1] ![c0, c1] =
    A r0 c0 * minor A ![r1] ![c1] +
    A r1 c0 * minor A ![r0] ![c1] := by
  have h0 : ![r0, r1] ∘ ((0 : Fin 2).succAbove) = ![r1] := by
    funext j; fin_cases j; rfl
  have h1 : ![r0, r1] ∘ ((0 : Fin 1).succ.succAbove) = ![r0] := by
    funext j; fin_cases j; rfl
  have hc : ![c0, c1] ∘ Fin.succ = ![c1] := by
    funext j; fin_cases j; rfl
  unfold minor
  rw [permanent_succ_column_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, submatrix_submatrix]
  simp only [h0, h1, hc]
  try simp only [add_assoc]
  all_goals rfl

set_option maxHeartbeats 3000000 in
private theorem expand3 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ)
    (r0 r1 r2 c0 c1 c2 : Fin m) :
    minor A ![r0, r1, r2] ![c0, c1, c2] =
    A r0 c0 * minor A ![r1, r2] ![c1, c2] +
    A r1 c0 * minor A ![r0, r2] ![c1, c2] +
    A r2 c0 * minor A ![r0, r1] ![c1, c2] := by
  have h0 : ![r0, r1, r2] ∘ ((0 : Fin 3).succAbove) = ![r1, r2] := by
    funext j; fin_cases j <;> rfl
  have h1 : ![r0, r1, r2] ∘ ((0 : Fin 2).succ.succAbove) = ![r0, r2] := by
    funext j; fin_cases j <;> rfl
  have h2 : ![r0, r1, r2] ∘ ((0 : Fin 1).succ.succ.succAbove) = ![r0, r1] := by
    funext j; fin_cases j <;> rfl
  have hc : ![c0, c1, c2] ∘ Fin.succ = ![c1, c2] := by
    funext j; fin_cases j <;> rfl
  unfold minor
  rw [permanent_succ_column_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, submatrix_submatrix]
  simp only [h0, h1, h2, hc]
  try simp only [add_assoc]
  all_goals rfl

set_option maxHeartbeats 3000000 in
private theorem expand4 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ)
    (r0 r1 r2 r3 c0 c1 c2 c3 : Fin m) :
    minor A ![r0, r1, r2, r3] ![c0, c1, c2, c3] =
    A r0 c0 * minor A ![r1, r2, r3] ![c1, c2, c3] +
    A r1 c0 * minor A ![r0, r2, r3] ![c1, c2, c3] +
    A r2 c0 * minor A ![r0, r1, r3] ![c1, c2, c3] +
    A r3 c0 * minor A ![r0, r1, r2] ![c1, c2, c3] := by
  have h0 : ![r0, r1, r2, r3] ∘ ((0 : Fin 4).succAbove) = ![r1, r2, r3] := by
    funext j; fin_cases j <;> rfl
  have h1 : ![r0, r1, r2, r3] ∘ ((0 : Fin 3).succ.succAbove) = ![r0, r2, r3] := by
    funext j; fin_cases j <;> rfl
  have h2 : ![r0, r1, r2, r3] ∘ ((0 : Fin 2).succ.succ.succAbove) = ![r0, r1, r3] := by
    funext j; fin_cases j <;> rfl
  have h3 : ![r0, r1, r2, r3] ∘ ((0 : Fin 1).succ.succ.succ.succAbove) = ![r0, r1, r2] := by
    funext j; fin_cases j <;> rfl
  have hc : ![c0, c1, c2, c3] ∘ Fin.succ = ![c1, c2, c3] := by
    funext j; fin_cases j <;> rfl
  unfold minor
  rw [permanent_succ_column_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, submatrix_submatrix]
  simp only [h0, h1, h2, h3, hc]
  try simp only [add_assoc]
  all_goals rfl

set_option maxHeartbeats 3000000 in
private theorem expand5 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ)
    (r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 : Fin m) :
    minor A ![r0, r1, r2, r3, r4] ![c0, c1, c2, c3, c4] =
    A r0 c0 * minor A ![r1, r2, r3, r4] ![c1, c2, c3, c4] +
    A r1 c0 * minor A ![r0, r2, r3, r4] ![c1, c2, c3, c4] +
    A r2 c0 * minor A ![r0, r1, r3, r4] ![c1, c2, c3, c4] +
    A r3 c0 * minor A ![r0, r1, r2, r4] ![c1, c2, c3, c4] +
    A r4 c0 * minor A ![r0, r1, r2, r3] ![c1, c2, c3, c4] := by
  have h0 : ![r0, r1, r2, r3, r4] ∘ ((0 : Fin 5).succAbove) = ![r1, r2, r3, r4] := by
    funext j; fin_cases j <;> rfl
  have h1 : ![r0, r1, r2, r3, r4] ∘ ((0 : Fin 4).succ.succAbove) = ![r0, r2, r3, r4] := by
    funext j; fin_cases j <;> rfl
  have h2 : ![r0, r1, r2, r3, r4] ∘ ((0 : Fin 3).succ.succ.succAbove) = ![r0, r1, r3, r4] := by
    funext j; fin_cases j <;> rfl
  have h3 : ![r0, r1, r2, r3, r4] ∘ ((0 : Fin 2).succ.succ.succ.succAbove) = ![r0, r1, r2, r4] := by
    funext j; fin_cases j <;> rfl
  have h4 : ![r0, r1, r2, r3, r4] ∘ ((0 : Fin 1).succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3] := by
    funext j; fin_cases j <;> rfl
  have hc : ![c0, c1, c2, c3, c4] ∘ Fin.succ = ![c1, c2, c3, c4] := by
    funext j; fin_cases j <;> rfl
  unfold minor
  rw [permanent_succ_column_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, submatrix_submatrix]
  simp only [h0, h1, h2, h3, h4, hc]
  try simp only [add_assoc]
  all_goals rfl

set_option maxHeartbeats 3000000 in
private theorem expand6 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ)
    (r0 r1 r2 r3 r4 r5 c0 c1 c2 c3 c4 c5 : Fin m) :
    minor A ![r0, r1, r2, r3, r4, r5] ![c0, c1, c2, c3, c4, c5] =
    A r0 c0 * minor A ![r1, r2, r3, r4, r5] ![c1, c2, c3, c4, c5] +
    A r1 c0 * minor A ![r0, r2, r3, r4, r5] ![c1, c2, c3, c4, c5] +
    A r2 c0 * minor A ![r0, r1, r3, r4, r5] ![c1, c2, c3, c4, c5] +
    A r3 c0 * minor A ![r0, r1, r2, r4, r5] ![c1, c2, c3, c4, c5] +
    A r4 c0 * minor A ![r0, r1, r2, r3, r5] ![c1, c2, c3, c4, c5] +
    A r5 c0 * minor A ![r0, r1, r2, r3, r4] ![c1, c2, c3, c4, c5] := by
  have h0 : ![r0, r1, r2, r3, r4, r5] ∘ ((0 : Fin 6).succAbove) = ![r1, r2, r3, r4, r5] := by
    funext j; fin_cases j <;> rfl
  have h1 : ![r0, r1, r2, r3, r4, r5] ∘ ((0 : Fin 5).succ.succAbove) = ![r0, r2, r3, r4, r5] := by
    funext j; fin_cases j <;> rfl
  have h2 : ![r0, r1, r2, r3, r4, r5] ∘ ((0 : Fin 4).succ.succ.succAbove) = ![r0, r1, r3, r4, r5] := by
    funext j; fin_cases j <;> rfl
  have h3 : ![r0, r1, r2, r3, r4, r5] ∘ ((0 : Fin 3).succ.succ.succ.succAbove) = ![r0, r1, r2, r4, r5] := by
    funext j; fin_cases j <;> rfl
  have h4 : ![r0, r1, r2, r3, r4, r5] ∘ ((0 : Fin 2).succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3, r5] := by
    funext j; fin_cases j <;> rfl
  have h5 : ![r0, r1, r2, r3, r4, r5] ∘ ((0 : Fin 1).succ.succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3, r4] := by
    funext j; fin_cases j <;> rfl
  have hc : ![c0, c1, c2, c3, c4, c5] ∘ Fin.succ = ![c1, c2, c3, c4, c5] := by
    funext j; fin_cases j <;> rfl
  unfold minor
  rw [permanent_succ_column_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, submatrix_submatrix]
  simp only [h0, h1, h2, h3, h4, h5, hc]
  try simp only [add_assoc]
  all_goals rfl

set_option maxHeartbeats 3000000 in
private theorem expand7 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ)
    (r0 r1 r2 r3 r4 r5 r6 c0 c1 c2 c3 c4 c5 c6 : Fin m) :
    minor A ![r0, r1, r2, r3, r4, r5, r6] ![c0, c1, c2, c3, c4, c5, c6] =
    A r0 c0 * minor A ![r1, r2, r3, r4, r5, r6] ![c1, c2, c3, c4, c5, c6] +
    A r1 c0 * minor A ![r0, r2, r3, r4, r5, r6] ![c1, c2, c3, c4, c5, c6] +
    A r2 c0 * minor A ![r0, r1, r3, r4, r5, r6] ![c1, c2, c3, c4, c5, c6] +
    A r3 c0 * minor A ![r0, r1, r2, r4, r5, r6] ![c1, c2, c3, c4, c5, c6] +
    A r4 c0 * minor A ![r0, r1, r2, r3, r5, r6] ![c1, c2, c3, c4, c5, c6] +
    A r5 c0 * minor A ![r0, r1, r2, r3, r4, r6] ![c1, c2, c3, c4, c5, c6] +
    A r6 c0 * minor A ![r0, r1, r2, r3, r4, r5] ![c1, c2, c3, c4, c5, c6] := by
  have h0 : ![r0, r1, r2, r3, r4, r5, r6] ∘ ((0 : Fin 7).succAbove) = ![r1, r2, r3, r4, r5, r6] := by
    funext j; fin_cases j <;> rfl
  have h1 : ![r0, r1, r2, r3, r4, r5, r6] ∘ ((0 : Fin 6).succ.succAbove) = ![r0, r2, r3, r4, r5, r6] := by
    funext j; fin_cases j <;> rfl
  have h2 : ![r0, r1, r2, r3, r4, r5, r6] ∘ ((0 : Fin 5).succ.succ.succAbove) = ![r0, r1, r3, r4, r5, r6] := by
    funext j; fin_cases j <;> rfl
  have h3 : ![r0, r1, r2, r3, r4, r5, r6] ∘ ((0 : Fin 4).succ.succ.succ.succAbove) = ![r0, r1, r2, r4, r5, r6] := by
    funext j; fin_cases j <;> rfl
  have h4 : ![r0, r1, r2, r3, r4, r5, r6] ∘ ((0 : Fin 3).succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3, r5, r6] := by
    funext j; fin_cases j <;> rfl
  have h5 : ![r0, r1, r2, r3, r4, r5, r6] ∘ ((0 : Fin 2).succ.succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3, r4, r6] := by
    funext j; fin_cases j <;> rfl
  have h6 : ![r0, r1, r2, r3, r4, r5, r6] ∘ ((0 : Fin 1).succ.succ.succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3, r4, r5] := by
    funext j; fin_cases j <;> rfl
  have hc : ![c0, c1, c2, c3, c4, c5, c6] ∘ Fin.succ = ![c1, c2, c3, c4, c5, c6] := by
    funext j; fin_cases j <;> rfl
  unfold minor
  rw [permanent_succ_column_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, submatrix_submatrix]
  simp only [h0, h1, h2, h3, h4, h5, h6, hc]
  try simp only [add_assoc]
  all_goals rfl

set_option maxHeartbeats 3000000 in
private theorem expand8 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ)
    (r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 : Fin m) :
    minor A ![r0, r1, r2, r3, r4, r5, r6, r7] ![c0, c1, c2, c3, c4, c5, c6, c7] =
    A r0 c0 * minor A ![r1, r2, r3, r4, r5, r6, r7] ![c1, c2, c3, c4, c5, c6, c7] +
    A r1 c0 * minor A ![r0, r2, r3, r4, r5, r6, r7] ![c1, c2, c3, c4, c5, c6, c7] +
    A r2 c0 * minor A ![r0, r1, r3, r4, r5, r6, r7] ![c1, c2, c3, c4, c5, c6, c7] +
    A r3 c0 * minor A ![r0, r1, r2, r4, r5, r6, r7] ![c1, c2, c3, c4, c5, c6, c7] +
    A r4 c0 * minor A ![r0, r1, r2, r3, r5, r6, r7] ![c1, c2, c3, c4, c5, c6, c7] +
    A r5 c0 * minor A ![r0, r1, r2, r3, r4, r6, r7] ![c1, c2, c3, c4, c5, c6, c7] +
    A r6 c0 * minor A ![r0, r1, r2, r3, r4, r5, r7] ![c1, c2, c3, c4, c5, c6, c7] +
    A r7 c0 * minor A ![r0, r1, r2, r3, r4, r5, r6] ![c1, c2, c3, c4, c5, c6, c7] := by
  have h0 : ![r0, r1, r2, r3, r4, r5, r6, r7] ∘ ((0 : Fin 8).succAbove) = ![r1, r2, r3, r4, r5, r6, r7] := by
    funext j; fin_cases j <;> rfl
  have h1 : ![r0, r1, r2, r3, r4, r5, r6, r7] ∘ ((0 : Fin 7).succ.succAbove) = ![r0, r2, r3, r4, r5, r6, r7] := by
    funext j; fin_cases j <;> rfl
  have h2 : ![r0, r1, r2, r3, r4, r5, r6, r7] ∘ ((0 : Fin 6).succ.succ.succAbove) = ![r0, r1, r3, r4, r5, r6, r7] := by
    funext j; fin_cases j <;> rfl
  have h3 : ![r0, r1, r2, r3, r4, r5, r6, r7] ∘ ((0 : Fin 5).succ.succ.succ.succAbove) = ![r0, r1, r2, r4, r5, r6, r7] := by
    funext j; fin_cases j <;> rfl
  have h4 : ![r0, r1, r2, r3, r4, r5, r6, r7] ∘ ((0 : Fin 4).succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3, r5, r6, r7] := by
    funext j; fin_cases j <;> rfl
  have h5 : ![r0, r1, r2, r3, r4, r5, r6, r7] ∘ ((0 : Fin 3).succ.succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3, r4, r6, r7] := by
    funext j; fin_cases j <;> rfl
  have h6 : ![r0, r1, r2, r3, r4, r5, r6, r7] ∘ ((0 : Fin 2).succ.succ.succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3, r4, r5, r7] := by
    funext j; fin_cases j <;> rfl
  have h7 : ![r0, r1, r2, r3, r4, r5, r6, r7] ∘ ((0 : Fin 1).succ.succ.succ.succ.succ.succ.succ.succAbove) = ![r0, r1, r2, r3, r4, r5, r6] := by
    funext j; fin_cases j <;> rfl
  have hc : ![c0, c1, c2, c3, c4, c5, c6, c7] ∘ Fin.succ = ![c1, c2, c3, c4, c5, c6, c7] := by
    funext j; fin_cases j <;> rfl
  unfold minor
  rw [permanent_succ_column_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, submatrix_submatrix]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, hc]
  try simp only [add_assoc]
  all_goals rfl

-- testN checks every choice for the leading band, then recurses on the rest.
-- soundN proves coverage using the decomposition of a permutation of Fin N.
private def test1 (f : ℕ → Bool) (x1 : ℕ) : Bool :=
  f x1

set_option maxHeartbeats 2500000 in
private theorem sound1 (f : ℕ → Bool) (x1 : ℕ)
    (h : test1 f x1 = true) (σ : Perm (Fin 1)) :
    f (![x1] (σ 0)) = true := by
  rw [Subsingleton.elim (σ 0) 0]
  exact h

private def test2 (f : ℕ → ℕ → Bool) (x1 x2 : ℕ) : Bool :=
  test1 (f x1) x2 &&
  test1 (f x2) x1

set_option maxHeartbeats 2500000 in
private theorem sound2 (f : ℕ → ℕ → Bool) (x1 x2 : ℕ)
    (h : test2 f x1 x2 = true) (σ : Perm (Fin 2)) :
    f (![x1, x2] (σ 0)) (![x1, x2] (σ 1)) = true := by
  obtain ⟨⟨i, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  simp only [test2, Bool.and_eq_true] at h
  change f (![x1, x2] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 2)))) (![x1, x2] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 1).succ))) = true
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  fin_cases i
  · have he (j : Fin 1) : ![x1, x2] (swap 0 (0 : Fin 2) j.succ) = ![x2] j := by
      fin_cases j; rfl
    change f (![x1, x2] (0 : Fin 2)) (![x1, x2] (swap 0 (0 : Fin 2) (τ 0).succ)) = true
    simp only [he]
    exact sound1 (f x1) x2 h.1 τ
  · have he (j : Fin 1) : ![x1, x2] (swap 0 (1 : Fin 2) j.succ) = ![x1] j := by
      fin_cases j; rfl
    change f (![x1, x2] (1 : Fin 2)) (![x1, x2] (swap 0 (1 : Fin 2) (τ 0).succ)) = true
    simp only [he]
    exact sound1 (f x2) x1 h.2 τ

private def test3 (f : ℕ → ℕ → ℕ → Bool) (x1 x2 x3 : ℕ) : Bool :=
  test2 (f x1) x2 x3 &&
  test2 (f x2) x1 x3 &&
  test2 (f x3) x2 x1

set_option maxHeartbeats 2500000 in
private theorem sound3 (f : ℕ → ℕ → ℕ → Bool) (x1 x2 x3 : ℕ)
    (h : test3 f x1 x2 x3 = true) (σ : Perm (Fin 3)) :
    f (![x1, x2, x3] (σ 0)) (![x1, x2, x3] (σ 1)) (![x1, x2, x3] (σ 2)) = true := by
  obtain ⟨⟨i, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  simp only [test3, Bool.and_eq_true] at h
  change f (![x1, x2, x3] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 3)))) (![x1, x2, x3] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 2).succ))) (![x1, x2, x3] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 1).succ.succ))) = true
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  fin_cases i
  · have he (j : Fin 2) : ![x1, x2, x3] (swap 0 (0 : Fin 3) j.succ) = ![x2, x3] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3] (0 : Fin 3)) (![x1, x2, x3] (swap 0 (0 : Fin 3) (τ 0).succ)) (![x1, x2, x3] (swap 0 (0 : Fin 3) (τ 1).succ)) = true
    simp only [he]
    exact sound2 (f x1) x2 x3 h.1.1 τ
  · have he (j : Fin 2) : ![x1, x2, x3] (swap 0 (1 : Fin 3) j.succ) = ![x1, x3] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3] (1 : Fin 3)) (![x1, x2, x3] (swap 0 (1 : Fin 3) (τ 0).succ)) (![x1, x2, x3] (swap 0 (1 : Fin 3) (τ 1).succ)) = true
    simp only [he]
    exact sound2 (f x2) x1 x3 h.1.2 τ
  · have he (j : Fin 2) : ![x1, x2, x3] (swap 0 (2 : Fin 3) j.succ) = ![x2, x1] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3] (2 : Fin 3)) (![x1, x2, x3] (swap 0 (2 : Fin 3) (τ 0).succ)) (![x1, x2, x3] (swap 0 (2 : Fin 3) (τ 1).succ)) = true
    simp only [he]
    exact sound2 (f x3) x2 x1 h.2 τ

private def test4 (f : ℕ → ℕ → ℕ → ℕ → Bool) (x1 x2 x3 x4 : ℕ) : Bool :=
  test3 (f x1) x2 x3 x4 &&
  test3 (f x2) x1 x3 x4 &&
  test3 (f x3) x2 x1 x4 &&
  test3 (f x4) x2 x3 x1

set_option maxHeartbeats 2500000 in
private theorem sound4 (f : ℕ → ℕ → ℕ → ℕ → Bool) (x1 x2 x3 x4 : ℕ)
    (h : test4 f x1 x2 x3 x4 = true) (σ : Perm (Fin 4)) :
    f (![x1, x2, x3, x4] (σ 0)) (![x1, x2, x3, x4] (σ 1)) (![x1, x2, x3, x4] (σ 2)) (![x1, x2, x3, x4] (σ 3)) = true := by
  obtain ⟨⟨i, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  simp only [test4, Bool.and_eq_true] at h
  change f (![x1, x2, x3, x4] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 4)))) (![x1, x2, x3, x4] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 3).succ))) (![x1, x2, x3, x4] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 2).succ.succ))) (![x1, x2, x3, x4] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 1).succ.succ.succ))) = true
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  fin_cases i
  · have he (j : Fin 3) : ![x1, x2, x3, x4] (swap 0 (0 : Fin 4) j.succ) = ![x2, x3, x4] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4] (0 : Fin 4)) (![x1, x2, x3, x4] (swap 0 (0 : Fin 4) (τ 0).succ)) (![x1, x2, x3, x4] (swap 0 (0 : Fin 4) (τ 1).succ)) (![x1, x2, x3, x4] (swap 0 (0 : Fin 4) (τ 2).succ)) = true
    simp only [he]
    exact sound3 (f x1) x2 x3 x4 h.1.1.1 τ
  · have he (j : Fin 3) : ![x1, x2, x3, x4] (swap 0 (1 : Fin 4) j.succ) = ![x1, x3, x4] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4] (1 : Fin 4)) (![x1, x2, x3, x4] (swap 0 (1 : Fin 4) (τ 0).succ)) (![x1, x2, x3, x4] (swap 0 (1 : Fin 4) (τ 1).succ)) (![x1, x2, x3, x4] (swap 0 (1 : Fin 4) (τ 2).succ)) = true
    simp only [he]
    exact sound3 (f x2) x1 x3 x4 h.1.1.2 τ
  · have he (j : Fin 3) : ![x1, x2, x3, x4] (swap 0 (2 : Fin 4) j.succ) = ![x2, x1, x4] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4] (2 : Fin 4)) (![x1, x2, x3, x4] (swap 0 (2 : Fin 4) (τ 0).succ)) (![x1, x2, x3, x4] (swap 0 (2 : Fin 4) (τ 1).succ)) (![x1, x2, x3, x4] (swap 0 (2 : Fin 4) (τ 2).succ)) = true
    simp only [he]
    exact sound3 (f x3) x2 x1 x4 h.1.2 τ
  · have he (j : Fin 3) : ![x1, x2, x3, x4] (swap 0 (3 : Fin 4) j.succ) = ![x2, x3, x1] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4] (3 : Fin 4)) (![x1, x2, x3, x4] (swap 0 (3 : Fin 4) (τ 0).succ)) (![x1, x2, x3, x4] (swap 0 (3 : Fin 4) (τ 1).succ)) (![x1, x2, x3, x4] (swap 0 (3 : Fin 4) (τ 2).succ)) = true
    simp only [he]
    exact sound3 (f x4) x2 x3 x1 h.2 τ

private def test5 (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (x1 x2 x3 x4 x5 : ℕ) : Bool :=
  test4 (f x1) x2 x3 x4 x5 &&
  test4 (f x2) x1 x3 x4 x5 &&
  test4 (f x3) x2 x1 x4 x5 &&
  test4 (f x4) x2 x3 x1 x5 &&
  test4 (f x5) x2 x3 x4 x1

set_option maxHeartbeats 2500000 in
private theorem sound5 (f : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (x1 x2 x3 x4 x5 : ℕ)
    (h : test5 f x1 x2 x3 x4 x5 = true) (σ : Perm (Fin 5)) :
    f (![x1, x2, x3, x4, x5] (σ 0)) (![x1, x2, x3, x4, x5] (σ 1)) (![x1, x2, x3, x4, x5] (σ 2)) (![x1, x2, x3, x4, x5] (σ 3)) (![x1, x2, x3, x4, x5] (σ 4)) = true := by
  obtain ⟨⟨i, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  simp only [test5, Bool.and_eq_true] at h
  change f (![x1, x2, x3, x4, x5] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 5)))) (![x1, x2, x3, x4, x5] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 4).succ))) (![x1, x2, x3, x4, x5] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 3).succ.succ))) (![x1, x2, x3, x4, x5] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 2).succ.succ.succ))) (![x1, x2, x3, x4, x5] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 1).succ.succ.succ.succ))) = true
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  fin_cases i
  · have he (j : Fin 4) : ![x1, x2, x3, x4, x5] (swap 0 (0 : Fin 5) j.succ) = ![x2, x3, x4, x5] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5] (0 : Fin 5)) (![x1, x2, x3, x4, x5] (swap 0 (0 : Fin 5) (τ 0).succ)) (![x1, x2, x3, x4, x5] (swap 0 (0 : Fin 5) (τ 1).succ)) (![x1, x2, x3, x4, x5] (swap 0 (0 : Fin 5) (τ 2).succ)) (![x1, x2, x3, x4, x5] (swap 0 (0 : Fin 5) (τ 3).succ)) = true
    simp only [he]
    exact sound4 (f x1) x2 x3 x4 x5 h.1.1.1.1 τ
  · have he (j : Fin 4) : ![x1, x2, x3, x4, x5] (swap 0 (1 : Fin 5) j.succ) = ![x1, x3, x4, x5] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5] (1 : Fin 5)) (![x1, x2, x3, x4, x5] (swap 0 (1 : Fin 5) (τ 0).succ)) (![x1, x2, x3, x4, x5] (swap 0 (1 : Fin 5) (τ 1).succ)) (![x1, x2, x3, x4, x5] (swap 0 (1 : Fin 5) (τ 2).succ)) (![x1, x2, x3, x4, x5] (swap 0 (1 : Fin 5) (τ 3).succ)) = true
    simp only [he]
    exact sound4 (f x2) x1 x3 x4 x5 h.1.1.1.2 τ
  · have he (j : Fin 4) : ![x1, x2, x3, x4, x5] (swap 0 (2 : Fin 5) j.succ) = ![x2, x1, x4, x5] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5] (2 : Fin 5)) (![x1, x2, x3, x4, x5] (swap 0 (2 : Fin 5) (τ 0).succ)) (![x1, x2, x3, x4, x5] (swap 0 (2 : Fin 5) (τ 1).succ)) (![x1, x2, x3, x4, x5] (swap 0 (2 : Fin 5) (τ 2).succ)) (![x1, x2, x3, x4, x5] (swap 0 (2 : Fin 5) (τ 3).succ)) = true
    simp only [he]
    exact sound4 (f x3) x2 x1 x4 x5 h.1.1.2 τ
  · have he (j : Fin 4) : ![x1, x2, x3, x4, x5] (swap 0 (3 : Fin 5) j.succ) = ![x2, x3, x1, x5] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5] (3 : Fin 5)) (![x1, x2, x3, x4, x5] (swap 0 (3 : Fin 5) (τ 0).succ)) (![x1, x2, x3, x4, x5] (swap 0 (3 : Fin 5) (τ 1).succ)) (![x1, x2, x3, x4, x5] (swap 0 (3 : Fin 5) (τ 2).succ)) (![x1, x2, x3, x4, x5] (swap 0 (3 : Fin 5) (τ 3).succ)) = true
    simp only [he]
    exact sound4 (f x4) x2 x3 x1 x5 h.1.2 τ
  · have he (j : Fin 4) : ![x1, x2, x3, x4, x5] (swap 0 (4 : Fin 5) j.succ) = ![x2, x3, x4, x1] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5] (4 : Fin 5)) (![x1, x2, x3, x4, x5] (swap 0 (4 : Fin 5) (τ 0).succ)) (![x1, x2, x3, x4, x5] (swap 0 (4 : Fin 5) (τ 1).succ)) (![x1, x2, x3, x4, x5] (swap 0 (4 : Fin 5) (τ 2).succ)) (![x1, x2, x3, x4, x5] (swap 0 (4 : Fin 5) (τ 3).succ)) = true
    simp only [he]
    exact sound4 (f x5) x2 x3 x4 x1 h.2 τ

private def test6 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (x1 x2 x3 x4 x5 x6 : ℕ) : Bool :=
  test5 (f x1) x2 x3 x4 x5 x6 &&
  test5 (f x2) x1 x3 x4 x5 x6 &&
  test5 (f x3) x2 x1 x4 x5 x6 &&
  test5 (f x4) x2 x3 x1 x5 x6 &&
  test5 (f x5) x2 x3 x4 x1 x6 &&
  test5 (f x6) x2 x3 x4 x5 x1

set_option maxHeartbeats 2500000 in
private theorem sound6 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (x1 x2 x3 x4 x5 x6 : ℕ)
    (h : test6 f x1 x2 x3 x4 x5 x6 = true) (σ : Perm (Fin 6)) :
    f (![x1, x2, x3, x4, x5, x6] (σ 0)) (![x1, x2, x3, x4, x5, x6] (σ 1)) (![x1, x2, x3, x4, x5, x6] (σ 2)) (![x1, x2, x3, x4, x5, x6] (σ 3)) (![x1, x2, x3, x4, x5, x6] (σ 4)) (![x1, x2, x3, x4, x5, x6] (σ 5)) = true := by
  obtain ⟨⟨i, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  simp only [test6, Bool.and_eq_true] at h
  change f (![x1, x2, x3, x4, x5, x6] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 6)))) (![x1, x2, x3, x4, x5, x6] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 5).succ))) (![x1, x2, x3, x4, x5, x6] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 4).succ.succ))) (![x1, x2, x3, x4, x5, x6] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 3).succ.succ.succ))) (![x1, x2, x3, x4, x5, x6] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 2).succ.succ.succ.succ))) (![x1, x2, x3, x4, x5, x6] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 1).succ.succ.succ.succ.succ))) = true
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  fin_cases i
  · have he (j : Fin 5) : ![x1, x2, x3, x4, x5, x6] (swap 0 (0 : Fin 6) j.succ) = ![x2, x3, x4, x5, x6] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6] (0 : Fin 6)) (![x1, x2, x3, x4, x5, x6] (swap 0 (0 : Fin 6) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (0 : Fin 6) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (0 : Fin 6) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (0 : Fin 6) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (0 : Fin 6) (τ 4).succ)) = true
    simp only [he]
    exact sound5 (f x1) x2 x3 x4 x5 x6 h.1.1.1.1.1 τ
  · have he (j : Fin 5) : ![x1, x2, x3, x4, x5, x6] (swap 0 (1 : Fin 6) j.succ) = ![x1, x3, x4, x5, x6] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6] (1 : Fin 6)) (![x1, x2, x3, x4, x5, x6] (swap 0 (1 : Fin 6) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (1 : Fin 6) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (1 : Fin 6) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (1 : Fin 6) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (1 : Fin 6) (τ 4).succ)) = true
    simp only [he]
    exact sound5 (f x2) x1 x3 x4 x5 x6 h.1.1.1.1.2 τ
  · have he (j : Fin 5) : ![x1, x2, x3, x4, x5, x6] (swap 0 (2 : Fin 6) j.succ) = ![x2, x1, x4, x5, x6] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6] (2 : Fin 6)) (![x1, x2, x3, x4, x5, x6] (swap 0 (2 : Fin 6) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (2 : Fin 6) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (2 : Fin 6) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (2 : Fin 6) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (2 : Fin 6) (τ 4).succ)) = true
    simp only [he]
    exact sound5 (f x3) x2 x1 x4 x5 x6 h.1.1.1.2 τ
  · have he (j : Fin 5) : ![x1, x2, x3, x4, x5, x6] (swap 0 (3 : Fin 6) j.succ) = ![x2, x3, x1, x5, x6] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6] (3 : Fin 6)) (![x1, x2, x3, x4, x5, x6] (swap 0 (3 : Fin 6) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (3 : Fin 6) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (3 : Fin 6) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (3 : Fin 6) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (3 : Fin 6) (τ 4).succ)) = true
    simp only [he]
    exact sound5 (f x4) x2 x3 x1 x5 x6 h.1.1.2 τ
  · have he (j : Fin 5) : ![x1, x2, x3, x4, x5, x6] (swap 0 (4 : Fin 6) j.succ) = ![x2, x3, x4, x1, x6] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6] (4 : Fin 6)) (![x1, x2, x3, x4, x5, x6] (swap 0 (4 : Fin 6) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (4 : Fin 6) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (4 : Fin 6) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (4 : Fin 6) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (4 : Fin 6) (τ 4).succ)) = true
    simp only [he]
    exact sound5 (f x5) x2 x3 x4 x1 x6 h.1.2 τ
  · have he (j : Fin 5) : ![x1, x2, x3, x4, x5, x6] (swap 0 (5 : Fin 6) j.succ) = ![x2, x3, x4, x5, x1] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6] (5 : Fin 6)) (![x1, x2, x3, x4, x5, x6] (swap 0 (5 : Fin 6) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (5 : Fin 6) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (5 : Fin 6) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (5 : Fin 6) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6] (swap 0 (5 : Fin 6) (τ 4).succ)) = true
    simp only [he]
    exact sound5 (f x6) x2 x3 x4 x5 x1 h.2 τ

private def test7 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (x1 x2 x3 x4 x5 x6 x7 : ℕ) : Bool :=
  test6 (f x1) x2 x3 x4 x5 x6 x7 &&
  test6 (f x2) x1 x3 x4 x5 x6 x7 &&
  test6 (f x3) x2 x1 x4 x5 x6 x7 &&
  test6 (f x4) x2 x3 x1 x5 x6 x7 &&
  test6 (f x5) x2 x3 x4 x1 x6 x7 &&
  test6 (f x6) x2 x3 x4 x5 x1 x7 &&
  test6 (f x7) x2 x3 x4 x5 x6 x1

set_option maxHeartbeats 2500000 in
private theorem sound7 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (x1 x2 x3 x4 x5 x6 x7 : ℕ)
    (h : test7 f x1 x2 x3 x4 x5 x6 x7 = true) (σ : Perm (Fin 7)) :
    f (![x1, x2, x3, x4, x5, x6, x7] (σ 0)) (![x1, x2, x3, x4, x5, x6, x7] (σ 1)) (![x1, x2, x3, x4, x5, x6, x7] (σ 2)) (![x1, x2, x3, x4, x5, x6, x7] (σ 3)) (![x1, x2, x3, x4, x5, x6, x7] (σ 4)) (![x1, x2, x3, x4, x5, x6, x7] (σ 5)) (![x1, x2, x3, x4, x5, x6, x7] (σ 6)) = true := by
  obtain ⟨⟨i, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  simp only [test7, Bool.and_eq_true] at h
  change f (![x1, x2, x3, x4, x5, x6, x7] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 7)))) (![x1, x2, x3, x4, x5, x6, x7] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 6).succ))) (![x1, x2, x3, x4, x5, x6, x7] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 5).succ.succ))) (![x1, x2, x3, x4, x5, x6, x7] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 4).succ.succ.succ))) (![x1, x2, x3, x4, x5, x6, x7] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 3).succ.succ.succ.succ))) (![x1, x2, x3, x4, x5, x6, x7] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 2).succ.succ.succ.succ.succ))) (![x1, x2, x3, x4, x5, x6, x7] (Perm.decomposeFin.symm (i, τ) ((0 : Fin 1).succ.succ.succ.succ.succ.succ))) = true
  simp only [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
  fin_cases i
  · have he (j : Fin 6) : ![x1, x2, x3, x4, x5, x6, x7] (swap 0 (0 : Fin 7) j.succ) = ![x2, x3, x4, x5, x6, x7] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6, x7] (0 : Fin 7)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (0 : Fin 7) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (0 : Fin 7) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (0 : Fin 7) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (0 : Fin 7) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (0 : Fin 7) (τ 4).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (0 : Fin 7) (τ 5).succ)) = true
    simp only [he]
    exact sound6 (f x1) x2 x3 x4 x5 x6 x7 h.1.1.1.1.1.1 τ
  · have he (j : Fin 6) : ![x1, x2, x3, x4, x5, x6, x7] (swap 0 (1 : Fin 7) j.succ) = ![x1, x3, x4, x5, x6, x7] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6, x7] (1 : Fin 7)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (1 : Fin 7) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (1 : Fin 7) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (1 : Fin 7) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (1 : Fin 7) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (1 : Fin 7) (τ 4).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (1 : Fin 7) (τ 5).succ)) = true
    simp only [he]
    exact sound6 (f x2) x1 x3 x4 x5 x6 x7 h.1.1.1.1.1.2 τ
  · have he (j : Fin 6) : ![x1, x2, x3, x4, x5, x6, x7] (swap 0 (2 : Fin 7) j.succ) = ![x2, x1, x4, x5, x6, x7] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6, x7] (2 : Fin 7)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (2 : Fin 7) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (2 : Fin 7) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (2 : Fin 7) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (2 : Fin 7) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (2 : Fin 7) (τ 4).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (2 : Fin 7) (τ 5).succ)) = true
    simp only [he]
    exact sound6 (f x3) x2 x1 x4 x5 x6 x7 h.1.1.1.1.2 τ
  · have he (j : Fin 6) : ![x1, x2, x3, x4, x5, x6, x7] (swap 0 (3 : Fin 7) j.succ) = ![x2, x3, x1, x5, x6, x7] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6, x7] (3 : Fin 7)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (3 : Fin 7) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (3 : Fin 7) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (3 : Fin 7) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (3 : Fin 7) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (3 : Fin 7) (τ 4).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (3 : Fin 7) (τ 5).succ)) = true
    simp only [he]
    exact sound6 (f x4) x2 x3 x1 x5 x6 x7 h.1.1.1.2 τ
  · have he (j : Fin 6) : ![x1, x2, x3, x4, x5, x6, x7] (swap 0 (4 : Fin 7) j.succ) = ![x2, x3, x4, x1, x6, x7] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6, x7] (4 : Fin 7)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (4 : Fin 7) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (4 : Fin 7) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (4 : Fin 7) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (4 : Fin 7) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (4 : Fin 7) (τ 4).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (4 : Fin 7) (τ 5).succ)) = true
    simp only [he]
    exact sound6 (f x5) x2 x3 x4 x1 x6 x7 h.1.1.2 τ
  · have he (j : Fin 6) : ![x1, x2, x3, x4, x5, x6, x7] (swap 0 (5 : Fin 7) j.succ) = ![x2, x3, x4, x5, x1, x7] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6, x7] (5 : Fin 7)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (5 : Fin 7) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (5 : Fin 7) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (5 : Fin 7) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (5 : Fin 7) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (5 : Fin 7) (τ 4).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (5 : Fin 7) (τ 5).succ)) = true
    simp only [he]
    exact sound6 (f x6) x2 x3 x4 x5 x1 x7 h.1.2 τ
  · have he (j : Fin 6) : ![x1, x2, x3, x4, x5, x6, x7] (swap 0 (6 : Fin 7) j.succ) = ![x2, x3, x4, x5, x6, x1] j := by
      fin_cases j <;> rfl
    change f (![x1, x2, x3, x4, x5, x6, x7] (6 : Fin 7)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (6 : Fin 7) (τ 0).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (6 : Fin 7) (τ 1).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (6 : Fin 7) (τ 2).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (6 : Fin 7) (τ 3).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (6 : Fin 7) (τ 4).succ)) (![x1, x2, x3, x4, x5, x6, x7] (swap 0 (6 : Fin 7) (τ 5).succ)) = true
    simp only [he]
    exact sound6 (f x7) x2 x3 x4 x5 x6 x1 h.2 τ

-- Order 2. The identity has permanent 4.
-- costN is the column expansion with shared minors. formulaN checks it
-- symbolically. linkN identifies the band entries with the indexed primes.
private def cost1 (x1 : ℕ) : ℕ :=
  let v0 := x1
  x1 * v0

set_option maxHeartbeats 4000000 in
private theorem formula1 (x1 : ℕ) :
    (Matrix.of ![![0, x1], ![x1, 0]]).permanent =
      cost1 x1 := by
  have h : (id : Fin 2 → Fin 2) = ![(0 : Fin 2), (0 : Fin 1).succ] := by funext j; fin_cases j <;> rfl
  rw [start, h]
  unfold cost1
  simp only [expand2, expand1, of_apply, cons_val_zero, cons_val_succ, zero_mul, zero_add]

set_option maxHeartbeats 4000000 in
private theorem link1 (σ : Perm (Fin 1)) :
    (toeplitz 1 σ).permanent = cost1 (![2] (σ 0)) := by
  have h : ![2] = (fun i : Fin 1 => Nat.nth Nat.Prime i.val) := by
    funext i
    fin_cases i
    · exact (Nat.nth_count (p := Nat.Prime) (n := 2) (by decide)).symm
  rw [h, ← formula1]
  apply congrArg Matrix.permanent
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem verify1 : test1 (fun x1 => Nat.ble 4 (cost1 x1)) 2 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem bound1 (σ : Perm (Fin 1)) :
    (toeplitz 1 (Equiv.refl _)).permanent ≤ (toeplitz 1 σ).permanent := by
  have h := sound1 (fun x1 => Nat.ble 4 (cost1 x1)) 2 verify1 σ
  rw [link1, link1]
  have he : cost1 2 = 4 := by decide +kernel
  change cost1 2 ≤ _
  rw [he]
  exact Nat.le_of_ble_eq_true h

-- Order 3. The identity has permanent 24.
private def cost2 (x1 x2 : ℕ) : ℕ :=
  let v0 := x2
  let v1 := x1
  let v2 := 0
  let v01 := x1 * v1
  let v02 := x1 * v2 + x1 * v0
  x1 * v02 + x2 * v01

set_option maxHeartbeats 4000000 in
private theorem formula2 (x1 x2 : ℕ) :
    (Matrix.of ![![0, x1, x2], ![x1, 0, x1], ![x2, x1, 0]]).permanent =
      cost2 x1 x2 := by
  have h : (id : Fin 3 → Fin 3) = ![(0 : Fin 3), (0 : Fin 2).succ, (0 : Fin 1).succ.succ] := by funext j; fin_cases j <;> rfl
  rw [start, h]
  unfold cost2
  simp only [expand3, expand2, expand1, of_apply, cons_val_zero, cons_val_succ, zero_mul, zero_add, add_zero]

set_option maxHeartbeats 4000000 in
private theorem link2 (σ : Perm (Fin 2)) :
    (toeplitz 2 σ).permanent = cost2 (![2, 3] (σ 0)) (![2, 3] (σ 1)) := by
  have h : ![2, 3] = (fun i : Fin 2 => Nat.nth Nat.Prime i.val) := by
    funext i
    fin_cases i
    · exact (Nat.nth_count (p := Nat.Prime) (n := 2) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 3) (by decide)).symm
  rw [h, ← formula2]
  apply congrArg Matrix.permanent
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem verify2 : test2 (fun x1 x2 => Nat.ble 24 (cost2 x1 x2)) 2 3 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem bound2 (σ : Perm (Fin 2)) :
    (toeplitz 2 (Equiv.refl _)).permanent ≤ (toeplitz 2 σ).permanent := by
  have h := sound2 (fun x1 x2 => Nat.ble 24 (cost2 x1 x2)) 2 3 verify2 σ
  rw [link2, link2]
  have he : cost2 2 3 = 24 := by decide +kernel
  change cost2 2 3 ≤ _
  rw [he]
  exact Nat.le_of_ble_eq_true h

-- Order 4. The identity has permanent 529.
private def cost3 (x1 x2 x3 : ℕ) : ℕ :=
  let v0 := x3
  let v1 := x2
  let v2 := x1
  let v3 := 0
  let v01 := x2 * v1 + x1 * v0
  let v02 := x2 * v2
  let v03 := x2 * v3 + x1 * v0
  let v12 := x1 * v2
  let v13 := x1 * v3 + x1 * v1
  let v23 := x1 * v2
  let v012 := x1 * v12 + x1 * v01
  let v013 := x1 * v13 + x2 * v01
  let v023 := x1 * v23 + x1 * v03 + x2 * v02
  x1 * v023 + x2 * v013 + x3 * v012

set_option maxHeartbeats 4000000 in
private theorem formula3 (x1 x2 x3 : ℕ) :
    (Matrix.of ![![0, x1, x2, x3], ![x1, 0, x1, x2], ![x2, x1, 0, x1], ![x3, x2, x1, 0]]).permanent =
      cost3 x1 x2 x3 := by
  have h : (id : Fin 4 → Fin 4) = ![(0 : Fin 4), (0 : Fin 3).succ, (0 : Fin 2).succ.succ, (0 : Fin 1).succ.succ.succ] := by funext j; fin_cases j <;> rfl
  rw [start, h]
  unfold cost3
  simp only [expand4, expand3, expand2, expand1, of_apply, cons_val_zero, cons_val_succ, zero_mul, zero_add, add_zero]

set_option maxHeartbeats 4000000 in
private theorem link3 (σ : Perm (Fin 3)) :
    (toeplitz 3 σ).permanent = cost3 (![2, 3, 5] (σ 0)) (![2, 3, 5] (σ 1)) (![2, 3, 5] (σ 2)) := by
  have h : ![2, 3, 5] = (fun i : Fin 3 => Nat.nth Nat.Prime i.val) := by
    funext i
    fin_cases i
    · exact (Nat.nth_count (p := Nat.Prime) (n := 2) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 3) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 5) (by decide)).symm
  rw [h, ← formula3]
  apply congrArg Matrix.permanent
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem verify3 : test3 (fun x1 x2 x3 => Nat.ble 529 (cost3 x1 x2 x3)) 2 3 5 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem bound3 (σ : Perm (Fin 3)) :
    (toeplitz 3 (Equiv.refl _)).permanent ≤ (toeplitz 3 σ).permanent := by
  have h := sound3 (fun x1 x2 x3 => Nat.ble 529 (cost3 x1 x2 x3)) 2 3 5 verify3 σ
  rw [link3, link3]
  have he : cost3 2 3 5 = 529 := by decide +kernel
  change cost3 2 3 5 ≤ _
  rw [he]
  exact Nat.le_of_ble_eq_true h

-- Order 5. The identity has permanent 16100.
private def cost4 (x1 x2 x3 x4 : ℕ) : ℕ :=
  let v0 := x4
  let v1 := x3
  let v2 := x2
  let v3 := x1
  let v4 := 0
  let v01 := x3 * v1 + x2 * v0
  let v02 := x3 * v2 + x1 * v0
  let v03 := x3 * v3
  let v04 := x3 * v4 + x1 * v0
  let v12 := x2 * v2 + x1 * v1
  let v13 := x2 * v3
  let v14 := x2 * v4 + x1 * v1
  let v23 := x1 * v3
  let v24 := x1 * v4 + x1 * v2
  let v34 := x1 * v3
  let v012 := x2 * v12 + x1 * v02
  let v013 := x2 * v13 + x1 * v03 + x1 * v01
  let v014 := x2 * v14 + x1 * v04 + x2 * v01
  let v023 := x2 * v23 + x1 * v02
  let v024 := x2 * v24 + x2 * v02
  let v034 := x2 * v34 + x1 * v04 + x2 * v03
  let v123 := x1 * v23 + x1 * v12
  let v124 := x1 * v24 + x2 * v12
  let v134 := x1 * v34 + x1 * v14 + x2 * v13
  let v234 := x1 * v24 + x2 * v23
  let v0123 := x1 * v123 + x1 * v013 + x2 * v012
  let v0124 := x1 * v124 + x1 * v014 + x3 * v012
  let v0134 := x1 * v134 + x2 * v014 + x3 * v013
  let v0234 := x1 * v234 + x1 * v034 + x2 * v024 + x3 * v023
  x1 * v0234 + x2 * v0134 + x3 * v0124 + x4 * v0123

set_option maxHeartbeats 4000000 in
private theorem formula4 (x1 x2 x3 x4 : ℕ) :
    (Matrix.of ![![0, x1, x2, x3, x4], ![x1, 0, x1, x2, x3], ![x2, x1, 0, x1, x2], ![x3, x2, x1, 0, x1], ![x4, x3, x2, x1, 0]]).permanent =
      cost4 x1 x2 x3 x4 := by
  have h : (id : Fin 5 → Fin 5) = ![(0 : Fin 5), (0 : Fin 4).succ, (0 : Fin 3).succ.succ, (0 : Fin 2).succ.succ.succ, (0 : Fin 1).succ.succ.succ.succ] := by funext j; fin_cases j <;> rfl
  rw [start, h]
  unfold cost4
  simp only [expand5, expand4, expand3, expand2, expand1, of_apply, cons_val_zero, cons_val_succ, zero_mul, zero_add, add_zero]

set_option maxHeartbeats 4000000 in
private theorem link4 (σ : Perm (Fin 4)) :
    (toeplitz 4 σ).permanent = cost4 (![2, 3, 5, 7] (σ 0)) (![2, 3, 5, 7] (σ 1)) (![2, 3, 5, 7] (σ 2)) (![2, 3, 5, 7] (σ 3)) := by
  have h : ![2, 3, 5, 7] = (fun i : Fin 4 => Nat.nth Nat.Prime i.val) := by
    funext i
    fin_cases i
    · exact (Nat.nth_count (p := Nat.Prime) (n := 2) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 3) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 5) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 7) (by decide)).symm
  rw [h, ← formula4]
  apply congrArg Matrix.permanent
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem verify4 : test4 (fun x1 x2 x3 x4 => Nat.ble 16100 (cost4 x1 x2 x3 x4)) 2 3 5 7 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem bound4 (σ : Perm (Fin 4)) :
    (toeplitz 4 (Equiv.refl _)).permanent ≤ (toeplitz 4 σ).permanent := by
  have h := sound4 (fun x1 x2 x3 x4 => Nat.ble 16100 (cost4 x1 x2 x3 x4)) 2 3 5 7 verify4 σ
  rw [link4, link4]
  have he : cost4 2 3 5 7 = 16100 := by decide +kernel
  change cost4 2 3 5 7 ≤ _
  rw [he]
  exact Nat.le_of_ble_eq_true h

-- Order 6. The identity has permanent 919037.
private def cost5 (x1 x2 x3 x4 x5 : ℕ) : ℕ :=
  let v0 := x5
  let v1 := x4
  let v2 := x3
  let v3 := x2
  let v4 := x1
  let v5 := 0
  let v01 := x4 * v1 + x3 * v0
  let v02 := x4 * v2 + x2 * v0
  let v03 := x4 * v3 + x1 * v0
  let v04 := x4 * v4
  let v05 := x4 * v5 + x1 * v0
  let v12 := x3 * v2 + x2 * v1
  let v13 := x3 * v3 + x1 * v1
  let v14 := x3 * v4
  let v15 := x3 * v5 + x1 * v1
  let v23 := x2 * v3 + x1 * v2
  let v24 := x2 * v4
  let v25 := x2 * v5 + x1 * v2
  let v34 := x1 * v4
  let v35 := x1 * v5 + x1 * v3
  let v45 := x1 * v4
  let v012 := x3 * v12 + x2 * v02 + x1 * v01
  let v013 := x3 * v13 + x2 * v03
  let v014 := x3 * v14 + x2 * v04 + x1 * v01
  let v015 := x3 * v15 + x2 * v05 + x2 * v01
  let v023 := x3 * v23 + x1 * v03
  let v024 := x3 * v24 + x1 * v04 + x1 * v02
  let v025 := x3 * v25 + x1 * v05 + x2 * v02
  let v034 := x3 * v34 + x1 * v03
  let v035 := x3 * v35 + x2 * v03
  let v045 := x3 * v45 + x1 * v05 + x2 * v04
  let v123 := x2 * v23 + x1 * v13
  let v124 := x2 * v24 + x1 * v14 + x1 * v12
  let v125 := x2 * v25 + x1 * v15 + x2 * v12
  let v134 := x2 * v34 + x1 * v13
  let v135 := x2 * v35 + x2 * v13
  let v145 := x2 * v45 + x1 * v15 + x2 * v14
  let v234 := x1 * v34 + x1 * v23
  let v235 := x1 * v35 + x2 * v23
  let v245 := x1 * v45 + x1 * v25 + x2 * v24
  let v345 := x1 * v35 + x2 * v34
  let v0123 := x2 * v123 + x1 * v023 + x1 * v012
  let v0124 := x2 * v124 + x1 * v024 + x2 * v012
  let v0125 := x2 * v125 + x1 * v025 + x3 * v012
  let v0134 := x2 * v134 + x1 * v034 + x1 * v014 + x2 * v013
  let v0135 := x2 * v135 + x1 * v035 + x1 * v015 + x3 * v013
  let v0145 := x2 * v145 + x1 * v045 + x2 * v015 + x3 * v014
  let v0234 := x2 * v234 + x1 * v024 + x2 * v023
  let v0235 := x2 * v235 + x1 * v025 + x3 * v023
  let v0245 := x2 * v245 + x2 * v025 + x3 * v024
  let v0345 := x2 * v345 + x1 * v045 + x2 * v035 + x3 * v034
  let v1234 := x1 * v234 + x1 * v124 + x2 * v123
  let v1235 := x1 * v235 + x1 * v125 + x3 * v123
  let v1245 := x1 * v245 + x2 * v125 + x3 * v124
  let v1345 := x1 * v345 + x1 * v145 + x2 * v135 + x3 * v134
  let v2345 := x1 * v245 + x2 * v235 + x3 * v234
  let v01234 := x1 * v1234 + x1 * v0134 + x2 * v0124 + x3 * v0123
  let v01235 := x1 * v1235 + x1 * v0135 + x2 * v0125 + x4 * v0123
  let v01245 := x1 * v1245 + x1 * v0145 + x3 * v0125 + x4 * v0124
  let v01345 := x1 * v1345 + x2 * v0145 + x3 * v0135 + x4 * v0134
  let v02345 := x1 * v2345 + x1 * v0345 + x2 * v0245 + x3 * v0235 + x4 * v0234
  x1 * v02345 + x2 * v01345 + x3 * v01245 + x4 * v01235 + x5 * v01234

set_option maxHeartbeats 4000000 in
private theorem formula5 (x1 x2 x3 x4 x5 : ℕ) :
    (Matrix.of ![![0, x1, x2, x3, x4, x5], ![x1, 0, x1, x2, x3, x4], ![x2, x1, 0, x1, x2, x3], ![x3, x2, x1, 0, x1, x2], ![x4, x3, x2, x1, 0, x1], ![x5, x4, x3, x2, x1, 0]]).permanent =
      cost5 x1 x2 x3 x4 x5 := by
  have h : (id : Fin 6 → Fin 6) = ![(0 : Fin 6), (0 : Fin 5).succ, (0 : Fin 4).succ.succ, (0 : Fin 3).succ.succ.succ, (0 : Fin 2).succ.succ.succ.succ, (0 : Fin 1).succ.succ.succ.succ.succ] := by funext j; fin_cases j <;> rfl
  rw [start, h]
  unfold cost5
  simp only [expand6, expand5, expand4, expand3, expand2, expand1, of_apply, cons_val_zero, cons_val_succ, zero_mul, zero_add, add_zero]

set_option maxHeartbeats 4000000 in
private theorem link5 (σ : Perm (Fin 5)) :
    (toeplitz 5 σ).permanent = cost5 (![2, 3, 5, 7, 11] (σ 0)) (![2, 3, 5, 7, 11] (σ 1)) (![2, 3, 5, 7, 11] (σ 2)) (![2, 3, 5, 7, 11] (σ 3)) (![2, 3, 5, 7, 11] (σ 4)) := by
  have h : ![2, 3, 5, 7, 11] = (fun i : Fin 5 => Nat.nth Nat.Prime i.val) := by
    funext i
    fin_cases i
    · exact (Nat.nth_count (p := Nat.Prime) (n := 2) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 3) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 5) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 7) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 11) (by decide)).symm
  rw [h, ← formula5]
  apply congrArg Matrix.permanent
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem verify5 : test5 (fun x1 x2 x3 x4 x5 => Nat.ble 919037 (cost5 x1 x2 x3 x4 x5)) 2 3 5 7 11 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem bound5 (σ : Perm (Fin 5)) :
    (toeplitz 5 (Equiv.refl _)).permanent ≤ (toeplitz 5 σ).permanent := by
  have h := sound5 (fun x1 x2 x3 x4 x5 => Nat.ble 919037 (cost5 x1 x2 x3 x4 x5)) 2 3 5 7 11 verify5 σ
  rw [link5, link5]
  have he : cost5 2 3 5 7 11 = 919037 := by decide +kernel
  change cost5 2 3 5 7 11 ≤ _
  rw [he]
  exact Nat.le_of_ble_eq_true h

-- Order 7. The identity has permanent 75568846.
private def cost6 (x1 x2 x3 x4 x5 x6 : ℕ) : ℕ :=
  let v0 := x6
  let v1 := x5
  let v2 := x4
  let v3 := x3
  let v4 := x2
  let v5 := x1
  let v6 := 0
  let v01 := x5 * v1 + x4 * v0
  let v02 := x5 * v2 + x3 * v0
  let v03 := x5 * v3 + x2 * v0
  let v04 := x5 * v4 + x1 * v0
  let v05 := x5 * v5
  let v06 := x5 * v6 + x1 * v0
  let v12 := x4 * v2 + x3 * v1
  let v13 := x4 * v3 + x2 * v1
  let v14 := x4 * v4 + x1 * v1
  let v15 := x4 * v5
  let v16 := x4 * v6 + x1 * v1
  let v23 := x3 * v3 + x2 * v2
  let v24 := x3 * v4 + x1 * v2
  let v25 := x3 * v5
  let v26 := x3 * v6 + x1 * v2
  let v34 := x2 * v4 + x1 * v3
  let v35 := x2 * v5
  let v36 := x2 * v6 + x1 * v3
  let v45 := x1 * v5
  let v46 := x1 * v6 + x1 * v4
  let v56 := x1 * v5
  let v012 := x4 * v12 + x3 * v02 + x2 * v01
  let v013 := x4 * v13 + x3 * v03 + x1 * v01
  let v014 := x4 * v14 + x3 * v04
  let v015 := x4 * v15 + x3 * v05 + x1 * v01
  let v016 := x4 * v16 + x3 * v06 + x2 * v01
  let v023 := x4 * v23 + x2 * v03 + x1 * v02
  let v024 := x4 * v24 + x2 * v04
  let v025 := x4 * v25 + x2 * v05 + x1 * v02
  let v026 := x4 * v26 + x2 * v06 + x2 * v02
  let v034 := x4 * v34 + x1 * v04
  let v035 := x4 * v35 + x1 * v05 + x1 * v03
  let v036 := x4 * v36 + x1 * v06 + x2 * v03
  let v045 := x4 * v45 + x1 * v04
  let v046 := x4 * v46 + x2 * v04
  let v056 := x4 * v56 + x1 * v06 + x2 * v05
  let v123 := x3 * v23 + x2 * v13 + x1 * v12
  let v124 := x3 * v24 + x2 * v14
  let v125 := x3 * v25 + x2 * v15 + x1 * v12
  let v126 := x3 * v26 + x2 * v16 + x2 * v12
  let v134 := x3 * v34 + x1 * v14
  let v135 := x3 * v35 + x1 * v15 + x1 * v13
  let v136 := x3 * v36 + x1 * v16 + x2 * v13
  let v145 := x3 * v45 + x1 * v14
  let v146 := x3 * v46 + x2 * v14
  let v156 := x3 * v56 + x1 * v16 + x2 * v15
  let v234 := x2 * v34 + x1 * v24
  let v235 := x2 * v35 + x1 * v25 + x1 * v23
  let v236 := x2 * v36 + x1 * v26 + x2 * v23
  let v245 := x2 * v45 + x1 * v24
  let v246 := x2 * v46 + x2 * v24
  let v256 := x2 * v56 + x1 * v26 + x2 * v25
  let v345 := x1 * v45 + x1 * v34
  let v346 := x1 * v46 + x2 * v34
  let v356 := x1 * v56 + x1 * v36 + x2 * v35
  let v456 := x1 * v46 + x2 * v45
  let v0123 := x3 * v123 + x2 * v023 + x1 * v013
  let v0124 := x3 * v124 + x2 * v024 + x1 * v014 + x1 * v012
  let v0125 := x3 * v125 + x2 * v025 + x1 * v015 + x2 * v012
  let v0126 := x3 * v126 + x2 * v026 + x1 * v016 + x3 * v012
  let v0134 := x3 * v134 + x2 * v034 + x1 * v013
  let v0135 := x3 * v135 + x2 * v035 + x2 * v013
  let v0136 := x3 * v136 + x2 * v036 + x3 * v013
  let v0145 := x3 * v145 + x2 * v045 + x1 * v015 + x2 * v014
  let v0146 := x3 * v146 + x2 * v046 + x1 * v016 + x3 * v014
  let v0156 := x3 * v156 + x2 * v056 + x2 * v016 + x3 * v015
  let v0234 := x3 * v234 + x1 * v034 + x1 * v023
  let v0235 := x3 * v235 + x1 * v035 + x2 * v023
  let v0236 := x3 * v236 + x1 * v036 + x3 * v023
  let v0245 := x3 * v245 + x1 * v045 + x1 * v025 + x2 * v024
  let v0246 := x3 * v246 + x1 * v046 + x1 * v026 + x3 * v024
  let v0256 := x3 * v256 + x1 * v056 + x2 * v026 + x3 * v025
  let v0345 := x3 * v345 + x1 * v035 + x2 * v034
  let v0346 := x3 * v346 + x1 * v036 + x3 * v034
  let v0356 := x3 * v356 + x2 * v036 + x3 * v035
  let v0456 := x3 * v456 + x1 * v056 + x2 * v046 + x3 * v045
  let v1234 := x2 * v234 + x1 * v134 + x1 * v123
  let v1235 := x2 * v235 + x1 * v135 + x2 * v123
  let v1236 := x2 * v236 + x1 * v136 + x3 * v123
  let v1245 := x2 * v245 + x1 * v145 + x1 * v125 + x2 * v124
  let v1246 := x2 * v246 + x1 * v146 + x1 * v126 + x3 * v124
  let v1256 := x2 * v256 + x1 * v156 + x2 * v126 + x3 * v125
  let v1345 := x2 * v345 + x1 * v135 + x2 * v134
  let v1346 := x2 * v346 + x1 * v136 + x3 * v134
  let v1356 := x2 * v356 + x2 * v136 + x3 * v135
  let v1456 := x2 * v456 + x1 * v156 + x2 * v146 + x3 * v145
  let v2345 := x1 * v345 + x1 * v235 + x2 * v234
  let v2346 := x1 * v346 + x1 * v236 + x3 * v234
  let v2356 := x1 * v356 + x2 * v236 + x3 * v235
  let v2456 := x1 * v456 + x1 * v256 + x2 * v246 + x3 * v245
  let v3456 := x1 * v356 + x2 * v346 + x3 * v345
  let v01234 := x2 * v1234 + x1 * v0234 + x1 * v0124 + x2 * v0123
  let v01235 := x2 * v1235 + x1 * v0235 + x1 * v0125 + x3 * v0123
  let v01236 := x2 * v1236 + x1 * v0236 + x1 * v0126 + x4 * v0123
  let v01245 := x2 * v1245 + x1 * v0245 + x2 * v0125 + x3 * v0124
  let v01246 := x2 * v1246 + x1 * v0246 + x2 * v0126 + x4 * v0124
  let v01256 := x2 * v1256 + x1 * v0256 + x3 * v0126 + x4 * v0125
  let v01345 := x2 * v1345 + x1 * v0345 + x1 * v0145 + x2 * v0135 + x3 * v0134
  let v01346 := x2 * v1346 + x1 * v0346 + x1 * v0146 + x2 * v0136 + x4 * v0134
  let v01356 := x2 * v1356 + x1 * v0356 + x1 * v0156 + x3 * v0136 + x4 * v0135
  let v01456 := x2 * v1456 + x1 * v0456 + x2 * v0156 + x3 * v0146 + x4 * v0145
  let v02345 := x2 * v2345 + x1 * v0245 + x2 * v0235 + x3 * v0234
  let v02346 := x2 * v2346 + x1 * v0246 + x2 * v0236 + x4 * v0234
  let v02356 := x2 * v2356 + x1 * v0256 + x3 * v0236 + x4 * v0235
  let v02456 := x2 * v2456 + x2 * v0256 + x3 * v0246 + x4 * v0245
  let v03456 := x2 * v3456 + x1 * v0456 + x2 * v0356 + x3 * v0346 + x4 * v0345
  let v12345 := x1 * v2345 + x1 * v1245 + x2 * v1235 + x3 * v1234
  let v12346 := x1 * v2346 + x1 * v1246 + x2 * v1236 + x4 * v1234
  let v12356 := x1 * v2356 + x1 * v1256 + x3 * v1236 + x4 * v1235
  let v12456 := x1 * v2456 + x2 * v1256 + x3 * v1246 + x4 * v1245
  let v13456 := x1 * v3456 + x1 * v1456 + x2 * v1356 + x3 * v1346 + x4 * v1345
  let v23456 := x1 * v2456 + x2 * v2356 + x3 * v2346 + x4 * v2345
  let v012345 := x1 * v12345 + x1 * v01345 + x2 * v01245 + x3 * v01235 + x4 * v01234
  let v012346 := x1 * v12346 + x1 * v01346 + x2 * v01246 + x3 * v01236 + x5 * v01234
  let v012356 := x1 * v12356 + x1 * v01356 + x2 * v01256 + x4 * v01236 + x5 * v01235
  let v012456 := x1 * v12456 + x1 * v01456 + x3 * v01256 + x4 * v01246 + x5 * v01245
  let v013456 := x1 * v13456 + x2 * v01456 + x3 * v01356 + x4 * v01346 + x5 * v01345
  let v023456 := x1 * v23456 + x1 * v03456 + x2 * v02456 + x3 * v02356 + x4 * v02346 + x5 * v02345
  x1 * v023456 + x2 * v013456 + x3 * v012456 + x4 * v012356 + x5 * v012346 + x6 * v012345

set_option maxHeartbeats 4000000 in
private theorem formula6 (x1 x2 x3 x4 x5 x6 : ℕ) :
    (Matrix.of ![![0, x1, x2, x3, x4, x5, x6], ![x1, 0, x1, x2, x3, x4, x5], ![x2, x1, 0, x1, x2, x3, x4], ![x3, x2, x1, 0, x1, x2, x3], ![x4, x3, x2, x1, 0, x1, x2], ![x5, x4, x3, x2, x1, 0, x1], ![x6, x5, x4, x3, x2, x1, 0]]).permanent =
      cost6 x1 x2 x3 x4 x5 x6 := by
  have h : (id : Fin 7 → Fin 7) = ![(0 : Fin 7), (0 : Fin 6).succ, (0 : Fin 5).succ.succ, (0 : Fin 4).succ.succ.succ, (0 : Fin 3).succ.succ.succ.succ, (0 : Fin 2).succ.succ.succ.succ.succ, (0 : Fin 1).succ.succ.succ.succ.succ.succ] := by funext j; fin_cases j <;> rfl
  rw [start, h]
  unfold cost6
  simp only [expand7, expand6, expand5, expand4, expand3, expand2, expand1, of_apply, cons_val_zero, cons_val_succ, zero_mul, zero_add, add_zero]

set_option maxHeartbeats 4000000 in
private theorem link6 (σ : Perm (Fin 6)) :
    (toeplitz 6 σ).permanent = cost6 (![2, 3, 5, 7, 11, 13] (σ 0)) (![2, 3, 5, 7, 11, 13] (σ 1)) (![2, 3, 5, 7, 11, 13] (σ 2)) (![2, 3, 5, 7, 11, 13] (σ 3)) (![2, 3, 5, 7, 11, 13] (σ 4)) (![2, 3, 5, 7, 11, 13] (σ 5)) := by
  have h : ![2, 3, 5, 7, 11, 13] = (fun i : Fin 6 => Nat.nth Nat.Prime i.val) := by
    funext i
    fin_cases i
    · exact (Nat.nth_count (p := Nat.Prime) (n := 2) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 3) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 5) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 7) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 11) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 13) (by decide)).symm
  rw [h, ← formula6]
  apply congrArg Matrix.permanent
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem verify6 : test6 (fun x1 x2 x3 x4 x5 x6 => Nat.ble 75568846 (cost6 x1 x2 x3 x4 x5 x6)) 2 3 5 7 11 13 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem bound6 (σ : Perm (Fin 6)) :
    (toeplitz 6 (Equiv.refl _)).permanent ≤ (toeplitz 6 σ).permanent := by
  have h := sound6 (fun x1 x2 x3 x4 x5 x6 => Nat.ble 75568846 (cost6 x1 x2 x3 x4 x5 x6)) 2 3 5 7 11 13 verify6 σ
  rw [link6, link6]
  have he : cost6 2 3 5 7 11 13 = 75568846 := by decide +kernel
  change cost6 2 3 5 7 11 13 ≤ _
  rw [he]
  exact Nat.le_of_ble_eq_true h

-- Order 8. The identity has permanent 9196890092.
private def cost7 (x1 x2 x3 x4 x5 x6 x7 : ℕ) : ℕ :=
  let v0 := x7
  let v1 := x6
  let v2 := x5
  let v3 := x4
  let v4 := x3
  let v5 := x2
  let v6 := x1
  let v7 := 0
  let v01 := x6 * v1 + x5 * v0
  let v02 := x6 * v2 + x4 * v0
  let v03 := x6 * v3 + x3 * v0
  let v04 := x6 * v4 + x2 * v0
  let v05 := x6 * v5 + x1 * v0
  let v06 := x6 * v6
  let v07 := x6 * v7 + x1 * v0
  let v12 := x5 * v2 + x4 * v1
  let v13 := x5 * v3 + x3 * v1
  let v14 := x5 * v4 + x2 * v1
  let v15 := x5 * v5 + x1 * v1
  let v16 := x5 * v6
  let v17 := x5 * v7 + x1 * v1
  let v23 := x4 * v3 + x3 * v2
  let v24 := x4 * v4 + x2 * v2
  let v25 := x4 * v5 + x1 * v2
  let v26 := x4 * v6
  let v27 := x4 * v7 + x1 * v2
  let v34 := x3 * v4 + x2 * v3
  let v35 := x3 * v5 + x1 * v3
  let v36 := x3 * v6
  let v37 := x3 * v7 + x1 * v3
  let v45 := x2 * v5 + x1 * v4
  let v46 := x2 * v6
  let v47 := x2 * v7 + x1 * v4
  let v56 := x1 * v6
  let v57 := x1 * v7 + x1 * v5
  let v67 := x1 * v6
  let v012 := x5 * v12 + x4 * v02 + x3 * v01
  let v013 := x5 * v13 + x4 * v03 + x2 * v01
  let v014 := x5 * v14 + x4 * v04 + x1 * v01
  let v015 := x5 * v15 + x4 * v05
  let v016 := x5 * v16 + x4 * v06 + x1 * v01
  let v017 := x5 * v17 + x4 * v07 + x2 * v01
  let v023 := x5 * v23 + x3 * v03 + x2 * v02
  let v024 := x5 * v24 + x3 * v04 + x1 * v02
  let v025 := x5 * v25 + x3 * v05
  let v026 := x5 * v26 + x3 * v06 + x1 * v02
  let v027 := x5 * v27 + x3 * v07 + x2 * v02
  let v034 := x5 * v34 + x2 * v04 + x1 * v03
  let v035 := x5 * v35 + x2 * v05
  let v036 := x5 * v36 + x2 * v06 + x1 * v03
  let v037 := x5 * v37 + x2 * v07 + x2 * v03
  let v045 := x5 * v45 + x1 * v05
  let v046 := x5 * v46 + x1 * v06 + x1 * v04
  let v047 := x5 * v47 + x1 * v07 + x2 * v04
  let v056 := x5 * v56 + x1 * v05
  let v057 := x5 * v57 + x2 * v05
  let v067 := x5 * v67 + x1 * v07 + x2 * v06
  let v123 := x4 * v23 + x3 * v13 + x2 * v12
  let v124 := x4 * v24 + x3 * v14 + x1 * v12
  let v125 := x4 * v25 + x3 * v15
  let v126 := x4 * v26 + x3 * v16 + x1 * v12
  let v127 := x4 * v27 + x3 * v17 + x2 * v12
  let v134 := x4 * v34 + x2 * v14 + x1 * v13
  let v135 := x4 * v35 + x2 * v15
  let v136 := x4 * v36 + x2 * v16 + x1 * v13
  let v137 := x4 * v37 + x2 * v17 + x2 * v13
  let v145 := x4 * v45 + x1 * v15
  let v146 := x4 * v46 + x1 * v16 + x1 * v14
  let v147 := x4 * v47 + x1 * v17 + x2 * v14
  let v156 := x4 * v56 + x1 * v15
  let v157 := x4 * v57 + x2 * v15
  let v167 := x4 * v67 + x1 * v17 + x2 * v16
  let v234 := x3 * v34 + x2 * v24 + x1 * v23
  let v235 := x3 * v35 + x2 * v25
  let v236 := x3 * v36 + x2 * v26 + x1 * v23
  let v237 := x3 * v37 + x2 * v27 + x2 * v23
  let v245 := x3 * v45 + x1 * v25
  let v246 := x3 * v46 + x1 * v26 + x1 * v24
  let v247 := x3 * v47 + x1 * v27 + x2 * v24
  let v256 := x3 * v56 + x1 * v25
  let v257 := x3 * v57 + x2 * v25
  let v267 := x3 * v67 + x1 * v27 + x2 * v26
  let v345 := x2 * v45 + x1 * v35
  let v346 := x2 * v46 + x1 * v36 + x1 * v34
  let v347 := x2 * v47 + x1 * v37 + x2 * v34
  let v356 := x2 * v56 + x1 * v35
  let v357 := x2 * v57 + x2 * v35
  let v367 := x2 * v67 + x1 * v37 + x2 * v36
  let v456 := x1 * v56 + x1 * v45
  let v457 := x1 * v57 + x2 * v45
  let v467 := x1 * v67 + x1 * v47 + x2 * v46
  let v567 := x1 * v57 + x2 * v56
  let v0123 := x4 * v123 + x3 * v023 + x2 * v013 + x1 * v012
  let v0124 := x4 * v124 + x3 * v024 + x2 * v014
  let v0125 := x4 * v125 + x3 * v025 + x2 * v015 + x1 * v012
  let v0126 := x4 * v126 + x3 * v026 + x2 * v016 + x2 * v012
  let v0127 := x4 * v127 + x3 * v027 + x2 * v017 + x3 * v012
  let v0134 := x4 * v134 + x3 * v034 + x1 * v014
  let v0135 := x4 * v135 + x3 * v035 + x1 * v015 + x1 * v013
  let v0136 := x4 * v136 + x3 * v036 + x1 * v016 + x2 * v013
  let v0137 := x4 * v137 + x3 * v037 + x1 * v017 + x3 * v013
  let v0145 := x4 * v145 + x3 * v045 + x1 * v014
  let v0146 := x4 * v146 + x3 * v046 + x2 * v014
  let v0147 := x4 * v147 + x3 * v047 + x3 * v014
  let v0156 := x4 * v156 + x3 * v056 + x1 * v016 + x2 * v015
  let v0157 := x4 * v157 + x3 * v057 + x1 * v017 + x3 * v015
  let v0167 := x4 * v167 + x3 * v067 + x2 * v017 + x3 * v016
  let v0234 := x4 * v234 + x2 * v034 + x1 * v024
  let v0235 := x4 * v235 + x2 * v035 + x1 * v025 + x1 * v023
  let v0236 := x4 * v236 + x2 * v036 + x1 * v026 + x2 * v023
  let v0237 := x4 * v237 + x2 * v037 + x1 * v027 + x3 * v023
  let v0245 := x4 * v245 + x2 * v045 + x1 * v024
  let v0246 := x4 * v246 + x2 * v046 + x2 * v024
  let v0247 := x4 * v247 + x2 * v047 + x3 * v024
  let v0256 := x4 * v256 + x2 * v056 + x1 * v026 + x2 * v025
  let v0257 := x4 * v257 + x2 * v057 + x1 * v027 + x3 * v025
  let v0267 := x4 * v267 + x2 * v067 + x2 * v027 + x3 * v026
  let v0345 := x4 * v345 + x1 * v045 + x1 * v034
  let v0346 := x4 * v346 + x1 * v046 + x2 * v034
  let v0347 := x4 * v347 + x1 * v047 + x3 * v034
  let v0356 := x4 * v356 + x1 * v056 + x1 * v036 + x2 * v035
  let v0357 := x4 * v357 + x1 * v057 + x1 * v037 + x3 * v035
  let v0367 := x4 * v367 + x1 * v067 + x2 * v037 + x3 * v036
  let v0456 := x4 * v456 + x1 * v046 + x2 * v045
  let v0457 := x4 * v457 + x1 * v047 + x3 * v045
  let v0467 := x4 * v467 + x2 * v047 + x3 * v046
  let v0567 := x4 * v567 + x1 * v067 + x2 * v057 + x3 * v056
  let v1234 := x3 * v234 + x2 * v134 + x1 * v124
  let v1235 := x3 * v235 + x2 * v135 + x1 * v125 + x1 * v123
  let v1236 := x3 * v236 + x2 * v136 + x1 * v126 + x2 * v123
  let v1237 := x3 * v237 + x2 * v137 + x1 * v127 + x3 * v123
  let v1245 := x3 * v245 + x2 * v145 + x1 * v124
  let v1246 := x3 * v246 + x2 * v146 + x2 * v124
  let v1247 := x3 * v247 + x2 * v147 + x3 * v124
  let v1256 := x3 * v256 + x2 * v156 + x1 * v126 + x2 * v125
  let v1257 := x3 * v257 + x2 * v157 + x1 * v127 + x3 * v125
  let v1267 := x3 * v267 + x2 * v167 + x2 * v127 + x3 * v126
  let v1345 := x3 * v345 + x1 * v145 + x1 * v134
  let v1346 := x3 * v346 + x1 * v146 + x2 * v134
  let v1347 := x3 * v347 + x1 * v147 + x3 * v134
  let v1356 := x3 * v356 + x1 * v156 + x1 * v136 + x2 * v135
  let v1357 := x3 * v357 + x1 * v157 + x1 * v137 + x3 * v135
  let v1367 := x3 * v367 + x1 * v167 + x2 * v137 + x3 * v136
  let v1456 := x3 * v456 + x1 * v146 + x2 * v145
  let v1457 := x3 * v457 + x1 * v147 + x3 * v145
  let v1467 := x3 * v467 + x2 * v147 + x3 * v146
  let v1567 := x3 * v567 + x1 * v167 + x2 * v157 + x3 * v156
  let v2345 := x2 * v345 + x1 * v245 + x1 * v234
  let v2346 := x2 * v346 + x1 * v246 + x2 * v234
  let v2347 := x2 * v347 + x1 * v247 + x3 * v234
  let v2356 := x2 * v356 + x1 * v256 + x1 * v236 + x2 * v235
  let v2357 := x2 * v357 + x1 * v257 + x1 * v237 + x3 * v235
  let v2367 := x2 * v367 + x1 * v267 + x2 * v237 + x3 * v236
  let v2456 := x2 * v456 + x1 * v246 + x2 * v245
  let v2457 := x2 * v457 + x1 * v247 + x3 * v245
  let v2467 := x2 * v467 + x2 * v247 + x3 * v246
  let v2567 := x2 * v567 + x1 * v267 + x2 * v257 + x3 * v256
  let v3456 := x1 * v456 + x1 * v346 + x2 * v345
  let v3457 := x1 * v457 + x1 * v347 + x3 * v345
  let v3467 := x1 * v467 + x2 * v347 + x3 * v346
  let v3567 := x1 * v567 + x1 * v367 + x2 * v357 + x3 * v356
  let v4567 := x1 * v467 + x2 * v457 + x3 * v456
  let v01234 := x3 * v1234 + x2 * v0234 + x1 * v0134 + x1 * v0123
  let v01235 := x3 * v1235 + x2 * v0235 + x1 * v0135 + x2 * v0123
  let v01236 := x3 * v1236 + x2 * v0236 + x1 * v0136 + x3 * v0123
  let v01237 := x3 * v1237 + x2 * v0237 + x1 * v0137 + x4 * v0123
  let v01245 := x3 * v1245 + x2 * v0245 + x1 * v0145 + x1 * v0125 + x2 * v0124
  let v01246 := x3 * v1246 + x2 * v0246 + x1 * v0146 + x1 * v0126 + x3 * v0124
  let v01247 := x3 * v1247 + x2 * v0247 + x1 * v0147 + x1 * v0127 + x4 * v0124
  let v01256 := x3 * v1256 + x2 * v0256 + x1 * v0156 + x2 * v0126 + x3 * v0125
  let v01257 := x3 * v1257 + x2 * v0257 + x1 * v0157 + x2 * v0127 + x4 * v0125
  let v01267 := x3 * v1267 + x2 * v0267 + x1 * v0167 + x3 * v0127 + x4 * v0126
  let v01345 := x3 * v1345 + x2 * v0345 + x1 * v0135 + x2 * v0134
  let v01346 := x3 * v1346 + x2 * v0346 + x1 * v0136 + x3 * v0134
  let v01347 := x3 * v1347 + x2 * v0347 + x1 * v0137 + x4 * v0134
  let v01356 := x3 * v1356 + x2 * v0356 + x2 * v0136 + x3 * v0135
  let v01357 := x3 * v1357 + x2 * v0357 + x2 * v0137 + x4 * v0135
  let v01367 := x3 * v1367 + x2 * v0367 + x3 * v0137 + x4 * v0136
  let v01456 := x3 * v1456 + x2 * v0456 + x1 * v0156 + x2 * v0146 + x3 * v0145
  let v01457 := x3 * v1457 + x2 * v0457 + x1 * v0157 + x2 * v0147 + x4 * v0145
  let v01467 := x3 * v1467 + x2 * v0467 + x1 * v0167 + x3 * v0147 + x4 * v0146
  let v01567 := x3 * v1567 + x2 * v0567 + x2 * v0167 + x3 * v0157 + x4 * v0156
  let v02345 := x3 * v2345 + x1 * v0345 + x1 * v0235 + x2 * v0234
  let v02346 := x3 * v2346 + x1 * v0346 + x1 * v0236 + x3 * v0234
  let v02347 := x3 * v2347 + x1 * v0347 + x1 * v0237 + x4 * v0234
  let v02356 := x3 * v2356 + x1 * v0356 + x2 * v0236 + x3 * v0235
  let v02357 := x3 * v2357 + x1 * v0357 + x2 * v0237 + x4 * v0235
  let v02367 := x3 * v2367 + x1 * v0367 + x3 * v0237 + x4 * v0236
  let v02456 := x3 * v2456 + x1 * v0456 + x1 * v0256 + x2 * v0246 + x3 * v0245
  let v02457 := x3 * v2457 + x1 * v0457 + x1 * v0257 + x2 * v0247 + x4 * v0245
  let v02467 := x3 * v2467 + x1 * v0467 + x1 * v0267 + x3 * v0247 + x4 * v0246
  let v02567 := x3 * v2567 + x1 * v0567 + x2 * v0267 + x3 * v0257 + x4 * v0256
  let v03456 := x3 * v3456 + x1 * v0356 + x2 * v0346 + x3 * v0345
  let v03457 := x3 * v3457 + x1 * v0357 + x2 * v0347 + x4 * v0345
  let v03467 := x3 * v3467 + x1 * v0367 + x3 * v0347 + x4 * v0346
  let v03567 := x3 * v3567 + x2 * v0367 + x3 * v0357 + x4 * v0356
  let v04567 := x3 * v4567 + x1 * v0567 + x2 * v0467 + x3 * v0457 + x4 * v0456
  let v12345 := x2 * v2345 + x1 * v1345 + x1 * v1235 + x2 * v1234
  let v12346 := x2 * v2346 + x1 * v1346 + x1 * v1236 + x3 * v1234
  let v12347 := x2 * v2347 + x1 * v1347 + x1 * v1237 + x4 * v1234
  let v12356 := x2 * v2356 + x1 * v1356 + x2 * v1236 + x3 * v1235
  let v12357 := x2 * v2357 + x1 * v1357 + x2 * v1237 + x4 * v1235
  let v12367 := x2 * v2367 + x1 * v1367 + x3 * v1237 + x4 * v1236
  let v12456 := x2 * v2456 + x1 * v1456 + x1 * v1256 + x2 * v1246 + x3 * v1245
  let v12457 := x2 * v2457 + x1 * v1457 + x1 * v1257 + x2 * v1247 + x4 * v1245
  let v12467 := x2 * v2467 + x1 * v1467 + x1 * v1267 + x3 * v1247 + x4 * v1246
  let v12567 := x2 * v2567 + x1 * v1567 + x2 * v1267 + x3 * v1257 + x4 * v1256
  let v13456 := x2 * v3456 + x1 * v1356 + x2 * v1346 + x3 * v1345
  let v13457 := x2 * v3457 + x1 * v1357 + x2 * v1347 + x4 * v1345
  let v13467 := x2 * v3467 + x1 * v1367 + x3 * v1347 + x4 * v1346
  let v13567 := x2 * v3567 + x2 * v1367 + x3 * v1357 + x4 * v1356
  let v14567 := x2 * v4567 + x1 * v1567 + x2 * v1467 + x3 * v1457 + x4 * v1456
  let v23456 := x1 * v3456 + x1 * v2356 + x2 * v2346 + x3 * v2345
  let v23457 := x1 * v3457 + x1 * v2357 + x2 * v2347 + x4 * v2345
  let v23467 := x1 * v3467 + x1 * v2367 + x3 * v2347 + x4 * v2346
  let v23567 := x1 * v3567 + x2 * v2367 + x3 * v2357 + x4 * v2356
  let v24567 := x1 * v4567 + x1 * v2567 + x2 * v2467 + x3 * v2457 + x4 * v2456
  let v34567 := x1 * v3567 + x2 * v3467 + x3 * v3457 + x4 * v3456
  let v012345 := x2 * v12345 + x1 * v02345 + x1 * v01245 + x2 * v01235 + x3 * v01234
  let v012346 := x2 * v12346 + x1 * v02346 + x1 * v01246 + x2 * v01236 + x4 * v01234
  let v012347 := x2 * v12347 + x1 * v02347 + x1 * v01247 + x2 * v01237 + x5 * v01234
  let v012356 := x2 * v12356 + x1 * v02356 + x1 * v01256 + x3 * v01236 + x4 * v01235
  let v012357 := x2 * v12357 + x1 * v02357 + x1 * v01257 + x3 * v01237 + x5 * v01235
  let v012367 := x2 * v12367 + x1 * v02367 + x1 * v01267 + x4 * v01237 + x5 * v01236
  let v012456 := x2 * v12456 + x1 * v02456 + x2 * v01256 + x3 * v01246 + x4 * v01245
  let v012457 := x2 * v12457 + x1 * v02457 + x2 * v01257 + x3 * v01247 + x5 * v01245
  let v012467 := x2 * v12467 + x1 * v02467 + x2 * v01267 + x4 * v01247 + x5 * v01246
  let v012567 := x2 * v12567 + x1 * v02567 + x3 * v01267 + x4 * v01257 + x5 * v01256
  let v013456 := x2 * v13456 + x1 * v03456 + x1 * v01456 + x2 * v01356 + x3 * v01346 + x4 * v01345
  let v013457 := x2 * v13457 + x1 * v03457 + x1 * v01457 + x2 * v01357 + x3 * v01347 + x5 * v01345
  let v013467 := x2 * v13467 + x1 * v03467 + x1 * v01467 + x2 * v01367 + x4 * v01347 + x5 * v01346
  let v013567 := x2 * v13567 + x1 * v03567 + x1 * v01567 + x3 * v01367 + x4 * v01357 + x5 * v01356
  let v014567 := x2 * v14567 + x1 * v04567 + x2 * v01567 + x3 * v01467 + x4 * v01457 + x5 * v01456
  let v023456 := x2 * v23456 + x1 * v02456 + x2 * v02356 + x3 * v02346 + x4 * v02345
  let v023457 := x2 * v23457 + x1 * v02457 + x2 * v02357 + x3 * v02347 + x5 * v02345
  let v023467 := x2 * v23467 + x1 * v02467 + x2 * v02367 + x4 * v02347 + x5 * v02346
  let v023567 := x2 * v23567 + x1 * v02567 + x3 * v02367 + x4 * v02357 + x5 * v02356
  let v024567 := x2 * v24567 + x2 * v02567 + x3 * v02467 + x4 * v02457 + x5 * v02456
  let v034567 := x2 * v34567 + x1 * v04567 + x2 * v03567 + x3 * v03467 + x4 * v03457 + x5 * v03456
  let v123456 := x1 * v23456 + x1 * v12456 + x2 * v12356 + x3 * v12346 + x4 * v12345
  let v123457 := x1 * v23457 + x1 * v12457 + x2 * v12357 + x3 * v12347 + x5 * v12345
  let v123467 := x1 * v23467 + x1 * v12467 + x2 * v12367 + x4 * v12347 + x5 * v12346
  let v123567 := x1 * v23567 + x1 * v12567 + x3 * v12367 + x4 * v12357 + x5 * v12356
  let v124567 := x1 * v24567 + x2 * v12567 + x3 * v12467 + x4 * v12457 + x5 * v12456
  let v134567 := x1 * v34567 + x1 * v14567 + x2 * v13567 + x3 * v13467 + x4 * v13457 + x5 * v13456
  let v234567 := x1 * v24567 + x2 * v23567 + x3 * v23467 + x4 * v23457 + x5 * v23456
  let v0123456 := x1 * v123456 + x1 * v013456 + x2 * v012456 + x3 * v012356 + x4 * v012346 + x5 * v012345
  let v0123457 := x1 * v123457 + x1 * v013457 + x2 * v012457 + x3 * v012357 + x4 * v012347 + x6 * v012345
  let v0123467 := x1 * v123467 + x1 * v013467 + x2 * v012467 + x3 * v012367 + x5 * v012347 + x6 * v012346
  let v0123567 := x1 * v123567 + x1 * v013567 + x2 * v012567 + x4 * v012367 + x5 * v012357 + x6 * v012356
  let v0124567 := x1 * v124567 + x1 * v014567 + x3 * v012567 + x4 * v012467 + x5 * v012457 + x6 * v012456
  let v0134567 := x1 * v134567 + x2 * v014567 + x3 * v013567 + x4 * v013467 + x5 * v013457 + x6 * v013456
  let v0234567 := x1 * v234567 + x1 * v034567 + x2 * v024567 + x3 * v023567 + x4 * v023467 + x5 * v023457 + x6 * v023456
  x1 * v0234567 + x2 * v0134567 + x3 * v0124567 + x4 * v0123567 + x5 * v0123467 + x6 * v0123457 + x7 * v0123456

set_option maxHeartbeats 4000000 in
private theorem formula7 (x1 x2 x3 x4 x5 x6 x7 : ℕ) :
    (Matrix.of ![![0, x1, x2, x3, x4, x5, x6, x7], ![x1, 0, x1, x2, x3, x4, x5, x6], ![x2, x1, 0, x1, x2, x3, x4, x5], ![x3, x2, x1, 0, x1, x2, x3, x4], ![x4, x3, x2, x1, 0, x1, x2, x3], ![x5, x4, x3, x2, x1, 0, x1, x2], ![x6, x5, x4, x3, x2, x1, 0, x1], ![x7, x6, x5, x4, x3, x2, x1, 0]]).permanent =
      cost7 x1 x2 x3 x4 x5 x6 x7 := by
  have h : (id : Fin 8 → Fin 8) = ![(0 : Fin 8), (0 : Fin 7).succ, (0 : Fin 6).succ.succ, (0 : Fin 5).succ.succ.succ, (0 : Fin 4).succ.succ.succ.succ, (0 : Fin 3).succ.succ.succ.succ.succ, (0 : Fin 2).succ.succ.succ.succ.succ.succ, (0 : Fin 1).succ.succ.succ.succ.succ.succ.succ] := by funext j; fin_cases j <;> rfl
  rw [start, h]
  unfold cost7
  simp only [expand8, expand7, expand6, expand5, expand4, expand3, expand2, expand1, of_apply, cons_val_zero, cons_val_succ, zero_mul, zero_add, add_zero]

set_option maxHeartbeats 4000000 in
private theorem link7 (σ : Perm (Fin 7)) :
    (toeplitz 7 σ).permanent = cost7 (![2, 3, 5, 7, 11, 13, 17] (σ 0)) (![2, 3, 5, 7, 11, 13, 17] (σ 1)) (![2, 3, 5, 7, 11, 13, 17] (σ 2)) (![2, 3, 5, 7, 11, 13, 17] (σ 3)) (![2, 3, 5, 7, 11, 13, 17] (σ 4)) (![2, 3, 5, 7, 11, 13, 17] (σ 5)) (![2, 3, 5, 7, 11, 13, 17] (σ 6)) := by
  have h : ![2, 3, 5, 7, 11, 13, 17] = (fun i : Fin 7 => Nat.nth Nat.Prime i.val) := by
    funext i
    fin_cases i
    · exact (Nat.nth_count (p := Nat.Prime) (n := 2) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 3) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 5) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 7) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 11) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 13) (by decide)).symm
    · exact (Nat.nth_count (p := Nat.Prime) (n := 17) (by decide)).symm
  rw [h, ← formula7]
  apply congrArg Matrix.permanent
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

-- Each of the seven first bands leaves exactly 6! possible orders.
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem batch0 :
    test6 ((fun x1 x2 x3 x4 x5 x6 x7 => Nat.ble 9196890092 (cost7 x1 x2 x3 x4 x5 x6 x7)) 2) 3 5 7 11 13 17 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem batch1 :
    test6 ((fun x1 x2 x3 x4 x5 x6 x7 => Nat.ble 9196890092 (cost7 x1 x2 x3 x4 x5 x6 x7)) 3) 2 5 7 11 13 17 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem batch2 :
    test6 ((fun x1 x2 x3 x4 x5 x6 x7 => Nat.ble 9196890092 (cost7 x1 x2 x3 x4 x5 x6 x7)) 5) 3 2 7 11 13 17 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem batch3 :
    test6 ((fun x1 x2 x3 x4 x5 x6 x7 => Nat.ble 9196890092 (cost7 x1 x2 x3 x4 x5 x6 x7)) 7) 3 5 2 11 13 17 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem batch4 :
    test6 ((fun x1 x2 x3 x4 x5 x6 x7 => Nat.ble 9196890092 (cost7 x1 x2 x3 x4 x5 x6 x7)) 11) 3 5 7 2 13 17 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem batch5 :
    test6 ((fun x1 x2 x3 x4 x5 x6 x7 => Nat.ble 9196890092 (cost7 x1 x2 x3 x4 x5 x6 x7)) 13) 3 5 7 11 2 17 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem batch6 :
    test6 ((fun x1 x2 x3 x4 x5 x6 x7 => Nat.ble 9196890092 (cost7 x1 x2 x3 x4 x5 x6 x7)) 17) 3 5 7 11 13 2 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem verify7 : test7 (fun x1 x2 x3 x4 x5 x6 x7 => Nat.ble 9196890092 (cost7 x1 x2 x3 x4 x5 x6 x7)) 2 3 5 7 11 13 17 = true := by
  simp only [test7, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨batch0, batch1⟩, batch2⟩, batch3⟩, batch4⟩, batch5⟩, batch6⟩

set_option maxHeartbeats 4000000 in
private theorem bound7 (σ : Perm (Fin 7)) :
    (toeplitz 7 (Equiv.refl _)).permanent ≤ (toeplitz 7 σ).permanent := by
  have h := sound7 (fun x1 x2 x3 x4 x5 x6 x7 => Nat.ble 9196890092 (cost7 x1 x2 x3 x4 x5 x6 x7)) 2 3 5 7 11 13 17 verify7 σ
  rw [link7, link7]
  have he : cost7 2 3 5 7 11 13 17 = 9196890092 := by decide +kernel
  change cost7 2 3 5 7 11 13 17 ≤ _
  rw [he]
  exact Nat.le_of_ble_eq_true h

end FiniteBands

open FiniteBands

theorem OMA.solution : OMA.R_oeis_a374068_R1_H2_R1_H2_R1.H2 := by
  intro n σ hn
  interval_cases n
  · exact le_of_eq (congrArg (fun τ => (toeplitz 0 τ).permanent) (Subsingleton.elim _ _))
  · exact bound1 σ
  · exact bound2 σ
  · exact bound3 σ
  · exact bound4 σ
  · exact bound5 σ
  · exact bound6 σ
  · exact bound7 σ
