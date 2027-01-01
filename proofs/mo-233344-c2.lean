import OMAStatements.S_mo_233344_c2

open Matrix OMA.S_mo_233344_c2

namespace TraceCache
variable {n : ℕ}

private lemma action (A B : Mat n) (i : Fin n) (x : Vec n) :
    let w := A i - A *ᵥ (B *ᵥ A i)
    (extend A B i).val *ᵥ x =
      B *ᵥ x + ((w ⬝ᵥ (x - A *ᵥ (B *ᵥ x))) / (w ⬝ᵥ w)) •
        (Pi.single i 1 - B *ᵥ A i) := by
  simp only [extend, mv, diff, rankAdd, innerWork, add_mulVec, vecMulVec_mulVec,
    mulVec_transpose, sub_dotProduct, dotProduct_sub, dotProduct_mulVec]
  ext j
  simp [div_eq_mul_inv]
  ring

private lemma row_eq (A : Mat n) (hs : Aᵀ = A) (i : Fin n) :
    A i = A *ᵥ Pi.single i 1 := by
  rw [mulVec_single_one]
  exact congrArg (fun X : Mat n => X i) hs.symm

private lemma invariant (A : Mat n) (hs : Aᵀ = A) (hd : A.det ≠ 0)
    (l : List (Fin n)) (hl : l.Nodup) :
    (∀ j ∈ l, (build A l).val *ᵥ A j = Pi.single j 1) ∧
    (∀ j ∉ l, ∀ x : Vec n, ((build A l).val *ᵥ x) j = 0) := by
  induction l with
  | nil => simp [build]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨doneCols, unused⟩ := ih hl
    let B := (build A l).val
    have hp : (A i - A *ᵥ (B *ᵥ A i)) ⬝ᵥ (A i - A *ᵥ (B *ᵥ A i)) ≠ 0 := by
      intro hz
      have he := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)
      have eq := mulVec_injective_of_det_ne_zero hd ((row_eq A hs i).symm.trans he)
      have h := congrFun eq i
      rw [show (B *ᵥ A i) i = 0 from unused i hi _] at h
      simp at h
    change (∀ j ∈ i :: l, (extend A B i).val *ᵥ A j = Pi.single j 1) ∧
      (∀ j ∉ i :: l, ∀ x : Vec n, ((extend A B i).val *ᵥ x) j = 0)
    constructor
    · intro j hj
      rw [action]
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [div_self hp, one_smul, add_sub_cancel]
      · have h : B *ᵥ A j = Pi.single j 1 := doneCols j hj
        rw [h, ← row_eq A hs j, sub_self, dotProduct_zero, zero_div, zero_smul, add_zero]
    · intro j hj x
      simp only [List.mem_cons, not_or] at hj
      have h : ∀ y, (B *ᵥ y) j = 0 := unused j hj.2
      simp only [action, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h, Pi.single_eq_of_ne hj.1]
      simp

private lemma init_val (M : Mat n) (d : Vec n) (hs : Mᵀ = M)
    (hd : (M + diagonal d).det ≠ 0) :
    (startCache M d).val = (M + diagonal d)⁻¹ := by
  let A := M + diagonal d
  have hA : Aᵀ = A := by simp [A, hs]
  apply Eq.symm
  apply inv_eq_left_inv
  ext i j
  have h := (invariant A hA hd Finset.univ.toList (Finset.nodup_toList _)).1 j (by simp)
  rw [row_eq A hA j, mulVec_mulVec, mulVec_single_one] at h
  simpa [startCache, A, Matrix.col, Pi.single_apply, Matrix.one_apply, eq_comm] using congrFun h i

private lemma build_cost (A : Mat n) (l : List (Fin n)) :
    (build A l).cost = l.length * (10*n^2 + 6*n + 1) := by
  induction l with
  | nil => simp [build]
  | cons i l ih =>
    simp [build, ih, extend, mv, innerWork, diff, rankAdd]
    ring

private lemma query (M : Mat n) (d : Vec n) (hd : (M + diagonal d).det ≠ 0) :
    (readTrace (M + diagonal d)⁻¹ d).val = (M * (M + diagonal d)⁻¹).trace := by
  have h := mul_nonsing_inv (M + diagonal d) (isUnit_iff_ne_zero.mpr hd)
  rw [add_mul] at h
  rw [eq_sub_of_add_eq h, trace_sub, trace_one]
  simp [readTrace, innerWork, dotProduct, trace, diagonal_mul]

private lemma refresh_val (A : Mat n) (hs : Aᵀ = A) (hd : A.det ≠ 0)
    (i : Fin n) (δ : ℝ) (hn : (A + diagonal (Pi.single i δ)).det ≠ 0) :
    (refresh A⁻¹ i δ).val = (A + diagonal (Pi.single i δ))⁻¹ := by
  let B := A⁻¹
  let N := A + diagonal (Pi.single i δ)
  have hab : A * B = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hd)
  have hb : Bᵀ = B := by rw [show B = A⁻¹ from rfl, transpose_nonsing_inv, hs]
  have hnb : N * B = 1 + diagonal (Pi.single i δ) * B := by
    unfold N
    rw [add_mul, hab]
  have hc : N *ᵥ B.col i = (1 + δ * B i i) • (Pi.single i 1 : Vec n) := by
    rw [← mulVec_single_one, mulVec_mulVec, hnb, mulVec_single_one]
    ext j
    by_cases hj : j = i
    · subst j
      simp [Matrix.col, diagonal_mul]
    · simp [Matrix.col, diagonal_mul, hj, Pi.single_eq_of_ne, one_apply]
  have hp : 1 + δ * B i i ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    have he : B.col i = 0 := mulVec_injective_of_det_ne_zero hn (hc.trans (mulVec_zero N).symm)
    have h : A *ᵥ B.col i = Pi.single i 1 := by
      rw [← mulVec_single_one, mulVec_mulVec, hab, one_mulVec]
    rw [he, mulVec_zero] at h
    simpa using congrFun h i
  apply Eq.symm
  apply inv_eq_right_inv
  change N * (B + vecMulVec (((0 - δ) / (1 + δ * B i i)) • B.col i) (B.col i)) = 1
  rw [mul_add, hnb, mul_vecMulVec, mulVec_smul, hc, smul_smul, div_mul_cancel₀ _ hp]
  ext j k
  have he : B k i = B i k := congrArg (fun X : Mat n => X i k) hb
  by_cases hj : j = i
  · subst j
    simp [diagonal_mul, vecMulVec_apply, Matrix.col, he]
  · simp [diagonal_mul, vecMulVec_apply, Matrix.col, Pi.single_eq_of_ne hj]

end TraceCache

open TraceCache in
theorem OMA.solution : type_of% @OMA.S_mo_233344_c2.main := by
  intro n M d hs hd
  dsimp only
  rw [init_val M d hs hd]
  refine ⟨rfl, ?_, query M d hd, ?_, ?_⟩
  · simp [startCache, build_cost]
    exact le_of_eq (by ring)
  · simp [readTrace, innerWork, Nat.mul_comm]
  · intro i δ hn
    have he : M + diagonal (d + Pi.single i δ) =
        M + diagonal d + diagonal (Pi.single i δ) := by
      rw [add_assoc, diagonal_add]
      rfl
    have hu := refresh_val (M + diagonal d) (by simp [hs]) hd i δ (he ▸ hn)
    rw [← he] at hu
    refine ⟨hu, ?_, ?_⟩
    · rw [hu]
      exact query _ _ hn
    · simp [refresh, rankAdd, readTrace, innerWork]
      exact le_of_eq (by ring)
