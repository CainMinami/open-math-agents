import OMAStatements.S_mo_266728_c2

open Matrix OMA.S_mo_266728_c2
namespace CompletionProof
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

lemma basisCol (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    A *ᵥ e i = A.col i := by
  simp [e]

lemma total (x : Fin n → ℝ) (h : ∀ j, x j ≠ 0 → ∑ i, A i j = 1) :
    ∑ i, (A *ᵥ x) i = ∑ i, x i := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  by_cases hj : x j = 0
  · simp [hj]
  rw [h j hj, one_mul]

lemma hull (A : Matrix (Fin n) (Fin n) ℝ) :
    convexHull ℝ (Set.range A.col) = A.mulVecLin '' stdSimplex ℝ (Fin n) := by
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull,
    ← Set.range_comp]
  have he : A.mulVecLin ∘ (fun i : Fin n => Pi.single i 1) = A.col :=
    funext (basisCol A)
  rw [he]

lemma esum (i : Fin n) : ∑ j, e i j = 1 := by simp [e, Pi.single_apply]

lemma forward (h : Config A) (k : Fin n) : Completion A k := by
  have pre (j : Fin n) : ∃ x ∈ stdSimplex ℝ (Fin n), A *ᵥ x = e j := by
    have hj : e j ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun i => ?_, esum j⟩
      simp [e, Pi.single_apply]
      split <;> norm_num
    rw [← h.2, hull] at hj
    exact hj.1
  choose d hd ad using pre
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => d j i
  have ha : A * D = 1 := by
    ext i j
    change (A *ᵥ d j) i = _
    rw [ad]
    simp [e, Pi.single_apply, Matrix.one_apply]
  have da (j : Fin n) : D *ᵥ A.col j = e j := by
    rw [← basisCol, mulVec_mulVec, mul_eq_one_comm.mp ha, one_mulVec]
  have sums (j : Fin n) : ∑ i, A i j = 1 := by
    have hs := total (A := D) (A.col j) (fun i _ => (hd i).2)
    rw [da, esum] at hs
    exact hs.symm
  have pos : ∃ p, 0 < d p k := by
    by_contra! hn
    have hz (p : Fin n) : D k p = 0 := le_antisymm (hn p) ((hd p).1 k)
    have he := congrFun (da k) k
    simp [mulVec, dotProduct, hz, e] at he
  obtain ⟨p, hp⟩ := pos
  let w := fun j => d j k / d p k
  let u := d p - d p k • e k
  let C : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (d j - w j • d p) i
  have uk : u k = 0 := by simp [u, e]
  have ui (i : Fin n) (hi : i ≠ k) : u i = d p i := by
    simp [u, e, hi]
  have us : ∑ i, u i = 1 - d p k := by
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, esum, mul_one]
    rw [(hd p).2]
  have au : A *ᵥ u = e p - d p k • A.col k := by
    unfold u
    rw [mulVec_sub, mulVec_smul, basisCol, ad]
  have ck (j : Fin n) : C k j = 0 := by
    change d j k - d j k / d p k * d p k = 0
    rw [div_mul_cancel₀ _ hp.ne', sub_self]
  refine ⟨fun i _ => ⟨h.1 i, sums i⟩, p, C, w, u, ?_, uk, ?_, by linarith, ?_, ?_, ?_⟩
  · intro j
    refine ⟨ck j, div_nonneg ((hd j).1 k) hp.le, ?_⟩
    change A *ᵥ (d j - w j • d p) + _ = _
    rw [mulVec_sub, mulVec_smul, ad, ad, sub_add_cancel]
  · intro i
    by_cases hi : i = k
    · rw [hi, uk]
    rw [ui i hi]
    exact (hd p).1 i
  · rw [au]
    change e p k - d p k * A k k = _
    rw [h.1, mul_zero, sub_zero]
  · intro i j
    by_cases hi : i = k
    · simp [hi, ck, uk]
    rw [ui i hi]
    change -(d j i - w j * d p i) ≤ _
    linarith [(hd j).1 i]
  · rw [us, sub_sub_cancel, au, sub_sub_cancel, inv_smul_smul₀ hp.ne']

lemma backward (h : ∀ _ : Fin n, ∃ k, Completion A k) : Config A := by
  have diag (k : Fin n) : A k k = 0 := by
    obtain ⟨l, hl⟩ := h k
    by_cases eq : k = l
    · subst l
      obtain ⟨_, p, C, w, u, _, _, _, _, hk, _, form⟩ := hl
      change A.col k k = 0
      rw [form, Pi.smul_apply, Pi.sub_apply, hk, sub_self, smul_zero]
    exact (hl.1 k eq).1
  have sums (k : Fin n) : ∑ i, A i k = 1 := by
    obtain ⟨l, hl⟩ := h k
    by_cases eq : k = l
    case neg => exact (hl.1 k eq).2
    subst l
    obtain ⟨hf, p, C, w, u, _, uk, _, hu, _, _, form⟩ := hl
    have ht := total (A := A) u (fun i hi => (hf i (by rintro rfl; exact hi uk)).2)
    change ∑ i, A.col k i = 1
    rw [form]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, esum, ht, inv_mul_cancel₀ (sub_pos.mpr hu).ne']
  refine ⟨diag, Set.Subset.antisymm ?_ ?_⟩
  · rw [hull]
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨hy, (total (A := A) x (fun i _ => sums i)).trans hx.2⟩
  intro x hx
  refine ⟨?_, hx.1⟩
  suffices hs : stdSimplex ℝ (Fin n) ⊆ convexHull ℝ (Set.range A.col) from hs hx
  rw [← convexHull_rangle_single_eq_stdSimplex]
  apply convexHull_min _ (convex_convexHull _ _)
  rintro _ ⟨j, rfl⟩
  obtain ⟨l, _, p, C, w, u, hc, uk, un, hu, _, bounds, form⟩ := h j
  let t := 1 - ∑ i, u i
  have ht : 0 < t := sub_pos.mpr hu
  have aux : A *ᵥ (u + t • e l) = e p := by
    rw [mulVec_add, mulVec_smul, basisCol, form, smul_inv_smul₀ ht.ne',
      add_sub_cancel]
  let y := C.col j + w j • (u + t • e l)
  have ay : A *ᵥ y = e j := by
    unfold y
    rw [mulVec_add, mulVec_smul, aux]
    exact (hc j).2.2
  rw [hull]
  refine ⟨y, ⟨?_, ?_⟩, ay⟩
  · intro i
    change 0 ≤ C i j + w j * (u i + t * e l i)
    have he : 0 ≤ e l i := by
      simp [e, Pi.single_apply]
      split <;> norm_num
    rw [add_comm]
    exact neg_le_iff_add_nonneg.mp ((bounds i j).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg ht.le he)) (hc j).2.1))
  · rw [← total (A := A) y (fun i _ => sums i), ay, esum]

end CompletionProof

theorem OMA.solution : type_of% @OMA.S_mo_266728_c2.main := by
  intro n A
  constructor
  · intro hn
    subst n
    exact CompletionProof.backward (fun i => Fin.elim0 i)
  · intro k
    exact ⟨fun h => CompletionProof.forward h k,
      fun h => CompletionProof.backward (fun _ => ⟨k, h⟩)⟩
