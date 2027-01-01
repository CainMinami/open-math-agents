import OMAStatements.S_mo_353129_c2

open Matrix OMA.S_mo_353129_c2

namespace SquareProof
variable {n : ℕ}

private theorem expandVec (x : Vec n) : (∑ j, x j • unitVec j) = x := by
  funext i
  simp [Finset.sum_apply, unitVec, Pi.single_apply]

private theorem correct (rs : List (Vec n →ₗ[ℂ] ℂ)) :
    (∀ x, ∀ r ∈ rs, r (project rs x) = 0) ∧
    (∀ x, (∀ r ∈ rs, r x = 0) → project rs x = x) := by
  classical
  induction rs with
  | nil => simp [project]
  | cons r rs ih =>
    let P := project rs
    change (∀ x, ∀ s ∈ r :: rs, s (impose P r x) = 0) ∧
      (∀ x, (∀ s ∈ r :: rs, s x = 0) → impose P r x = x)
    unfold impose
    split
    · rename_i h
      let v := P (unitVec h.choose)
      have hv : r v ≠ 0 := h.choose_spec
      constructor
      · intro x s hs
        change s (P x - r (P x) • ((r v)⁻¹ • v)) = 0
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rcases List.mem_cons.mp hs with rfl | hs
        · simp [hv]
        · have h₁ : s (P x) = 0 := ih.1 x s hs
          have h₂ : s v = 0 := ih.1 _ s hs
          simp [h₁, h₂]
      · intro x hx
        have hP : P x = x := ih.2 x fun s hs => hx s (List.mem_cons_of_mem _ hs)
        change P x - r (P x) • ((r v)⁻¹ • v) = x
        rw [hP, hx r (by simp), zero_smul, sub_zero]
    · rename_i h
      push Not at h
      constructor
      · intro x s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · rw [← expandVec x, map_sum, map_sum]
          exact Finset.sum_eq_zero fun j _ => by simp [map_smul, h j]
        · exact ih.1 x s hs
      · exact fun x hx => ih.2 x fun s hs => hx s (List.mem_cons_of_mem _ hs)

private theorem generate (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (x : Vec n) :
    let R := A.mulVecLin - z • (LinearMap.id : Module.End ℂ (Vec n))
    let rs := List.ofFn fun i : Fin n => (LinearMap.proj i).comp R
    A *ᵥ x = z • x ↔ ∃ a : Vec n, x = ∑ j, a j • project rs (unitVec j) := by
  intro R rs
  have expansion (a : Vec n) : (∑ j, a j • project rs (unitVec j)) = project rs a := by
    simpa only [map_sum, map_smul] using congrArg (project rs) (expandVec a)
  have eqn (a : Vec n) : A *ᵥ a = z • a ↔ R a = 0 := sub_eq_zero.symm
  rw [eqn]
  constructor
  · intro h
    refine ⟨x, ?_⟩
    rw [expansion]
    apply Eq.symm
    apply (correct rs).2
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    simp [h]
  · rintro ⟨a, rfl⟩
    rw [expansion]
    funext i
    exact (correct rs).1 a ((LinearMap.proj i).comp R) (List.mem_ofFn.mpr ⟨i, rfl⟩)

private theorem rows (X U V : Mat n) (d : Fin n → ℝ)
    (hv : Vᵀ * V = 1) (hx : X = U * diagonal d * Vᵀ) (i : Fin n) :
    ∑ j, X i j ^ 2 = energy U d i := by
  let B := U * diagonal d
  have h : X * Xᵀ = B * Bᵀ := by
    rw [hx, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ V, hv, Matrix.one_mul]
  have e := congrArg (fun M : Mat n => M i i) h
  change (X * Xᵀ) i i = (B * Bᵀ) i i at e
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  simpa only [transpose_apply, B, mul_diagonal, energy, sq] using e

private theorem flat (W : Mat n) (hw : Wᵀ * W = 1) (c : ℝ) (i : Fin n) :
    energy W (fun _ => c) i = c ^ 2 := by
  have h : W * Wᵀ = 1 := mul_eq_one_comm.mp hw
  have hh : ∑ j, W i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrArg (fun M : Mat n => M i i) h
  simp only [energy, mul_pow, ← Finset.sum_mul, hh, one_mul]


private theorem support (X : Mat n) (b : ℝ) (x : Fin n → ℝ)
    (hr : ∀ i, ∑ j, X i j ^ 2 = b) (hc : ∀ j, ∑ i, X i j ^ 2 = b) :
    (∀ i, ∑ j, X i j ^ 2 * x j = b * x i) ↔
      ∀ i j, X i j ≠ 0 → x i = x j := by
  constructor
  · intro he
    have h : ∑ i, ∑ j, X i j ^ 2 * (x i - x j) ^ 2 = 0 := by
      calc
        _ = ∑ i, (x i ^ 2 * (∑ j, X i j ^ 2) -
            2 * x i * (∑ j, X i j ^ 2 * x j) + ∑ j, X i j ^ 2 * x j ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => X i j ^ 2 * x j ^ 2),
            ← Finset.sum_add_distrib]
          apply Finset.sum_eq_zero
          intro i _
          rw [← Finset.sum_mul, hr, hc, he]
          ring
    intro i j hij
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp h i
        (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hi j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left (pow_ne_zero _ hij)))
  · intro h i
    rw [← hr i, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : X i j = 0
    · simp [hij]
    · rw [h i j hij]

end SquareProof

open SquareProof

theorem OMA.solution : type_of% @OMA.S_mo_353129_c2.main := by
  intro n _ X U V d hu hv _hd hx
  have hr := rows X U V d hv hx
  have ht : Xᵀ = V * diagonal d * Uᵀ := by
    rw [hx, transpose_mul, transpose_transpose, transpose_mul, diagonal_transpose,
      Matrix.mul_assoc]
  have hc : ∀ j, ∑ i, X i j ^ 2 = energy V d j := rows Xᵀ V U d hu ht
  constructor
  · intro g z x
    have hA : entrywise X g = (fun i l => (↑(g (∑ k, U i k * d k * V l k)) : ℂ)) := by
      ext i j : 1
      change (↑(g (X i j)) : ℂ) = _
      rw [hx, Matrix.mul_apply]
      simp only [mul_diagonal, transpose_apply]
    rw [hA]
    exact and_congr_right fun _ => generate _ z x
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro z
      simp only [funext_iff, mulVec_apply, dotProduct, row_apply, entrywise, Pi.one_apply,
        Pi.smul_apply, smul_eq_mul, mul_one, ← Complex.ofReal_sum, hr]
    · intro z x h
      have e := congrArg (fun v : Vec n => ∑ i, v i) h
      simp only [mulVec_apply, dotProduct, row_apply, entrywise, Pi.smul_apply, smul_eq_mul] at e
      rw [Finset.sum_comm] at e
      simp only [← Finset.sum_mul, ← Complex.ofReal_sum, hc] at e
      simp only [sub_mul, Finset.sum_sub_distrib, e, sub_self]
    · intro c hd x
      have hd' : d = fun _ => c := funext hd
      rw [hd'] at hr hc
      have r (i : Fin n) := (hr i).trans (flat U hu c i)
      have s (j : Fin n) := (hc j).trans (flat V hv c j)
      simp only [funext_iff, mulVec_apply, dotProduct, row_apply, entrywise, Pi.smul_apply,
        smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_inj]
      exact support X (c ^ 2) x r s
