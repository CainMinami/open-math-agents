import OMAStatements.S_mo_301329_c2

open Matrix OMA.S_mo_301329_c2

theorem OMA.solution : type_of% @OMA.S_mo_301329_c2.main := by
  intro n A t hn hr hc hs hd hdet M
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have left := M.nonsing_inv_mul hu
  have right := M.mul_nonsing_inv hu
  choose f hf using hs 0
  have inj : Function.Injective f := by
    intro i j hij
    have hcol : M.col i = M.col j := by
      funext r
      change (A r i : ℝ) = A r j
      rw [hf i, hf j, hij]
    have h := congrArg (fun v => M⁻¹ *ᵥ v) hcol
    change (M⁻¹ * M).col i = (M⁻¹ * M).col j at h
    rw [left] at h
    by_contra ne
    simpa [Matrix.col, Matrix.one_apply, ne] using congrFun h i
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have shift (j r) : M r j = M (r + e j) 0 := by
    exact congrArg Int.cast (hf j r)
  have lookup (j s) : e j = s ↔ A 0 j = A s 0 := by
    rw [hf j, zero_add]
    exact (hd 0).eq_iff.symm
  have dual (s j) : (∑ r, normal M (r+s) * M r j) =
      if e j = s then 1 else 0 := by
    obtain ⟨k, hk⟩ := e.surjective (e j - s)
    have hnrm (r) : normal M r = M⁻¹ 0 r := by
      simp [normal, Matrix.inv_def, Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]
    have he : 0 = k ↔ e j = s := by
      have hz : e 0 = 0 := (lookup 0 0).mpr rfl
      rw [← e.injective.eq_iff, hz, hk, eq_comm, sub_eq_zero]
    calc
      _ = ∑ r, M⁻¹ 0 (r+s) * M (r+s) k := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hnrm, shift j, shift k, hk, show r+s+(e j-s) = r+e j by abel]
      _ = (M⁻¹ * M) 0 k := Equiv.sum_comp (Equiv.addRight s) (fun r => M⁻¹ 0 r * M r k)
      _ = _ := by simp only [left, Matrix.one_apply, he]
  refine ⟨e, lookup, dual, ?_⟩
  have ht : (t : ℝ) ≠ 0 := by
    intro h
    have z (j) : M 0 j = 0 := by
      have hle : A 0 j ≤ t := hr 0 ▸ Finset.single_le_sum
        (fun k _ => hn 0 k) (Finset.mem_univ j)
      change (A 0 j : ℝ) = 0
      exact le_antisymm ((Int.cast_le.mpr hle).trans_eq h) (by exact_mod_cast hn 0 j)
    have h00 := congrArg (fun B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => B 0 0) right
    simp [Matrix.mul_apply, z] at h00
  have total (w : Fin (n+1) → ℝ) : (∑ r, (M *ᵥ w) r) = (t : ℝ) * ∑ j, w j := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul]
    have hj : ∑ r, M r j = (t : ℝ) := by
      simpa [M, realMatrix] using congrArg (Int.cast (R := ℝ)) (hc j)
    rw [hj]
  have coord (w : Fin (n+1) → ℝ) (i) :
      (∑ r, normal M (r+e i) * (M *ᵥ w) r) = w i := by
    simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, dual]
    simp
  have hull : convexHull ℝ (Set.range M.col) =
      M.mulVecLin '' stdSimplex ℝ (Fin (n+1)) := by
    rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull,
      ← Set.range_comp]
    have heq : M.mulVecLin ∘ (fun i => Pi.single i 1) = M.col := by
      funext i
      exact Matrix.mulVec_single_one M i
    rw [heq]
  intro x
  rw [hull]
  constructor
  · rintro ⟨w, ⟨hw, hw1⟩, rfl⟩
    change (∑ r, (M *ᵥ w) r) = (t : ℝ) ∧ _
    refine ⟨by rw [total, hw1, mul_one], ?_⟩
    intro s
    obtain ⟨i, rfl⟩ := e.surjective s
    exact (coord w i).symm ▸ hw i
  · rintro ⟨hx, hp⟩
    let w := M⁻¹ *ᵥ x
    have hw : M *ᵥ w = x := by rw [show w = M⁻¹ *ᵥ x from rfl, mulVec_mulVec, right, one_mulVec]
    refine ⟨w, ⟨?_, ?_⟩, hw⟩
    · intro i
      rw [← coord w i, hw]
      exact hp (e i)
    · apply mul_left_cancel₀ ht
      rw [← total, hw, hx, mul_one]
