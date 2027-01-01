import OMAStatements.S_mo_376639_c2

namespace OMA.S_mo_376639_c2.Proof

open Polynomial
open scoped Matrix

/-! ### Part 1: Universal polynomial helper from distinct eigenvalues -/

private lemma charpoly_eq_prod_of_distinct_eigenvecs {K : Type} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (s : Finset ℕ) (f : ℕ → K)
    (hcard : s.card = n)
    (hinj : Set.InjOn f (s : Set ℕ))
    (heig : ∀ m ∈ s, ∃ v : Fin n → K, v ≠ 0 ∧ M.mulVec v = f m • v) :
    M.charpoly = ∏ m ∈ s, (X - C (f m)) := by
  have hroot : ∀ m ∈ s, M.charpoly.IsRoot (f m) := by
    intro m hm
    rcases heig m hm with ⟨v, hv, hMv⟩
    rw [Matrix.charpoly, IsRoot.def]
    have hmap : (Polynomial.evalRingHom (f m)).mapMatrix (Matrix.charmatrix M) =
        Matrix.scalar (Fin n) (f m) - M := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.scalar_apply]
      · simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.scalar_apply, hij]
    change (Polynomial.evalRingHom (f m)) (Matrix.charmatrix M).det = 0
    rw [RingHom.map_det, hmap]
    -- Use Matrix.det_eq_zero_of_mulVec_eq_zero on (f m • 1 - M)
    have hzero : (Matrix.scalar (Fin n) (f m) - M).mulVec v = 0 := by
      ext i
      simp [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, hMv]
    by_contra hne
    have hunit : IsUnit (Matrix.scalar (Fin n) (f m) - M).det := isUnit_iff_ne_zero.mpr hne
    have hmul := Matrix.nonsing_inv_mul (Matrix.scalar (Fin n) (f m) - M) hunit
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin n) (Fin n) K).mulVec v := (Matrix.one_mulVec v).symm
        _ = ((Matrix.scalar (Fin n) (f m) - M)⁻¹ * (Matrix.scalar (Fin n) (f m) - M)).mulVec v := by rw [hmul]
        _ = (Matrix.scalar (Fin n) (f m) - M)⁻¹.mulVec ((Matrix.scalar (Fin n) (f m) - M).mulVec v) :=
            (Matrix.mulVec_mulVec v _ _).symm
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    exact hv hv0
  have hdvd : (∏ m ∈ s, (X - C (f m))) ∣ M.charpoly := by
    refine Finset.prod_dvd_of_coprime ?_ (fun m hm => dvd_iff_isRoot.mpr (hroot m hm))
    intro a ha b hb hab
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (fun heq => hab (hinj ha hb heq))))
  have hmon1 : (∏ m ∈ s, (X - C (f m))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hmon2 : M.charpoly.Monic := Matrix.charpoly_monic M
  have hdeg1 : (∏ m ∈ s, (X - C (f m))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [natDegree_X_sub_C, hcard]
  have hdeg2 : M.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rcases hdvd with ⟨q, hq⟩
  have hqne : q ≠ 0 := fun h => hmon2.ne_zero (by rw [hq, h, mul_zero])
  have hqdeg : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul hmon1.ne_zero hqne, hdeg1, hdeg2] at this
    omega
  rw [eq_C_of_natDegree_eq_zero hqdeg] at hq
  have hlc : q.coeff 0 = 1 := by
    have := congrArg leadingCoeff hq
    rw [hmon2.leadingCoeff, leadingCoeff_mul, hmon1.leadingCoeff, one_mul, leadingCoeff_C] at this
    exact this.symm
  rw [hq, hlc, map_one, mul_one]

private lemma charpoly_int_eq_of_map_complex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℤ[X])
    (h : (matC M).charpoly = p.map (Int.castRingHom ℂ)) :
    M.charpoly = p := by
  have hm : M.charpoly.map (Int.castRingHom ℂ) = p.map (Int.castRingHom ℂ) := by
    rw [← h]; exact (Matrix.charpoly_map M (Int.castRingHom ℂ)).symm
  exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hm

/-! ### Part 2: Exact tridiagonal & star-tree characteristic polynomials -/

private def pathDet {R : Type} [CommRing R] (t : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | k + 2 => t * pathDet t (k + 1) - pathDet t k

/-- Matrix `t • I - Adj(A_n)` for the path graph on `n` vertices. -/
private def pathMat {R : Type} [CommRing R] (t : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if i = j then t
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

private lemma det_pathMat {R : Type} [CommRing R] (t : R) :
    ∀ n : ℕ, (pathMat t n).det = pathDet t n
  | 0 => by simp [pathDet]
  | 1 => by simp [pathMat, pathDet]
  | k + 2 => by
    have h0 := Matrix.det_succ_row_zero (pathMat t (k + 2))
    rw [h0, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ x : Fin k, (-1 : R) ^ (x.succ.succ : ℕ) *
        pathMat t (k + 2) 0 x.succ.succ *
        ((pathMat t (k + 2)).submatrix Fin.succ x.succ.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hne1 : (0 : Fin (k + 2)) ≠ x.succ.succ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne2 : ¬ ((0 : Fin (k + 2)).1 + 1 = x.succ.succ.1 ∨ x.succ.succ.1 + 1 = (0 : Fin (k + 2)).1) := by
          simp
        simp [pathMat, hne1, hne2]
    rw [hrest, add_zero]
    have hsub0 : (pathMat t (k + 2)).submatrix Fin.succ (Fin.succAbove 0) = pathMat t (k + 1) := by
      ext i j; simp only [Matrix.submatrix_apply, Fin.succAbove_zero, pathMat]
      simp [Fin.val_succ]
    have hsub1_det : ((pathMat t (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).det =
        -pathDet t k := by
      have h1 := Matrix.det_succ_column_zero ((pathMat t (k + 2)).submatrix Fin.succ (Fin.succAbove 1))
      rw [h1, Fin.sum_univ_succ]
      have hrest1 : ∑ x : Fin k, (-1 : R) ^ (x.succ : ℕ) *
          ((pathMat t (k + 2)).submatrix Fin.succ (Fin.succAbove 1)) x.succ 0 *
          (((pathMat t (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix x.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have ha : (Fin.succAbove (1 : Fin (k + 2)) 0) = 0 := rfl
          simp only [Matrix.submatrix_apply, ha, pathMat, Fin.ext_iff, Fin.val_succ, Fin.val_zero]
          have : ¬ (x.1 + 1 + 1 = 0) := by omega
          have : ¬ (x.1 + 1 + 1 + 1 = 0 ∨ 0 + 1 = x.1 + 1 + 1) := by omega
          simp_all
      rw [hrest1, add_zero]
      have hval0 : ((pathMat t (k + 2)).submatrix Fin.succ (Fin.succAbove 1)) 0 0 = -1 := by
        simp [Matrix.submatrix_apply, pathMat]
      have hsub11 : (((pathMat t (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
          (Fin.succAbove 0) Fin.succ) = pathMat t k := by
        ext i j; simp only [Matrix.submatrix_apply, Fin.succAbove_zero, pathMat]
        have hs : Fin.succAbove (1 : Fin (k + 2)) j.succ = j.succ.succ := by
          rw [Fin.succAbove_of_le_castSucc]
          exact Fin.le_iff_val_le_val.mpr (by change 1 ≤ j.1 + 1; omega)
        simp [hs, Fin.val_succ]
      rw [hval0, hsub11, det_pathMat t k]
      simp
    have h00 : pathMat t (k + 2) 0 0 = t := by simp [pathMat]
    have h01 : pathMat t (k + 2) 0 (Fin.succ 0) = -1 := by simp [pathMat]
    have h1eq : Fin.succ (0 : Fin (k + 1)) = (1 : Fin (k + 2)) := rfl
    rw [h1eq, h00, show pathMat t (k + 2) 0 1 = -1 by simp [pathMat], hsub0, det_pathMat t (k + 1), hsub1_det]
    simp [pathDet]; ring

/-- Block matrix `t • I - Adj(T_{2, b, 1})` for `E6` (`b=2`), `E7` (`b=3`), `E8` (`b=4`),
with branch vertex `2` and branch leaf `last (b + 3)`. -/
private def starMat {R : Type} [CommRing R] (t : R) (b : ℕ) :
    Matrix (Fin (b + 4)) (Fin (b + 4)) R :=
  fun i j =>
    if i = j then t
    else if (i.1 + 1 = j.1 ∧ j.1 < b + 3) ∨ (j.1 + 1 = i.1 ∧ i.1 < b + 3) then -1
    else if (i.1 = 2 ∧ j.1 = b + 3) ∨ (i.1 = b + 3 ∧ j.1 = 2) then -1
    else 0

private lemma det_starMat {R : Type} [CommRing R] (t : R) (b : ℕ) :
    (starMat t b).det = t * pathDet t (b + 3) - pathDet t 2 * pathDet t b := by
  have hlast := Matrix.det_succ_row (starMat t b) (Fin.last (b + 3))
  rw [hlast]
  have hzero : ∀ j : Fin (b + 4), j.1 ≠ 2 → j ≠ Fin.last (b + 3) →
      starMat t b (Fin.last (b + 3)) j = 0 := by
    intro j hj2 hjl
    have hne : Fin.last (b + 3) ≠ j := hjl.symm
    have hvl : (Fin.last (b + 3)).1 = b + 3 := rfl
    have hjlt : j.1 < b + 3 := by have := j.2; have : j.1 ≠ b + 3 := fun h => hjl (Fin.ext h); omega
    simp only [starMat, hne, ↓reduceIte, hvl]
    have h1 : ¬ ((b + 3 + 1 = j.1 ∧ j.1 < b + 3) ∨ (j.1 + 1 = b + 3 ∧ b + 3 < b + 3)) := by omega
    have h2 : ¬ ((b + 3 = 2 ∧ j.1 = b + 3) ∨ (True ∧ j.1 = 2)) := by omega
    simp only [true_and] at h2 ⊢
    rw [if_neg h1, if_neg (by omega)]
  set j2 : Fin (b + 4) := ⟨2, by omega⟩
  set jl : Fin (b + 4) := Fin.last (b + 3)
  have h2l : j2 ≠ jl := by intro h; have := congrArg Fin.val h; simp [j2, jl] at this
  have hsum : (∑ j : Fin (b + 4), (-1 : R) ^ ((Fin.last (b + 3) : ℕ) + (j : ℕ)) *
      starMat t b (Fin.last (b + 3)) j *
      ((starMat t b).submatrix (Fin.last (b + 3)).succAbove j.succAbove).det) =
      (-1 : R) ^ ((b + 3) + 2) * (-1) *
        ((starMat t b).submatrix jl.succAbove j2.succAbove).det +
      (-1 : R) ^ ((b + 3) + (b + 3)) * t *
        ((starMat t b).submatrix jl.succAbove jl.succAbove).det := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jl),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h2l, Finset.mem_univ j2⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase jl).erase j2,
        (-1 : R) ^ ((Fin.last (b + 3) : ℕ) + (j : ℕ)) *
        starMat t b (Fin.last (b + 3)) j *
        ((starMat t b).submatrix jl.succAbove j.succAbove).det = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hne2 : j.1 ≠ 2 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hnel : j ≠ jl := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [hzero j hne2 hnel]; ring
    rw [hrest, add_zero]
    have hll : starMat t b jl jl = t := by simp [starMat]
    have hl2 : starMat t b jl j2 = -1 := by
      simp [starMat, jl, j2, h2l.symm]
    rw [hll, hl2]; simp [jl, j2]; ring
  rw [hsum]
  have hsub_l : (starMat t b).submatrix jl.succAbove jl.succAbove = pathMat t (b + 3) := by
    ext i j
    have hsi : jl.succAbove i = i.castSucc := congrFun Fin.succAbove_last i
    have hsj : jl.succAbove j = j.castSucc := congrFun Fin.succAbove_last j
    simp only [Matrix.submatrix_apply, hsi, hsj, starMat, pathMat, Fin.castSucc_inj, Fin.val_castSucc]
    have hi := i.2; have hj := j.2
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, hi, hj, and_true]
      have hno : ¬ ((i.1 = 2 ∧ j.1 = b + 3) ∨ (i.1 = b + 3 ∧ j.1 = 2)) := by omega
      simp [hno]
  have hdet_2 : ((starMat t b).submatrix jl.succAbove j2.succAbove).det =
      (-1 : R) ^ (b + 2 + 2) * (-1) * (pathDet t 2 * pathDet t b) := by
    set M := (starMat t b).submatrix jl.succAbove j2.succAbove
    have hcol := Matrix.det_succ_column M (Fin.last (b + 2))
    rw [hcol]
    set r2 : Fin (b + 3) := ⟨2, by omega⟩
    have hzero_c : ∀ i : Fin (b + 3), i ≠ r2 → M i (Fin.last (b + 2)) = 0 := by
      intro i hi
      have hsi : jl.succAbove i = i.castSucc := congrFun Fin.succAbove_last i
      have hsj : j2.succAbove (Fin.last (b + 2)) = Fin.last (b + 3) := by
        rw [Fin.succAbove_of_le_castSucc]
        · exact Fin.ext rfl
        · exact Fin.le_iff_val_le_val.mpr (by change 2 ≤ b + 2; omega)
      simp only [M, Matrix.submatrix_apply, hsi, hsj, starMat]
      have hne : i.castSucc ≠ Fin.last (b + 3) := Fin.castSucc_ne_last i
      have hi2 : i.1 ≠ 2 := fun h => hi (Fin.ext h)
      have hlt : i.1 < b + 3 := i.2
      simp only [hne, ↓reduceIte, Fin.val_castSucc, Fin.val_last]
      have h1 : ¬ ((i.1 + 1 = b + 3 ∧ b + 3 < b + 3) ∨ (b + 3 + 1 = i.1 ∧ i.1 < b + 3)) := by omega
      have h2 : ¬ ((i.1 = 2 ∧ True) ∨ (i.1 = b + 3 ∧ b + 3 = 2)) := by omega
      rw [if_neg h1, if_neg (by simpa using h2)]
    rw [Finset.sum_eq_single r2]
    · have hm_val : M r2 (Fin.last (b + 2)) = -1 := by
        have hsi : jl.succAbove r2 = r2.castSucc := congrFun Fin.succAbove_last r2
        have hsj : j2.succAbove (Fin.last (b + 2)) = Fin.last (b + 3) := by
          rw [Fin.succAbove_of_le_castSucc]
          · exact Fin.ext rfl
          · exact Fin.le_iff_val_le_val.mpr (by change 2 ≤ b + 2; omega)
        simp [M, Matrix.submatrix_apply, hsi, hsj, starMat, r2, Fin.ext_iff]
      have hblk : (M.submatrix r2.succAbove (Fin.last (b + 2)).succAbove).det =
          pathDet t 2 * pathDet t b := by
        let B : Matrix (Fin 2 ⊕ Fin b) (Fin 2 ⊕ Fin b) R :=
          Matrix.fromBlocks (pathMat t 2) 0 0 (pathMat t b)
        let e : Fin 2 ⊕ Fin b ≃ Fin (b + 2) :=
          { toFun := fun s => match s with
              | Sum.inl i => ⟨i.1, by omega⟩
              | Sum.inr i => ⟨i.1 + 2, by omega⟩
            invFun := fun k => if h : k.1 < 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2, by omega⟩
            left_inv := fun s => by rcases s with i | i <;> simp [i.2]
            right_inv := fun k => by
              by_cases h : k.1 < 2 <;> simp [h, Fin.ext_iff] <;> omega }
        have hmat : B.submatrix e.symm e.symm =
            M.submatrix r2.succAbove (Fin.last (b + 2)).succAbove := by
          ext i j
          have hri : ∀ x : Fin (b + 2), (jl.succAbove (r2.succAbove x)).1 =
              if x.1 < 2 then x.1 else x.1 + 1 := fun x => by
            rw [Fin.succAbove_last, Fin.val_castSucc]
            by_cases hx : x.1 < 2
            · rw [if_pos hx, Fin.succAbove_of_castSucc_lt]
              · rfl
              · exact hx
            · rw [if_neg hx, Fin.succAbove_of_le_castSucc]
              · rfl
              · change (2 : ℕ) ≤ x.1; omega
          have hcj : ∀ x : Fin (b + 2), (j2.succAbove ((Fin.last (b + 2)).succAbove x)).1 =
              if x.1 < 2 then x.1 else x.1 + 1 := fun x => by
            rw [Fin.succAbove_last]
            by_cases hx : x.1 < 2
            · rw [if_pos hx, Fin.succAbove_of_castSucc_lt]
              · rfl
              · exact hx
            · rw [if_neg hx, Fin.succAbove_of_le_castSucc]
              · rfl
              · change (2 : ℕ) ≤ x.1; omega
          simp only [Matrix.submatrix_apply, M, starMat]
          have hv1 := hri i; have hv2 := hcj j
          have hi2 := i.2; have hj2 := j.2
          by_cases h1 : i.1 < 2 <;> by_cases h2 : j.1 < 2
          · simp only [e, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte, B, Matrix.fromBlocks_apply₁₁,
              pathMat, Fin.ext_iff, hv1, hv2, ↓reduceIte]
            by_cases he : i.1 = j.1
            · simp [he]
            · simp only [he, ↓reduceIte]
              split_ifs <;> first | rfl | omega
          · simp only [e, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte, B, Matrix.fromBlocks_apply₁₂,
              Matrix.zero_apply, Fin.ext_iff, hv1, hv2, ↓reduceIte]
            have hne : i.1 ≠ j.1 + 1 := by omega
            have hno1 : ¬ ((i.1 + 1 = j.1 + 1 ∧ j.1 + 1 < b + 3) ∨ (j.1 + 1 + 1 = i.1 ∧ i.1 < b + 3)) := by omega
            have hno2 : ¬ ((i.1 = 2 ∧ j.1 + 1 = b + 3) ∨ (i.1 = b + 3 ∧ j.1 + 1 = 2)) := by omega
            rw [if_neg hne, if_neg hno1, if_neg hno2]
          · simp only [e, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte, B, Matrix.fromBlocks_apply₂₁,
              Matrix.zero_apply, Fin.ext_iff, hv1, hv2, ↓reduceIte]
            have hne : i.1 + 1 ≠ j.1 := by omega
            have hno1 : ¬ ((i.1 + 1 + 1 = j.1 ∧ j.1 < b + 3) ∨ (j.1 + 1 = i.1 + 1 ∧ i.1 + 1 < b + 3)) := by omega
            have hno2 : ¬ ((i.1 + 1 = 2 ∧ j.1 = b + 3) ∨ (i.1 + 1 = b + 3 ∧ j.1 = 2)) := by omega
            rw [if_neg hne, if_neg hno1, if_neg hno2]
          · simp only [e, Equiv.coe_fn_symm_mk, h1, h2, ↓reduceDIte, B, Matrix.fromBlocks_apply₂₂,
              pathMat, Fin.ext_iff, hv1, hv2, ↓reduceIte]
            have hiff : i.1 + 1 = j.1 + 1 ↔ i.1 - 2 = j.1 - 2 := by omega
            by_cases he : i.1 = j.1
            · simp [he]
            · have he2 : i.1 - 2 ≠ j.1 - 2 := by omega
              have he1 : i.1 + 1 ≠ j.1 + 1 := by omega
              simp only [he1, he2, ↓reduceIte]
              split_ifs <;> first | rfl | omega
        rw [← hmat, show B.submatrix e.symm e.symm = Matrix.reindex e e B from rfl,
          Matrix.det_reindex_self e B, Matrix.det_fromBlocks_zero₁₂,
          det_pathMat, det_pathMat]
      rw [hm_val, hblk]; simp [r2]; ring
    · intro i _ hi; rw [hzero_c i hi]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsub_l, det_pathMat, hdet_2]
  have hpow : (-1 : R) ^ (b + 3 + 2) * (-1) * ((-1 : R) ^ (b + 2 + 2) * (-1)) = -1 := by
    have : (-1 : R) ^ (b + 3 + 2) * (-1) * ((-1 : R) ^ (b + 2 + 2) * (-1)) =
      (-1 : R) ^ (b + 3 + 2 + 1 + (b + 2 + 2) + 1) := by simp [pow_add]
    rw [this, show b + 3 + 2 + 1 + (b + 2 + 2) + 1 = 2 * (b + 5) + 1 by ring]
    exact Odd.neg_one_pow ⟨b + 5, by ring⟩
  have hpow2 : (-1 : R) ^ (b + 3 + (b + 3)) = 1 := by
    rw [show b + 3 + (b + 3) = 2 * (b + 3) by ring]
    exact Even.neg_one_pow ⟨b + 3, by ring⟩
  linear_combination (pathDet t 2 * pathDet t b) * hpow + (t * pathDet t (b + 3)) * hpow2

private lemma charmatrix_cartanE6 :
    Matrix.charmatrix cartanE6 = -starMat (2 - X : ℤ[X]) 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.charmatrix, cartanE6, starMat, Matrix.diagonal_apply] <;> ring

private lemma charpoly_E6_eq :
    cartanE6.charpoly = X ^ 6 - 12 * X ^ 5 + 55 * X ^ 4 - 120 * X ^ 3 + 125 * X ^ 2 - 52 * X + 3 := by
  rw [Matrix.charpoly, charmatrix_cartanE6, Matrix.det_neg, Fintype.card_fin, det_starMat]
  simp only [pathDet]; ring

private lemma parent_E6 :
    cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) ∧
    (cartanR cartanE6).charpoly =
      (X - C 1) * (X - C 3) *
        (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
        (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) := by
  constructor
  · rw [charpoly_E6_eq]; ring
  · rw [show (cartanR cartanE6).charpoly = cartanE6.charpoly.map (Int.castRingHom ℝ) from
      Matrix.charpoly_map cartanE6 (Int.castRingHom ℝ), charpoly_E6_eq]
    have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsp : (√(2 + √3) : ℝ) ^ 2 = 2 + √3 := Real.sq_sqrt (by positivity)
    have hsm : (√(2 - √3) : ℝ) ^ 2 = 2 - √3 := by
      refine Real.sq_sqrt ?_
      have : √3 ≤ 2 := by nlinarith [Real.sqrt_nonneg 3]
      linarith
    have h4 : (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 : ℝ[X]) =
        (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
        (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) := by
      rw [show (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
          (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) =
          ((X - C 2) ^ 2 - C ((√(2 + √3)) ^ 2)) * ((X - C 2) ^ 2 - C ((√(2 - √3)) ^ 2)) by
        simp only [map_sub, map_add, map_pow]; ring, hsp, hsm]
      have hmul : C (2 + √3) * C (2 - √3) = (1 : ℝ[X]) := by
        rw [← map_mul, show (2 + √3) * (2 - √3) = 4 - (√3) ^ 2 by ring, hs3]; norm_num
      have hadd : C (2 + √3) + C (2 - √3) = (4 : ℝ[X]) := by
        rw [← map_add, show (2 + √3) + (2 - √3) = (4 : ℝ) by ring, map_ofNat]
      have hc2 : (C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat C 2
      rw [hc2]
      linear_combination (X - 2) ^ 2 * hadd - hmul
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
    have hfac : (X ^ 6 - 12 * X ^ 5 + 55 * X ^ 4 - 120 * X ^ 3 + 125 * X ^ 2 - 52 * X + 3 : ℝ[X]) =
        (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by ring
    rw [hfac, h4]
    simp only [map_one, map_ofNat]; ring

/-! ### Part 3: Symmetry, trace, determinant, and positive definiteness -/

private lemma det_from_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.det = (-1 : ℤ) ^ n * A.charpoly.eval 0 := by
  have hm : (Polynomial.evalRingHom 0).mapMatrix (Matrix.charmatrix A) = -A := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix, Matrix.diagonal_apply]
    · simp [Matrix.charmatrix, Matrix.diagonal_apply, hij]
  have hev : A.charpoly.eval 0 = (-A).det := by
    rw [Matrix.charpoly, ← hm]
    exact RingHom.map_det (Polynomial.evalRingHom 0) (Matrix.charmatrix A)
  rw [hev, Matrix.det_neg, Fintype.card_fin, ← mul_assoc, ← pow_add,
    show n + n = 2 * n by ring, Even.neg_one_pow ⟨n, by ring⟩, one_mul]

/-! ### Part 4: Algebraic star eigenvectors, Chebyshev-cyclotomic roots, and real spectra -/

/-- Algebraic path-determinant vector for the star tree `T_{2, b, 1}` (`b ≥ 2`). -/
private def starPolyVec {R : Type} [CommRing R] (t : R) (b : ℕ) : Fin (b + 4) → R :=
  fun i =>
    if i.1 = 0 then pathDet t 0 * pathDet t b * pathDet t 1
    else if i.1 = 1 then pathDet t 1 * pathDet t b * pathDet t 1
    else if i.1 = 2 then pathDet t 2 * pathDet t b * pathDet t 1
    else if i.1 = b + 3 then pathDet t 2 * pathDet t b * pathDet t 0
    else pathDet t 2 * pathDet t (b + 2 - i.1) * pathDet t 1

private lemma pathDet_add_rec {R : Type} [CommRing R] (t : R) (b : ℕ) (hb : 2 ≤ b) :
    t * pathDet t (b + 3) - pathDet t 2 * pathDet t b =
      t * pathDet t 2 * pathDet t b * pathDet t 1 -
      pathDet t 1 * pathDet t b * pathDet t 1 -
      pathDet t 2 * pathDet t (b - 1) * pathDet t 1 -
      pathDet t 2 * pathDet t b * pathDet t 0 := by
  have h1 : pathDet t (b + 3) = t * pathDet t (b + 2) - pathDet t (b + 1) := rfl
  have h2 : pathDet t (b + 2) = t * pathDet t (b + 1) - pathDet t b := rfl
  have h3 : pathDet t (b + 1) = t * pathDet t b - pathDet t (b - 1) := by
    rcases Nat.exists_eq_add_of_le hb with ⟨d, rfl⟩
    rw [show 2 + d + 1 = (d + 1) + 2 by omega, show 2 + d = (d + 1) + 1 by omega,
      show (d + 1 + 1) - 1 = d + 1 by omega]
    rfl
  rw [h1, h2, h3]
  simp only [pathDet]
  ring

private lemma starMat_row_sum {R : Type} [CommRing R] (t : R) (b : ℕ) (i : Fin (b + 4))
    (s : Finset (Fin (b + 4))) (v : Fin (b + 4) → R)
    (hz : ∀ j : Fin (b + 4), j ∉ s → starMat t b i j = 0) :
    (starMat t b).mulVec v i = ∑ j ∈ s, starMat t b i j * v j := by
  simp only [Matrix.mulVec, dotProduct]
  symm
  exact Finset.sum_subset (Finset.subset_univ s) fun j _ hj => by rw [hz j hj, zero_mul]

private lemma starMat_apply_zero_of {R : Type} [CommRing R] (t : R) (b : ℕ) (i j : Fin (b + 4))
    (h1 : i ≠ j)
    (h2 : ¬ ((i.1 + 1 = j.1 ∧ j.1 < b + 3) ∨ (j.1 + 1 = i.1 ∧ i.1 < b + 3)))
    (h3 : ¬ ((i.1 = 2 ∧ j.1 = b + 3) ∨ (i.1 = b + 3 ∧ j.1 = 2))) :
    starMat t b i j = 0 := by
  simp only [starMat, h1, h2, h3, ↓reduceIte]

private lemma starMat_mulVec_starPolyVec {R : Type} [CommRing R] (t : R) (b : ℕ) (hb : 2 ≤ b)
    (hdet : t * pathDet t (b + 3) - pathDet t 2 * pathDet t b = 0) :
    (starMat t b).mulVec (starPolyVec t b) = 0 := by
  ext i
  rw [Pi.zero_apply]
  have hi := i.2
  by_cases h0 : i.1 = 0
  · let i0 : Fin (b + 4) := ⟨0, by omega⟩
    let i1 : Fin (b + 4) := ⟨1, by omega⟩
    have hieq : i = i0 := Fin.ext h0
    rw [hieq, starMat_row_sum t b i0 {i0, i1} _ (fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.1 ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hj1 : j.1 ≠ 1 := fun h => hj.2 (Fin.ext h)
      exact starMat_apply_zero_of t b i0 j (Fin.ne_of_val_ne hj0.symm) (by dsimp [i0]; omega) (by dsimp [i0]; omega))]
    have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by change 0 ≠ 1; omega)
    rw [Finset.sum_pair h01]
    have ha00 : starMat t b i0 i0 = t := by simp [starMat]
    have ha01 : starMat t b i0 i1 = -1 := by
      simp only [starMat, h01, ↓reduceIte]; rw [if_pos (by change (0 + 1 = 1 ∧ 1 < b + 3) ∨ (1 + 1 = 0 ∧ 0 < b + 3); omega)]
    rw [ha00, ha01]
    simp only [starPolyVec, i0, i1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, pathDet]; ring
  · by_cases h1 : i.1 = 1
    · let i0 : Fin (b + 4) := ⟨0, by omega⟩
      let i1 : Fin (b + 4) := ⟨1, by omega⟩
      let i2 : Fin (b + 4) := ⟨2, by omega⟩
      have hieq : i = i1 := Fin.ext h1
      rw [hieq, starMat_row_sum t b i1 {i0, i1, i2} _ (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j.1 ≠ 0 := fun h => hj.1 (Fin.ext h)
        have hj1 : j.1 ≠ 1 := fun h => hj.2.1 (Fin.ext h)
        have hj2 : j.1 ≠ 2 := fun h => hj.2.2 (Fin.ext h)
        exact starMat_apply_zero_of t b i1 j (Fin.ne_of_val_ne hj1.symm)
          (by change ¬ ((1 + 1 = j.1 ∧ j.1 < b + 3) ∨ (j.1 + 1 = 1 ∧ 1 < b + 3)); omega)
          (by change ¬ ((1 = 2 ∧ j.1 = b + 3) ∨ (1 = b + 3 ∧ j.1 = 2)); omega))]
      have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by change 0 ≠ 1; omega)
      have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (by change 0 ≠ 2; omega)
      have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (by change 1 ≠ 2; omega)
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
      have ha10 : starMat t b i1 i0 = -1 := by
        simp only [starMat, h01.symm, ↓reduceIte]; rw [if_pos (by change (1 + 1 = 0 ∧ 0 < b + 3) ∨ (0 + 1 = 1 ∧ 1 < b + 3); omega)]
      have ha11 : starMat t b i1 i1 = t := by simp [starMat]
      have ha12 : starMat t b i1 i2 = -1 := by
        simp only [starMat, h12, ↓reduceIte]; rw [if_pos (by change (1 + 1 = 2 ∧ 2 < b + 3) ∨ (2 + 1 = 1 ∧ 1 < b + 3); omega)]
      rw [ha10, ha11, ha12]
      simp only [starPolyVec, i0, i1, i2, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, pathDet]; ring
    · by_cases h2 : i.1 = 2
      · let i1 : Fin (b + 4) := ⟨1, by omega⟩
        let i2 : Fin (b + 4) := ⟨2, by omega⟩
        let i3 : Fin (b + 4) := ⟨3, by omega⟩
        let il : Fin (b + 4) := ⟨b + 3, by omega⟩
        have hieq : i = i2 := Fin.ext h2
        rw [hieq, starMat_row_sum t b i2 {i1, i2, i3, il} _ (fun j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hj1 : j.1 ≠ 1 := fun h => hj.1 (Fin.ext h)
          have hj2 : j.1 ≠ 2 := fun h => hj.2.1 (Fin.ext h)
          have hj3 : j.1 ≠ 3 := fun h => hj.2.2.1 (Fin.ext h)
          have hjl : j.1 ≠ b + 3 := fun h => hj.2.2.2 (Fin.ext h)
          exact starMat_apply_zero_of t b i2 j (Fin.ne_of_val_ne hj2.symm)
            (by dsimp [i2]; omega) (by dsimp [i2]; omega))]
        have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (by change 1 ≠ 2; omega)
        have h13 : i1 ≠ i3 := Fin.ne_of_val_ne (by change 1 ≠ 3; omega)
        have h1l : i1 ≠ il := Fin.ne_of_val_ne (by change 1 ≠ b + 3; omega)
        have h23 : i2 ≠ i3 := Fin.ne_of_val_ne (by change 2 ≠ 3; omega)
        have h2l : i2 ≠ il := Fin.ne_of_val_ne (by change 2 ≠ b + 3; omega)
        have h3l : i3 ≠ il := Fin.ne_of_val_ne (by change 3 ≠ b + 3; omega)
        rw [Finset.sum_insert (by simp [h12, h13, h1l]),
            Finset.sum_insert (by simp [h23, h2l]), Finset.sum_pair h3l]
        have ha21 : starMat t b i2 i1 = -1 := by
          simp only [starMat, h12.symm, ↓reduceIte]; rw [if_pos (by change (2 + 1 = 1 ∧ 1 < b + 3) ∨ (1 + 1 = 2 ∧ 2 < b + 3); omega)]
        have ha22 : starMat t b i2 i2 = t := by simp [starMat]
        have ha23 : starMat t b i2 i3 = -1 := by
          simp only [starMat, h23, ↓reduceIte]; rw [if_pos (by change (2 + 1 = 3 ∧ 3 < b + 3) ∨ (3 + 1 = 2 ∧ 2 < b + 3); omega)]
        have ha2l : starMat t b i2 il = -1 := by
          simp only [starMat, h2l, ↓reduceIte]
          rw [if_neg (by change ¬ ((2 + 1 = b + 3 ∧ b + 3 < b + 3) ∨ (b + 3 + 1 = 2 ∧ 2 < b + 3)); omega),
              if_pos (by change (2 = 2 ∧ b + 3 = b + 3) ∨ (2 = b + 3 ∧ b + 3 = 2); omega)]
        rw [ha21, ha22, ha23, ha2l]
        have hv3 : starPolyVec t b i3 = pathDet t 2 * pathDet t (b - 1) * pathDet t 1 := by
          simp only [starPolyVec, i3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ b + 3 by omega, ↓reduceIte]
          rw [show b + 2 - 3 = b - 1 by omega]
        rw [hv3]
        simp only [starPolyVec, i1, i2, il, show (1 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          show b + 3 ≠ 0 by omega, show b + 3 ≠ 1 by omega, show b + 3 ≠ 2 by omega, ↓reduceIte]
        linear_combination -pathDet_add_rec t b hb + hdet
      · by_cases hl : i.1 = b + 3
        · let i2 : Fin (b + 4) := ⟨2, by omega⟩
          let il : Fin (b + 4) := ⟨b + 3, by omega⟩
          have hieq : i = il := Fin.ext hl
          rw [hieq, starMat_row_sum t b il {i2, il} _ (fun j hj => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have hj2 : j.1 ≠ 2 := fun h => hj.1 (Fin.ext h)
            have hjl : j.1 ≠ b + 3 := fun h => hj.2 (Fin.ext h)
            exact starMat_apply_zero_of t b il j (Fin.ne_of_val_ne hjl.symm)
              (by dsimp [il]; omega) (by dsimp [il]; omega))]
          have h2l : i2 ≠ il := Fin.ne_of_val_ne (by change 2 ≠ b + 3; omega)
          rw [Finset.sum_pair h2l]
          have hal2 : starMat t b il i2 = -1 := by
            simp only [starMat, h2l.symm, ↓reduceIte]
            rw [if_neg (by change ¬ ((b + 3 + 1 = 2 ∧ 2 < b + 3) ∨ (2 + 1 = b + 3 ∧ b + 3 < b + 3)); omega),
                if_pos (by change (b + 3 = 2 ∧ 2 = b + 3) ∨ (b + 3 = b + 3 ∧ 2 = 2); omega)]
          have hall : starMat t b il il = t := by simp [starMat]
          rw [hal2, hall]
          simp only [starPolyVec, i2, il, show b + 3 ≠ 0 by omega, show b + 3 ≠ 1 by omega,
            show b + 3 ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
            ↓reduceIte, pathDet]; ring
        · by_cases hlast : i.1 = b + 2
          · let ip : Fin (b + 4) := ⟨i.1 - 1, by omega⟩
            rw [starMat_row_sum t b i {ip, i} _ (fun j hj => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              have hjp : j.1 ≠ i.1 - 1 := fun h => hj.1 (Fin.ext h)
              have hji : j.1 ≠ i.1 := fun h => hj.2 (Fin.ext h)
              exact starMat_apply_zero_of t b i j (Fin.ne_of_val_ne hji.symm)
                (by omega) (by omega))]
            have hpi : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
            rw [Finset.sum_pair hpi]
            have haip : starMat t b i ip = -1 := by
              simp only [starMat, hpi.symm, ↓reduceIte]; rw [if_pos (by change (i.1 + 1 = i.1 - 1 ∧ i.1 - 1 < b + 3) ∨ (i.1 - 1 + 1 = i.1 ∧ i.1 < b + 3); omega)]
            have haii : starMat t b i i = t := by simp [starMat]
            rw [haip, haii]
            have h1s : starPolyVec t b i = pathDet t 2 * pathDet t 0 * pathDet t 1 := by
              simp only [starPolyVec, h0, h1, h2, hl, ↓reduceIte]
              rw [hlast, Nat.sub_self]
            have h2s : starPolyVec t b ip = pathDet t 2 * pathDet t 1 * pathDet t 1 := by
              simp only [starPolyVec, ip, show i.1 - 1 ≠ 0 by omega, show i.1 - 1 ≠ 1 by omega,
                show i.1 - 1 ≠ 2 by omega, show i.1 - 1 ≠ b + 3 by omega, ↓reduceIte]
              rw [show b + 2 - (i.1 - 1) = 1 by omega]
            rw [h1s, h2s]; simp only [pathDet]; ring
          · let ip : Fin (b + 4) := ⟨i.1 - 1, by omega⟩
            let iq : Fin (b + 4) := ⟨i.1 + 1, by omega⟩
            rw [starMat_row_sum t b i {ip, i, iq} _ (fun j hj => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              have hjp : j.1 ≠ i.1 - 1 := fun h => hj.1 (Fin.ext h)
              have hji : j.1 ≠ i.1 := fun h => hj.2.1 (Fin.ext h)
              have hjq : j.1 ≠ i.1 + 1 := fun h => hj.2.2 (Fin.ext h)
              exact starMat_apply_zero_of t b i j (Fin.ne_of_val_ne hji.symm)
                (by omega) (by omega))]
            have hpi : ip ≠ i := Fin.ne_of_val_ne (by dsimp [ip]; omega)
            have hpq : ip ≠ iq := Fin.ne_of_val_ne (by dsimp [ip, iq]; omega)
            have hiq : i ≠ iq := Fin.ne_of_val_ne (by dsimp [iq]; omega)
            rw [Finset.sum_insert (by simp [hpi, hpq]), Finset.sum_pair hiq]
            have haip : starMat t b i ip = -1 := by
              simp only [starMat, hpi.symm, ↓reduceIte]; rw [if_pos (by change (i.1 + 1 = i.1 - 1 ∧ i.1 - 1 < b + 3) ∨ (i.1 - 1 + 1 = i.1 ∧ i.1 < b + 3); omega)]
            have haii : starMat t b i i = t := by simp [starMat]
            have haiq : starMat t b i iq = -1 := by
              simp only [starMat, hiq, ↓reduceIte]; rw [if_pos (by change (i.1 + 1 = i.1 + 1 ∧ i.1 + 1 < b + 3) ∨ (i.1 + 1 + 1 = i.1 ∧ i.1 < b + 3); omega)]
            rw [haip, haii, haiq]
            have hcur : starPolyVec t b i = pathDet t 2 * pathDet t (b + 2 - i.1) * pathDet t 1 := by
              simp only [starPolyVec, h0, h1, h2, hl, ↓reduceIte]
            have hprev : starPolyVec t b ip = pathDet t 2 * pathDet t (b + 3 - i.1) * pathDet t 1 := by
              by_cases hc : i.1 - 1 = 2
              · simp only [starPolyVec, ip, hc, ↓reduceIte,
                  show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
                rw [show b + 3 - i.1 = b by omega]
              · simp only [starPolyVec, ip, show i.1 - 1 ≠ 0 by omega, show i.1 - 1 ≠ 1 by omega,
                  hc, show i.1 - 1 ≠ b + 3 by omega, ↓reduceIte]
                rw [show b + 2 - (i.1 - 1) = b + 3 - i.1 by omega]
            have hnext : starPolyVec t b iq = pathDet t 2 * pathDet t (b + 1 - i.1) * pathDet t 1 := by
              simp only [starPolyVec, iq, show i.1 + 1 ≠ 0 by omega, show i.1 + 1 ≠ 1 by omega,
                show i.1 + 1 ≠ 2 by omega, show i.1 + 1 ≠ b + 3 by omega, ↓reduceIte]
              rw [show b + 2 - (i.1 + 1) = b + 1 - i.1 by omega]
            rw [hcur, hprev, hnext]
            have hrec : pathDet t (b + 3 - i.1) =
                t * pathDet t (b + 2 - i.1) - pathDet t (b + 1 - i.1) := by
              have e1 : b + 3 - i.1 = (b + 1 - i.1) + 2 := by omega
              have e2 : b + 2 - i.1 = (b + 1 - i.1) + 1 := by omega
              rw [e1, e2]; rfl
            rw [hrec]; ring

private lemma star_cartan_eig_of_det_eq_zero {b : ℕ} (hb : 2 ≤ b)
    (A : Matrix (Fin (b + 4)) (Fin (b + 4)) ℤ) (t : ℝ)
    (hA : cartanR A = starMat (2 : ℝ) b)
    (hdet : t * pathDet t (b + 3) - pathDet t 2 * pathDet t b = 0) :
    (cartanR A).mulVec (starPolyVec t b) = (2 - t) • starPolyVec t b := by
  have hzero := starMat_mulVec_starPolyVec t b hb hdet
  ext i
  have hi := congrFun hzero i
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hA]
  have hrel : ∀ j, starMat (2 : ℝ) b i j = starMat t b i j + (if i = j then 2 - t else 0) := by
    intro j; simp only [starMat]; split_ifs <;> ring
  calc ∑ j : Fin (b + 4), starMat (2 : ℝ) b i j * starPolyVec t b j
      = (∑ j : Fin (b + 4), starMat t b i j * starPolyVec t b j) +
        ∑ j : Fin (b + 4), (if i = j then 2 - t else 0) * starPolyVec t b j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [hrel j]; ring
    _ = 0 + (2 - t) * starPolyVec t b i := by rw [hi]; simp
    _ = (2 - t) * starPolyVec t b i := zero_add _

private lemma cartanR_E6_eq_starMat : cartanR cartanE6 = starMat (2 : ℝ) 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cartanR, cartanE6, starMat]

private lemma cartanR_E7_eq_starMat : cartanR cartanE7 = starMat (2 : ℝ) 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cartanR, cartanE7, starMat]

private lemma cartanR_E8_eq_starMat : cartanR cartanE8 = starMat (2 : ℝ) 4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cartanR, cartanE8, starMat]

private def geomSum (w : ℂ) (k : ℕ) : ℂ := ∑ j ∈ Finset.range (k + 1), w ^ j

private lemma pow_mul_pathDet_eq_geomSum {z : ℂ} (hz : z ≠ 0) :
    ∀ k : ℕ, z ^ k * pathDet (z + z⁻¹) k = geomSum (z ^ 2) k
  | 0 => by simp [pathDet, geomSum]
  | 1 => by
      simp only [pow_one, pathDet, geomSum, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, pow_zero]
      field_simp [hz]; ring
  | k + 2 => by
      have ih1 := pow_mul_pathDet_eq_geomSum hz (k + 1)
      have ih0 := pow_mul_pathDet_eq_geomSum hz k
      change z ^ (k + 2) * ((z + z⁻¹) * pathDet (z + z⁻¹) (k + 1) - pathDet (z + z⁻¹) k) =
        geomSum (z ^ 2) (k + 2)
      have hstep : z ^ (k + 2) * ((z + z⁻¹) * pathDet (z + z⁻¹) (k + 1) - pathDet (z + z⁻¹) k) =
          (z ^ 2 + 1) * (z ^ (k + 1) * pathDet (z + z⁻¹) (k + 1)) -
          z ^ 2 * (z ^ k * pathDet (z + z⁻¹) k) := by
        have hzz : z * (z + z⁻¹) = z ^ 2 + 1 := by field_simp [hz]
        calc z ^ (k + 2) * ((z + z⁻¹) * pathDet (z + z⁻¹) (k + 1) - pathDet (z + z⁻¹) k)
            = (z * (z + z⁻¹)) * (z ^ (k + 1) * pathDet (z + z⁻¹) (k + 1)) -
              z ^ 2 * (z ^ k * pathDet (z + z⁻¹) k) := by ring
          _ = (z ^ 2 + 1) * (z ^ (k + 1) * pathDet (z + z⁻¹) (k + 1)) -
              z ^ 2 * (z ^ k * pathDet (z + z⁻¹) k) := by rw [hzz]
      rw [hstep, ih1, ih0]
      simp only [geomSum, Finset.sum_range_succ]
      ring

private lemma pathDet_cast_complex (t : ℝ) :
    ∀ k : ℕ, ((pathDet t k : ℝ) : ℂ) = pathDet (t : ℂ) k
  | 0 => by simp [pathDet]
  | 1 => by simp [pathDet]
  | k + 2 => by
      simp only [pathDet, Complex.ofReal_sub, Complex.ofReal_mul]
      rw [pathDet_cast_complex t (k + 1), pathDet_cast_complex t k]

private lemma exp_add_exp_neg (θ : ℝ) :
    Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) = (2 * Real.cos θ : ℝ) := by
  have h1 : Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm]; exact Complex.exp_mul_I (θ : ℂ) |>.trans (by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re])
  have h2 : Complex.exp (-(Complex.I * θ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(Complex.I * θ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I]
    simp [Real.cos_neg, Real.sin_neg]; ring
  rw [h1, h2]; push_cast; ring

private lemma star_det_zero_of_geom {b : ℕ} (θ : ℝ)
    (hgeom : (Complex.exp (2 * Complex.I * θ) + 1) * geomSum (Complex.exp (2 * Complex.I * θ)) (b + 3) -
      Complex.exp (2 * Complex.I * θ) * geomSum (Complex.exp (2 * Complex.I * θ)) 2 *
        geomSum (Complex.exp (2 * Complex.I * θ)) b = 0) :
    (2 * Real.cos θ) * pathDet (2 * Real.cos θ) (b + 3) -
      pathDet (2 * Real.cos θ) 2 * pathDet (2 * Real.cos θ) b = 0 := by
  apply Complex.ofReal_injective
  push_cast
  rw [pathDet_cast_complex, pathDet_cast_complex, pathDet_cast_complex]
  set z : ℂ := Complex.exp (Complex.I * θ)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hsum : z + z⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [show z⁻¹ = Complex.exp (-(Complex.I * θ)) from (Complex.exp_neg _).symm]
    exact exp_add_exp_neg θ
  have hz2 : z ^ 2 = Complex.exp (2 * Complex.I * θ) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  rw [show (2 : ℂ) * Complex.cos (θ : ℂ) = ((2 * Real.cos θ : ℝ) : ℂ) by rw [← Complex.ofReal_cos]; push_cast; ring,
    show ((2 * Real.cos θ : ℝ) : ℂ) = z + z⁻¹ from hsum.symm]
  have hmul : z ^ (b + 4) * ((z + z⁻¹) * pathDet (z + z⁻¹) (b + 3) -
      pathDet (z + z⁻¹) 2 * pathDet (z + z⁻¹) b) = 0 := by
    have hzz : z * (z + z⁻¹) = z ^ 2 + 1 := by field_simp [hz]
    calc z ^ (b + 4) * ((z + z⁻¹) * pathDet (z + z⁻¹) (b + 3) -
            pathDet (z + z⁻¹) 2 * pathDet (z + z⁻¹) b)
        = (z * (z + z⁻¹)) * (z ^ (b + 3) * pathDet (z + z⁻¹) (b + 3)) -
          z ^ 2 * (z ^ 2 * pathDet (z + z⁻¹) 2) * (z ^ b * pathDet (z + z⁻¹) b) := by ring
      _ = (z ^ 2 + 1) * geomSum (z ^ 2) (b + 3) -
          z ^ 2 * geomSum (z ^ 2) 2 * geomSum (z ^ 2) b := by
          rw [hzz, pow_mul_pathDet_eq_geomSum hz, pow_mul_pathDet_eq_geomSum hz,
            pow_mul_pathDet_eq_geomSum hz]
      _ = 0 := by rw [hz2]; exact hgeom
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hz)

private lemma exp_pi_mul_I_odd (m : ℕ) (hodd : Odd m) :
    Complex.exp ((m : ℂ) * Real.pi * Complex.I) = -1 := by
  rcases hodd with ⟨k, rfl⟩
  push_cast
  rw [show ((2 * (k : ℂ) + 1) * Real.pi * Complex.I) =
      Real.pi * Complex.I + (k : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma exp_mul_I_ne_neg_one_of_cos {x : ℝ} (h : Real.cos x ≠ -1) :
    Complex.exp ((x : ℂ) * Complex.I) ≠ -1 := by
  intro heq
  apply h
  have := congrArg Complex.re heq
  simpa [Complex.exp_ofReal_mul_I_re] using this

private lemma cos_pi_div_three_ne_neg_one (m : ℕ) (h : m % 6 = 1 ∨ m % 6 = 5) :
    Real.cos ((m : ℝ) * Real.pi / 3) ≠ -1 := by
  set q : ℕ := m / 6
  have hm : m = 6 * q + m % 6 := (Nat.div_add_mod m 6).symm
  rcases h with hr | hr
  · rw [hm, hr]; push_cast
    rw [show (6 * (q : ℝ) + 1) * Real.pi / 3 = Real.pi / 3 + (q : ℕ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_three]
    norm_num
  · rw [hm, hr]; push_cast
    rw [show (6 * (q : ℝ) + 5) * Real.pi / 3 = -(Real.pi / 3) + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi_div_three]
    norm_num

private lemma det_starMat_cos_E6 (m : ℕ) (hm : m ∈ ({1, 5, 7, 11} : Finset ℕ)) :
    (2 * Real.cos (m * Real.pi / 12)) * pathDet (2 * Real.cos (m * Real.pi / 12)) 5 -
      pathDet (2 * Real.cos (m * Real.pi / 12)) 2 * pathDet (2 * Real.cos (m * Real.pi / 12)) 2 = 0 := by
  apply star_det_zero_of_geom
  push_cast
  set w : ℂ := Complex.exp (2 * Complex.I * ((m : ℂ) * Real.pi / 12))
  have hodd : Odd m := by fin_cases hm <;> decide
  have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by fin_cases hm <;> decide
  have hw6 : w ^ 6 = -1 := by
    rw [← Complex.exp_nat_mul, show (6 : ℕ) * (2 * Complex.I * (m * Real.pi / 12)) =
      (m : ℂ) * Real.pi * Complex.I by push_cast; ring]
    exact exp_pi_mul_I_odd m hodd
  have hw2 : w ^ 2 ≠ -1 := by
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (2 * Complex.I * (m * Real.pi / 12)) =
      (((m : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact exp_mul_I_ne_neg_one_of_cos (cos_pi_div_three_ne_neg_one m hm6)
  have hphi : w ^ 4 - w ^ 2 + 1 = 0 := by
    have hfac : (w ^ 2 + 1) * (w ^ 4 - w ^ 2 + 1) = 0 := by linear_combination hw6
    exact (mul_eq_zero.mp hfac).resolve_left (fun h => hw2 (eq_neg_of_add_eq_zero_left h))
  simp only [geomSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  linear_combination (w ^ 2 + w + 1) * hphi

private lemma det_starMat_cos_E7 (m : ℕ) (hm : m ∈ ({1, 5, 7, 11, 13, 17} : Finset ℕ)) :
    (2 * Real.cos (m * Real.pi / 18)) * pathDet (2 * Real.cos (m * Real.pi / 18)) 6 -
      pathDet (2 * Real.cos (m * Real.pi / 18)) 2 * pathDet (2 * Real.cos (m * Real.pi / 18)) 3 = 0 := by
  apply star_det_zero_of_geom
  push_cast
  set w : ℂ := Complex.exp (2 * Complex.I * ((m : ℂ) * Real.pi / 18))
  have hodd : Odd m := by fin_cases hm <;> decide
  have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by fin_cases hm <;> decide
  have hw9 : w ^ 9 = -1 := by
    rw [← Complex.exp_nat_mul, show (9 : ℕ) * (2 * Complex.I * (m * Real.pi / 18)) =
      (m : ℂ) * Real.pi * Complex.I by push_cast; ring]
    exact exp_pi_mul_I_odd m hodd
  have hw3 : w ^ 3 ≠ -1 := by
    rw [← Complex.exp_nat_mul, show (3 : ℕ) * (2 * Complex.I * (m * Real.pi / 18)) =
      (((m : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact exp_mul_I_ne_neg_one_of_cos (cos_pi_div_three_ne_neg_one m hm6)
  have hphi : w ^ 6 - w ^ 3 + 1 = 0 := by
    have hfac : (w ^ 3 + 1) * (w ^ 6 - w ^ 3 + 1) = 0 := by linear_combination hw9
    exact (mul_eq_zero.mp hfac).resolve_left (fun h => hw3 (eq_neg_of_add_eq_zero_left h))
  simp only [geomSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  linear_combination (w + 1) * hphi

private lemma cos_pi_div_five_ne_neg_one (m : ℕ)
    (hmod : m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9) :
    Real.cos ((m : ℝ) * Real.pi / 5) ≠ -1 := by
  have hm10 : m = 10 * (m / 10) + m % 10 := (Nat.div_add_mod m 10).symm
  rw [hm10]
  intro hc
  have hcos_ne : ∀ r : ℕ, r = 1 ∨ r = 3 ∨ r = 7 ∨ r = 9 →
      Real.cos ((r : ℝ) * Real.pi / 5) ≠ -1 := fun r hr => by
    have hpos : 0 < (r : ℝ) * Real.pi / 5 := by
      have hp := Real.pi_pos; rcases hr with rfl | rfl | rfl | rfl <;> norm_num <;> linarith
    have hlt : (r : ℝ) * Real.pi / 5 < 2 * Real.pi := by
      have hp := Real.pi_pos; rcases hr with rfl | rfl | rfl | rfl <;> norm_num <;> linarith
    have hne_pi : (r : ℝ) * Real.pi / 5 ≠ Real.pi := by
      have hp := Real.pi_pos; rcases hr with rfl | rfl | rfl | rfl <;> norm_num <;> linarith
    intro hcr
    by_cases hle : (r : ℝ) * Real.pi / 5 ≤ Real.pi
    · exact hne_pi (Real.strictAntiOn_cos.injOn ⟨hpos.le, hle⟩ ⟨Real.pi_pos.le, le_rfl⟩ (hcr.trans Real.cos_pi.symm))
    · have h2 : Real.cos (2 * Real.pi - (r : ℝ) * Real.pi / 5) = -1 := by
        rw [show 2 * Real.pi - (r : ℝ) * Real.pi / 5 = -((r : ℝ) * Real.pi / 5) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_neg, hcr]
      have := Real.strictAntiOn_cos.injOn ⟨by linarith, by linarith⟩ ⟨Real.pi_pos.le, le_rfl⟩ (h2.trans Real.cos_pi.symm)
      exact hne_pi (by linarith)
  apply hcos_ne (m % 10) hmod
  push_cast at hc ⊢
  rw [show (10 * ((m / 10 : ℕ) : ℝ) + (m % 10 : ℕ)) * Real.pi / 5 =
    ((m % 10 : ℕ) : ℝ) * Real.pi / 5 + ((m / 10 : ℕ) : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi] at hc
  exact hc

private lemma det_starMat_cos_E8 (m : ℕ) (hm : m ∈ expsE8) :
    (2 * Real.cos (m * Real.pi / 30)) * pathDet (2 * Real.cos (m * Real.pi / 30)) 7 -
      pathDet (2 * Real.cos (m * Real.pi / 30)) 2 * pathDet (2 * Real.cos (m * Real.pi / 30)) 4 = 0 := by
  apply star_det_zero_of_geom
  push_cast
  set w : ℂ := Complex.exp (2 * Complex.I * ((m : ℂ) * Real.pi / 30))
  have hodd : Odd m := by fin_cases hm <;> decide
  have hw15 : w ^ 15 = -1 := by
    rw [← Complex.exp_nat_mul, show (15 : ℕ) * (2 * Complex.I * (m * Real.pi / 30)) =
      (m : ℂ) * Real.pi * Complex.I by push_cast; ring]
    exact exp_pi_mul_I_odd m hodd
  have hw5 : w ^ 5 ≠ -1 := by
    rw [← Complex.exp_nat_mul, show (5 : ℕ) * (2 * Complex.I * (m * Real.pi / 30)) =
      (((m : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact exp_mul_I_ne_neg_one_of_cos (cos_pi_div_three_ne_neg_one m (by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
  have hw3 : w ^ 3 ≠ -1 := by
    rw [← Complex.exp_nat_mul, show (3 : ℕ) * (2 * Complex.I * (m * Real.pi / 30)) =
      (((m : ℝ) * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply exp_mul_I_ne_neg_one_of_cos
    exact cos_pi_div_five_ne_neg_one m (by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h10 : w ^ 10 - w ^ 5 + 1 = 0 := by
    have hfac : (w ^ 5 + 1) * (w ^ 10 - w ^ 5 + 1) = 0 := by linear_combination hw15
    exact (mul_eq_zero.mp hfac).resolve_left (fun h => hw5 (eq_neg_of_add_eq_zero_left h))
  have hw2 : w ^ 2 - w + 1 ≠ 0 := fun h => hw3 (by linear_combination (w + 1) * h)
  have hphi : w ^ 8 + w ^ 7 - w ^ 5 - w ^ 4 - w ^ 3 + w + 1 = 0 := by
    have hfac : (w ^ 2 - w + 1) * (w ^ 8 + w ^ 7 - w ^ 5 - w ^ 4 - w ^ 3 + w + 1) = 0 := by
      linear_combination h10
    exact (mul_eq_zero.mp hfac).resolve_left hw2
  simp only [geomSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  linear_combination hphi

private lemma pathDet_two_cos_mul_sin (θ : ℝ) :
    ∀ k : ℕ, pathDet (2 * Real.cos θ) k * Real.sin θ = Real.sin ((k + 1 : ℕ) * θ)
  | 0 => by simp [pathDet]
  | 1 => by
      simp only [pathDet, Nat.cast_ofNat, one_add_one_eq_two]
      rw [Real.sin_two_mul]; ring
  | k + 2 => by
      have ih1 := pathDet_two_cos_mul_sin θ (k + 1)
      have ih0 := pathDet_two_cos_mul_sin θ k
      change (2 * Real.cos θ * pathDet (2 * Real.cos θ) (k + 1) - pathDet (2 * Real.cos θ) k) *
        Real.sin θ = Real.sin ((k + 3 : ℕ) * θ)
      have h1 := Real.sin_add ((k + 2 : ℕ) * θ) θ
      have h2 := Real.sin_sub ((k + 2 : ℕ) * θ) θ
      have hs : 2 * Real.cos θ * Real.sin ((k + 2 : ℕ) * θ) =
          Real.sin ((k + 3 : ℕ) * θ) + Real.sin ((k + 1 : ℕ) * θ) := by
        rw [show ((k + 2 : ℕ) : ℝ) * θ + θ = ((k + 3 : ℕ) : ℝ) * θ by push_cast; ring] at h1
        rw [show ((k + 2 : ℕ) : ℝ) * θ - θ = ((k + 1 : ℕ) : ℝ) * θ by push_cast; ring] at h2
        linarith
      rw [sub_mul, mul_assoc, ih1, ih0]
      have e1 : (k + 1 + 1 : ℕ) = k + 2 := by omega
      rw [e1]; linarith

private lemma sin_nat_mul_pi_div_ne_zero (c m h : ℕ) (hh : 0 < h) (hnd : ¬ h ∣ c * m) :
    Real.sin ((c : ℝ) * ((m : ℝ) * Real.pi / h)) ≠ 0 := by
  intro hs
  rw [Real.sin_eq_zero_iff] at hs
  rcases hs with ⟨k, hk⟩
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have heq : (c * m : ℤ) = k * (h : ℤ) := by
    have : ((c * m : ℤ) : ℝ) = (k * (h : ℤ) : ℝ) := by
      push_cast
      field_simp [hh', hpi] at hk
      linarith
    exact_mod_cast this
  have hd : (h : ℤ) ∣ (c * m : ℤ) := ⟨k, by linarith⟩
  exact hnd (by exact_mod_cast hd)

private lemma pathDet_two_cos_ne_zero (k m h : ℕ) (hh : 0 < h) (hnd : ¬ h ∣ (k + 1) * m) :
    pathDet (2 * Real.cos ((m : ℝ) * Real.pi / h)) k ≠ 0 := by
  intro hz
  have hmul := pathDet_two_cos_mul_sin ((m : ℝ) * Real.pi / h) k
  rw [hz, zero_mul] at hmul
  exact sin_nat_mul_pi_div_ne_zero (k + 1) m h hh hnd hmul.symm

private lemma starPolyVec_ne_zero (b m h : ℕ) (hh : 0 < h)
    (h1 : ¬ h ∣ 2 * m) (h2 : ¬ h ∣ 3 * m) (hb : ¬ h ∣ (b + 1) * m) :
    starPolyVec (2 * Real.cos ((m : ℝ) * Real.pi / h)) b ≠ 0 := by
  intro hz
  have h2z := congrFun hz ⟨2, by omega⟩
  simp only [starPolyVec, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    ↓reduceIte, Pi.zero_apply] at h2z
  have hp2 := pathDet_two_cos_ne_zero 2 m h hh h2
  have hpb := pathDet_two_cos_ne_zero b m h hh hb
  have hp1 := pathDet_two_cos_ne_zero 1 m h hh h1
  exact mul_ne_zero (mul_ne_zero hp2 hpb) hp1 h2z

private lemma bipartFlip_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (plus : Fin n → Bool)
    (hdiag : ∀ i : Fin n, A i i = 2)
    (hbip : ∀ i j : Fin n, plus i = plus j → i ≠ j → A i j = 0)
    (v : Fin n → ℝ) (lam : ℝ) (hv : (cartanR A).mulVec v = lam • v) :
    (cartanR A).mulVec (bipartFlip plus v) = (4 - lam) • bipartFlip plus v := by
  ext i
  have hi := congrFun hv i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, bipartFlip] at hi ⊢
  set s : ℝ := if plus i then 1 else -1
  have hterm : ∀ j : Fin n, cartanR A i j * (if plus j then v j else -v j) =
      (if i = j then 4 * s * v i else 0) - s * (cartanR A i j * v j) := by
    intro j
    by_cases hij : i = j
    · subst hij
      have hd : cartanR A i i = 2 := by simp [cartanR, hdiag i]
      rw [hd]; simp only [↓reduceIte, s]; by_cases hpi : plus i <;> simp [hpi] <;> ring
    · simp only [hij, ↓reduceIte, zero_sub]
      by_cases hp : plus i = plus j
      · have hz : cartanR A i j = 0 := by simp [cartanR, hbip i j hp hij]
        rw [hz]; ring
      · simp only [s]; cases hi' : plus i <;> cases hj' : plus j <;> simp_all <;> ring
  calc ∑ j : Fin n, cartanR A i j * (if plus j then v j else -v j)
      = (∑ j : Fin n, if i = j then 4 * s * v i else 0) -
        s * ∑ j : Fin n, cartanR A i j * v j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => hterm j
    _ = 4 * s * v i - s * (lam * v i) := by rw [hi]; simp
    _ = (4 - lam) * (if plus i then v i else -v i) := by simp only [s]; by_cases hpi : plus i <;> simp [hpi] <;> ring

private lemma symm_eig_orth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Aᵀ = A)
    (v₁ v₂ : Fin n → ℝ) (l₁ l₂ : ℝ) (hl : l₁ ≠ l₂)
    (h1 : (cartanR A).mulVec v₁ = l₁ • v₁) (h2 : (cartanR A).mulVec v₂ = l₂ • v₂) :
    dotProduct v₁ v₂ = 0 := by
  have hsym : (cartanR A)ᵀ = cartanR A := by
    ext i j; have := congrFun (congrFun hA i) j; simpa [cartanR] using this
  have heq : l₁ * dotProduct v₁ v₂ = l₂ * dotProduct v₁ v₂ := by
    calc l₁ * dotProduct v₁ v₂
        = dotProduct (l₁ • v₁) v₂ := by rw [smul_dotProduct, smul_eq_mul]
      _ = dotProduct ((cartanR A).mulVec v₁) v₂ := by rw [h1]
      _ = dotProduct v₁ ((cartanR A).mulVec v₂) := by
          simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hij : cartanR A i j = cartanR A j i := by
            have := congrFun (congrFun hsym j) i; simpa using this
          rw [hij]; ring
      _ = dotProduct v₁ (l₂ • v₂) := by rw [h2]
      _ = l₂ * dotProduct v₁ v₂ := by rw [dotProduct_smul, smul_eq_mul]
  have hzero : (l₁ - l₂) * dotProduct v₁ v₂ = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hl)

private lemma deg_eig_E6_4 :
    (cartanR cartanE6).mulVec ![1, 1, 0, -1, -1, 0] =
      (2 - 2 * Real.cos ((4 : ℕ) * Real.pi / 12)) • ![1, 1, 0, -1, -1, 0] := by
  have hc : Real.cos (((4 : ℕ) : ℝ) * Real.pi / 12) = 1 / 2 := by
    rw [show ((4 : ℕ) : ℝ) * Real.pi / 12 = Real.pi / 3 by push_cast; ring, Real.cos_pi_div_three]
  rw [hc]; ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, cartanR, cartanE6] <;> norm_num

private lemma deg_eig_E6_8 :
    (cartanR cartanE6).mulVec ![1, -1, 0, 1, -1, 0] =
      (2 - 2 * Real.cos ((8 : ℕ) * Real.pi / 12)) • ![1, -1, 0, 1, -1, 0] := by
  have hc : Real.cos (((8 : ℕ) : ℝ) * Real.pi / 12) = -1 / 2 := by
    rw [show ((8 : ℕ) : ℝ) * Real.pi / 12 = Real.pi - Real.pi / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  rw [hc]; ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, cartanR, cartanE6] <;> norm_num

private lemma deg_eig_E7_9 :
    (cartanR cartanE7).mulVec ![0, 0, 0, 1, 0, -1, -1] =
      (2 - 2 * Real.cos ((9 : ℕ) * Real.pi / 18)) • ![0, 0, 0, 1, 0, -1, -1] := by
  have hc : Real.cos (((9 : ℕ) : ℝ) * Real.pi / 18) = 0 := by
    rw [show ((9 : ℕ) : ℝ) * Real.pi / 18 = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
  rw [hc]; ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, cartanR, cartanE7] <;> norm_num

private lemma eig_E6_exists :
    ∀ m ∈ expsE6, ∃ v : Fin 6 → ℝ, v ≠ 0 ∧
      (cartanR cartanE6).mulVec v = (2 - 2 * Real.cos (m * Real.pi / 12)) • v := by
  intro m hm
  by_cases h4 : m = 4
  · subst h4; exact ⟨![1, 1, 0, -1, -1, 0], by intro h; have := congrFun h 0; norm_num at this, deg_eig_E6_4⟩
  · by_cases h8 : m = 8
    · subst h8; exact ⟨![1, -1, 0, 1, -1, 0], by intro h; have := congrFun h 0; norm_num at this, deg_eig_E6_8⟩
    · have hm' : m ∈ ({1, 5, 7, 11} : Finset ℕ) := by change m ∈ ({1, 4, 5, 7, 8, 11} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
      exact ⟨starPolyVec (2 * Real.cos (m * Real.pi / 12)) 2,
        starPolyVec_ne_zero 2 m 12 (by omega) (by fin_cases hm' <;> decide)
          (by fin_cases hm' <;> decide) (by fin_cases hm' <;> decide),
        star_cartan_eig_of_det_eq_zero (by omega) cartanE6 _ cartanR_E6_eq_starMat (det_starMat_cos_E6 m hm')⟩

private lemma eig_E7_exists :
    ∀ m ∈ expsE7, ∃ v : Fin 7 → ℝ, v ≠ 0 ∧
      (cartanR cartanE7).mulVec v = (2 - 2 * Real.cos (m * Real.pi / 18)) • v := by
  intro m hm
  by_cases h9 : m = 9
  · subst h9; exact ⟨![0, 0, 0, 1, 0, -1, -1], by intro h; have := congrFun h 3; simp at this, deg_eig_E7_9⟩
  · have hm' : m ∈ ({1, 5, 7, 11, 13, 17} : Finset ℕ) := by change m ∈ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
    exact ⟨starPolyVec (2 * Real.cos (m * Real.pi / 18)) 3,
      starPolyVec_ne_zero 3 m 18 (by omega) (by fin_cases hm' <;> decide)
        (by fin_cases hm' <;> decide) (by fin_cases hm' <;> decide),
      star_cartan_eig_of_det_eq_zero (by omega) cartanE7 _ cartanR_E7_eq_starMat (det_starMat_cos_E7 m hm')⟩

private lemma eig_E8_exists :
    ∀ m ∈ expsE8, ∃ v : Fin 8 → ℝ, v ≠ 0 ∧
      (cartanR cartanE8).mulVec v = (2 - 2 * Real.cos (m * Real.pi / 30)) • v := by
  intro m hm
  exact ⟨starPolyVec (2 * Real.cos (m * Real.pi / 30)) 4,
    starPolyVec_ne_zero 4 m 30 (by omega) (by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      (by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
    star_cartan_eig_of_det_eq_zero (by omega) cartanE8 _ cartanR_E8_eq_starMat (det_starMat_cos_E8 m hm)⟩

private lemma eig_cos_inj (h : ℕ) (hh : 0 < h) :
    Set.InjOn (fun m : ℕ => 2 - 2 * Real.cos (m * Real.pi / h)) { m : ℕ | m ≤ h } := by
  intro a ha b hb heq
  have hcos : Real.cos (a * Real.pi / h) = Real.cos (b * Real.pi / h) := by linarith
  have h1 : (a : ℝ) * Real.pi / h ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr hh)]
    nlinarith [Real.pi_pos, show (a : ℝ) ≤ h by exact_mod_cast ha]
  have h2 : (b : ℝ) * Real.pi / h ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr hh)]
    nlinarith [Real.pi_pos, show (b : ℝ) ≤ h by exact_mod_cast hb]
  have he : (a : ℝ) * Real.pi / h = (b : ℝ) * Real.pi / h :=
    Real.strictAntiOn_cos.injOn h1 h2 hcos
  have hmul : (a : ℝ) = b := by
    have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    field_simp at he; exact he
  exact_mod_cast hmul

private lemma real_spec_E678 :
    ((cartanR cartanE6).charpoly =
        ∏ m ∈ expsE6, (X - C (2 - 2 * Real.cos (m * Real.pi / 12))) ∧
     (cartanR cartanE7).charpoly =
        ∏ m ∈ expsE7, (X - C (2 - 2 * Real.cos (m * Real.pi / 18))) ∧
     (cartanR cartanE8).charpoly =
        ∏ m ∈ expsE8, (X - C (2 - 2 * Real.cos (m * Real.pi / 30)))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact charpoly_eq_prod_of_distinct_eigenvecs (cartanR cartanE6) expsE6 _ (by decide)
      ((eig_cos_inj 12 (by omega)).mono (fun m hm => by change m ∈ ({1, 4, 5, 7, 8, 11} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) eig_E6_exists
  · exact charpoly_eq_prod_of_distinct_eigenvecs (cartanR cartanE7) expsE7 _ (by decide)
      ((eig_cos_inj 18 (by omega)).mono (fun m hm => by change m ∈ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) eig_E7_exists
  · exact charpoly_eq_prod_of_distinct_eigenvecs (cartanR cartanE8) expsE8 _ (by decide)
      ((eig_cos_inj 30 (by omega)).mono (fun m hm => by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) eig_E8_exists


private lemma poly_eq_prod_of_distinct_roots {K : Type} [Field K] {p : K[X]} (s : Finset ℕ) (f : ℕ → K)
    (hmon : p.Monic) (hdeg : p.natDegree = s.card)
    (hinj : Set.InjOn f (s : Set ℕ))
    (hroot : ∀ m ∈ s, p.IsRoot (f m)) :
    p = ∏ m ∈ s, (X - C (f m)) := by
  have hdvd : (∏ m ∈ s, (X - C (f m))) ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ (fun m hm => dvd_iff_isRoot.mpr (hroot m hm))
    intro a ha b hb hab
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr fun heq => hab (hinj ha hb heq)))
  have hmon1 : (∏ m ∈ s, (X - C (f m))).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hdeg1 : (∏ m ∈ s, (X - C (f m))).natDegree = s.card := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [natDegree_X_sub_C]
  rcases hdvd with ⟨q, hq⟩
  have hqne : q ≠ 0 := fun h => hmon.ne_zero (by rw [hq, h, mul_zero])
  have hqdeg : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul hmon1.ne_zero hqne, hdeg1, hdeg] at this
    omega
  rw [eq_C_of_natDegree_eq_zero hqdeg] at hq
  have hlc : q.coeff 0 = 1 := by
    have := congrArg leadingCoeff hq
    rw [hmon.leadingCoeff, leadingCoeff_mul, hmon1.leadingCoeff, one_mul, leadingCoeff_C] at this
    exact this.symm
  rw [hq, hlc, map_one, mul_one]


private lemma charpoly_E7_eq :
    cartanE7.charpoly =
      X ^ 7 - 14 * X ^ 6 + 78 * X ^ 5 - 220 * X ^ 4 + 329 * X ^ 3 - 246 * X ^ 2 + 73 * X - 2 := by
  have hm : cartanE7.charpoly.map (Int.castRingHom ℝ) =
      (X ^ 7 - 14 * X ^ 6 + 78 * X ^ 5 - 220 * X ^ 4 + 329 * X ^ 3 - 246 * X ^ 2 + 73 * X - 2 : ℤ[X]).map (Int.castRingHom ℝ) := by
    rw [← Matrix.charpoly_map cartanE7 (Int.castRingHom ℝ), real_spec_E678.2.1]
    symm
    refine poly_eq_prod_of_distinct_roots expsE7 _ ?_ ?_
      ((eig_cos_inj 18 (by norm_num)).mono (fun m hm => by
        change m ∈ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) ?_
    · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat]
      monicity!
    · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat]
      compute_degree!
    · intro m hm
      simp only [IsRoot.def, eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
      by_cases h9 : m = 9
      · subst h9
        have hc : Real.cos (((9 : ℕ) : ℝ) * Real.pi / 18) = 0 := by
          rw [show ((9 : ℕ) : ℝ) * Real.pi / 18 = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
        rw [hc]; norm_num
      · have hm' : m ∈ ({1, 5, 7, 11, 13, 17} : Finset ℕ) := by
          change m ∈ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
        set t : ℝ := 2 * Real.cos ((m : ℝ) * Real.pi / 18)
        have hdet := det_starMat_cos_E7 m hm'
        change t * pathDet t 6 - pathDet t 2 * pathDet t 3 = 0 at hdet
        have hrel : (2 - t) ^ 7 - 14 * (2 - t) ^ 6 + 78 * (2 - t) ^ 5 - 220 * (2 - t) ^ 4 +
            329 * (2 - t) ^ 3 - 246 * (2 - t) ^ 2 + 73 * (2 - t) - 2 =
            -(t * pathDet t 6 - pathDet t 2 * pathDet t 3) := by
          simp only [pathDet]; ring
        rw [show 2 - 2 * Real.cos ((m : ℝ) * Real.pi / 18) = 2 - t by rfl, hrel, hdet, neg_zero]
  exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective hm

private lemma charpoly_E8_eq :
    cartanE8.charpoly =
      X ^ 8 - 16 * X ^ 7 + 105 * X ^ 6 - 364 * X ^ 5 + 714 * X ^ 4 - 784 * X ^ 3 + 440 * X ^ 2 - 96 * X + 1 := by
  have hm : cartanE8.charpoly.map (Int.castRingHom ℝ) =
      (X ^ 8 - 16 * X ^ 7 + 105 * X ^ 6 - 364 * X ^ 5 + 714 * X ^ 4 - 784 * X ^ 3 + 440 * X ^ 2 - 96 * X + 1 : ℤ[X]).map (Int.castRingHom ℝ) := by
    rw [← Matrix.charpoly_map cartanE8 (Int.castRingHom ℝ), real_spec_E678.2.2]
    symm
    refine poly_eq_prod_of_distinct_roots expsE8 _ ?_ ?_
      ((eig_cos_inj 30 (by norm_num)).mono (fun m hm => by
        change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) ?_
    · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
      monicity!
    · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
      compute_degree!
    · intro m hm
      simp only [IsRoot.def, eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat, Polynomial.eval₂_one]
      set t : ℝ := 2 * Real.cos ((m : ℝ) * Real.pi / 30)
      have hdet := det_starMat_cos_E8 m hm
      change t * pathDet t 7 - pathDet t 2 * pathDet t 4 = 0 at hdet
      have hrel : (2 - t) ^ 8 - 16 * (2 - t) ^ 7 + 105 * (2 - t) ^ 6 - 364 * (2 - t) ^ 5 +
          714 * (2 - t) ^ 4 - 784 * (2 - t) ^ 3 + 440 * (2 - t) ^ 2 - 96 * (2 - t) + 1 =
          t * pathDet t 7 - pathDet t 2 * pathDet t 4 := by
        simp only [pathDet]; ring
      rw [show 2 - 2 * Real.cos ((m : ℝ) * Real.pi / 30) = 2 - t by rfl, hrel, hdet]
  exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective hm

private lemma sq_zero_of_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : a + b ≤ 0) :
    a = 0 ∧ b = 0 :=
  ⟨by linarith, by linarith⟩

private lemma basic_E678 :
    (cartanE6ᵀ = cartanE6 ∧ cartanE6.trace = 12 ∧ cartanE6.det = 3 ∧
      ∀ v : Fin 6 → ℝ, v ≠ 0 → 0 < dotProduct v ((cartanR cartanE6).mulVec v)) ∧
    (cartanE7ᵀ = cartanE7 ∧ cartanE7.trace = 14 ∧ cartanE7.det = 2 ∧
      ∀ v : Fin 7 → ℝ, v ≠ 0 → 0 < dotProduct v ((cartanR cartanE7).mulVec v)) ∧
    (cartanE8ᵀ = cartanE8 ∧ cartanE8.trace = 16 ∧ cartanE8.det = 1 ∧
      ∀ v : Fin 8 → ℝ, v ≠ 0 → 0 < dotProduct v ((cartanR cartanE8).mulVec v)) := by
  refine ⟨⟨by decide, by decide, by rw [det_from_charpoly, charpoly_E6_eq]; norm_num, ?_⟩,
          ⟨by decide, by decide, by rw [det_from_charpoly, charpoly_E7_eq]; norm_num, ?_⟩,
          ⟨by decide, by decide, by rw [det_from_charpoly, charpoly_E8_eq]; norm_num, ?_⟩⟩
  · intro v hv
    have hq : dotProduct v ((cartanR cartanE6).mulVec v) =
        2 * (v 0 - v 1 / 2) ^ 2 + 3 / 2 * (v 1 - 2 / 3 * v 2) ^ 2 +
        4 / 3 * (v 2 - 3 / 4 * v 3 - 3 / 4 * v 5) ^ 2 +
        5 / 4 * (v 3 - 4 / 5 * v 4 - 3 / 5 * v 5) ^ 2 +
        6 / 5 * (v 4 - 1 / 2 * v 5) ^ 2 + 1 / 2 * (v 5) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_six, cartanR, cartanE6]; ring
    rw [hq]; by_contra hle; push_neg at hle
    have ⟨r01234, r5⟩ := sq_zero_of_le (by positivity) (by positivity) hle
    have ⟨r0123, r4⟩ := sq_zero_of_le (by positivity) (by positivity) r01234.le
    have ⟨r012, r3⟩ := sq_zero_of_le (by positivity) (by positivity) r0123.le
    have ⟨r01, r2⟩ := sq_zero_of_le (by positivity) (by positivity) r012.le
    have ⟨r0, r1⟩ := sq_zero_of_le (by positivity) (by positivity) r01.le
    have h5 : v 5 = 0 := sq_eq_zero_iff.mp (by linarith only [r5])
    have h4 : v 4 = 0 := by have := sq_eq_zero_iff.mp (show (v 4 - 1 / 2 * v 5) ^ 2 = 0 by linarith only [r4]); linarith only [this, h5]
    have h3 : v 3 = 0 := by have := sq_eq_zero_iff.mp (show (v 3 - 4 / 5 * v 4 - 3 / 5 * v 5) ^ 2 = 0 by linarith only [r3]); linarith only [this, h4, h5]
    have h2 : v 2 = 0 := by have := sq_eq_zero_iff.mp (show (v 2 - 3 / 4 * v 3 - 3 / 4 * v 5) ^ 2 = 0 by linarith only [r2]); linarith only [this, h3, h5]
    have h1 : v 1 = 0 := by have := sq_eq_zero_iff.mp (show (v 1 - 2 / 3 * v 2) ^ 2 = 0 by linarith only [r1]); linarith only [this, h2]
    have h0 : v 0 = 0 := by have := sq_eq_zero_iff.mp (show (v 0 - v 1 / 2) ^ 2 = 0 by linarith only [r0]); linarith only [this, h1]
    apply hv; ext i; fin_cases i <;> assumption
  · intro v hv
    have hq : dotProduct v ((cartanR cartanE7).mulVec v) =
        2 * (v 0 - v 1 / 2) ^ 2 + 3 / 2 * (v 1 - 2 / 3 * v 2) ^ 2 +
        4 / 3 * (v 2 - 3 / 4 * v 3 - 3 / 4 * v 6) ^ 2 +
        5 / 4 * (v 3 - 4 / 5 * v 4 - 3 / 5 * v 6) ^ 2 +
        6 / 5 * (v 4 - 5 / 6 * v 5 - 1 / 2 * v 6) ^ 2 +
        7 / 6 * (v 5 - 3 / 7 * v 6) ^ 2 + 2 / 7 * (v 6) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_seven, cartanR, cartanE7]; ring
    rw [hq]; by_contra hle; push_neg at hle
    have ⟨r012345, r6⟩ := sq_zero_of_le (by positivity) (by positivity) hle
    have ⟨r01234, r5⟩ := sq_zero_of_le (by positivity) (by positivity) r012345.le
    have ⟨r0123, r4⟩ := sq_zero_of_le (by positivity) (by positivity) r01234.le
    have ⟨r012, r3⟩ := sq_zero_of_le (by positivity) (by positivity) r0123.le
    have ⟨r01, r2⟩ := sq_zero_of_le (by positivity) (by positivity) r012.le
    have ⟨r0, r1⟩ := sq_zero_of_le (by positivity) (by positivity) r01.le
    have h6 : v 6 = 0 := sq_eq_zero_iff.mp (by linarith only [r6])
    have h5 : v 5 = 0 := by have := sq_eq_zero_iff.mp (show (v 5 - 3 / 7 * v 6) ^ 2 = 0 by linarith only [r5]); linarith only [this, h6]
    have h4 : v 4 = 0 := by have := sq_eq_zero_iff.mp (show (v 4 - 5 / 6 * v 5 - 1 / 2 * v 6) ^ 2 = 0 by linarith only [r4]); linarith only [this, h5, h6]
    have h3 : v 3 = 0 := by have := sq_eq_zero_iff.mp (show (v 3 - 4 / 5 * v 4 - 3 / 5 * v 6) ^ 2 = 0 by linarith only [r3]); linarith only [this, h4, h6]
    have h2 : v 2 = 0 := by have := sq_eq_zero_iff.mp (show (v 2 - 3 / 4 * v 3 - 3 / 4 * v 6) ^ 2 = 0 by linarith only [r2]); linarith only [this, h3, h6]
    have h1 : v 1 = 0 := by have := sq_eq_zero_iff.mp (show (v 1 - 2 / 3 * v 2) ^ 2 = 0 by linarith only [r1]); linarith only [this, h2]
    have h0 : v 0 = 0 := by have := sq_eq_zero_iff.mp (show (v 0 - v 1 / 2) ^ 2 = 0 by linarith only [r0]); linarith only [this, h1]
    apply hv; ext i; fin_cases i <;> assumption
  · intro v hv
    have hq : dotProduct v ((cartanR cartanE8).mulVec v) =
        2 * (v 0 - v 1 / 2) ^ 2 + 3 / 2 * (v 1 - 2 / 3 * v 2) ^ 2 +
        4 / 3 * (v 2 - 3 / 4 * v 3 - 3 / 4 * v 7) ^ 2 +
        5 / 4 * (v 3 - 4 / 5 * v 4 - 3 / 5 * v 7) ^ 2 +
        6 / 5 * (v 4 - 5 / 6 * v 5 - 1 / 2 * v 7) ^ 2 +
        7 / 6 * (v 5 - 6 / 7 * v 6 - 3 / 7 * v 7) ^ 2 +
        8 / 7 * (v 6 - 3 / 8 * v 7) ^ 2 + 1 / 8 * (v 7) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_eight, cartanR, cartanE8]; ring
    rw [hq]; by_contra hle; push_neg at hle
    have ⟨r0123456, r7⟩ := sq_zero_of_le (by positivity) (by positivity) hle
    have ⟨r012345, r6⟩ := sq_zero_of_le (by positivity) (by positivity) r0123456.le
    have ⟨r01234, r5⟩ := sq_zero_of_le (by positivity) (by positivity) r012345.le
    have ⟨r0123, r4⟩ := sq_zero_of_le (by positivity) (by positivity) r01234.le
    have ⟨r012, r3⟩ := sq_zero_of_le (by positivity) (by positivity) r0123.le
    have ⟨r01, r2⟩ := sq_zero_of_le (by positivity) (by positivity) r012.le
    have ⟨r0, r1⟩ := sq_zero_of_le (by positivity) (by positivity) r01.le
    have h7 : v 7 = 0 := sq_eq_zero_iff.mp (by linarith only [r7])
    have h6 : v 6 = 0 := by have := sq_eq_zero_iff.mp (show (v 6 - 3 / 8 * v 7) ^ 2 = 0 by linarith only [r6]); linarith only [this, h7]
    have h5 : v 5 = 0 := by have := sq_eq_zero_iff.mp (show (v 5 - 6 / 7 * v 6 - 3 / 7 * v 7) ^ 2 = 0 by linarith only [r5]); linarith only [this, h6, h7]
    have h4 : v 4 = 0 := by have := sq_eq_zero_iff.mp (show (v 4 - 5 / 6 * v 5 - 1 / 2 * v 7) ^ 2 = 0 by linarith only [r4]); linarith only [this, h5, h7]
    have h3 : v 3 = 0 := by have := sq_eq_zero_iff.mp (show (v 3 - 4 / 5 * v 4 - 3 / 5 * v 7) ^ 2 = 0 by linarith only [r3]); linarith only [this, h4, h7]
    have h2 : v 2 = 0 := by have := sq_eq_zero_iff.mp (show (v 2 - 3 / 4 * v 3 - 3 / 4 * v 7) ^ 2 = 0 by linarith only [r2]); linarith only [this, h3, h7]
    have h1 : v 1 = 0 := by have := sq_eq_zero_iff.mp (show (v 1 - 2 / 3 * v 2) ^ 2 = 0 by linarith only [r1]); linarith only [this, h2]
    have h0 : v 0 = 0 := by have := sq_eq_zero_iff.mp (show (v 0 - v 1 / 2) ^ 2 = 0 by linarith only [r0]); linarith only [this, h1]
    apply hv; ext i; fin_cases i <;> assumption

/-! ### Part 5: Universal bipartite Coxeter lifting, minimal orders, and Coxeter spectra -/

private lemma bipartCoxeter_lift (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (plus : Fin n → Bool)
    (hdiag : ∀ i : Fin n, A i i = 2)
    (hbip : ∀ i j : Fin n, plus i = plus j → i ≠ j → A i j = 0)
    (θ : ℝ) (v : Fin n → ℝ)
    (hv : (cartanR A).mulVec v = (2 - 2 * Real.cos θ) • v) :
    (matC (bipartCoxeter A plus)).mulVec (coxeterLift plus θ v) =
      Complex.exp (2 * Complex.I * θ) • coxeterLift plus θ v ∧
    (matC (bipartCoxeter A plus)).mulVec (coxeterLift plus (-θ) v) =
      Complex.exp (-2 * Complex.I * θ) • coxeterLift plus (-θ) v := by
  suffices hmain : ∀ (φ : ℝ), (cartanR A).mulVec v = (2 - 2 * Real.cos φ) • v →
      (matC (bipartCoxeter A plus)).mulVec (coxeterLift plus φ v) =
        Complex.exp (2 * Complex.I * φ) • coxeterLift plus φ v by
    refine ⟨hmain θ hv, ?_⟩
    have := hmain (-θ) (by rwa [Real.cos_neg])
    simpa [show 2 * Complex.I * ((-θ : ℝ) : ℂ) = -2 * Complex.I * (θ : ℂ) by push_cast; ring] using this
  intro φ hφ
  have hoff : ∀ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℂ) else -(A i j : ℂ)) * (v j : ℂ) =
      (2 * Real.cos φ : ℝ) * (v i : ℂ) := by
    intro i
    have hi := congrFun hφ i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, cartanR] at hi
    have hci : ∑ j : Fin n, (A i j : ℂ) * (v j : ℂ) = ((2 - 2 * Real.cos φ : ℝ) : ℂ) * (v i : ℂ) := by
      have := congrArg (Complex.ofReal) hi
      simpa [Complex.ofReal_sum] using this
    calc ∑ j : Fin n, (if j = i then (0 : ℂ) else -(A i j : ℂ)) * (v j : ℂ)
        = ∑ j : Fin n, ((if j = i then (2 : ℂ) else 0) - (A i j : ℂ)) * (v j : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp [hdiag j]
          · simp [hji]
      _ = (∑ j : Fin n, (if j = i then (2 : ℂ) else 0) * (v j : ℂ)) -
          ∑ j : Fin n, (A i j : ℂ) * (v j : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 2 * (v i : ℂ) - ((2 - 2 * Real.cos φ : ℝ) : ℂ) * (v i : ℂ) := by rw [hci]; simp
      _ = (2 * Real.cos φ : ℝ) * (v i : ℂ) := by push_cast; ring
  have hcos : ((2 * Real.cos φ : ℝ) : ℂ) =
      Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ)) := (exp_add_exp_neg φ).symm
  have hcm : (matC (reflPlus A (fun i => !plus i))).mulVec (coxeterLift plus φ v) =
      fun i => if plus i then (v i : ℂ) else Complex.exp (Complex.I * φ) * (v i : ℂ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, matC, Matrix.map_apply, reflPlus, coxeterLift,
      Int.coe_castRingHom]
    rcases (Bool.eq_false_or_eq_true (plus i)).symm with hpi | hpi
    · simp only [hpi, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have hterm : ∀ j : Fin n,
          ((if i = j then (-1 : ℤ) else -A i j : ℤ) : ℂ) *
            (if plus j = true then (v j : ℂ) else Complex.exp (-Complex.I * φ) * (v j : ℂ)) =
          (if j = i then -Complex.exp (-(Complex.I * φ)) * (v i : ℂ) else 0) +
          (if j = i then (0 : ℂ) else -(A i j : ℂ)) * (v j : ℂ) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [hpi, show -Complex.I * (φ : ℂ) = -(Complex.I * φ) by ring]
        · have hij : i ≠ j := Ne.symm hji
          rw [if_neg hij, if_neg hji, if_neg hji, zero_add, Int.cast_neg]
          rcases (Bool.eq_false_or_eq_true (plus j)).symm with hpj | hpj
          · simp [hpj, hbip i j (by rw [hpi, hpj]) hij]
          · simp [hpj]
      rw [show (∑ j : Fin n, ((if i = j then (-1 : ℤ) else -A i j : ℤ) : ℂ) *
            (if plus j = true then (v j : ℂ) else Complex.exp (-Complex.I * φ) * (v j : ℂ))) =
          (∑ j : Fin n, if j = i then -Complex.exp (-(Complex.I * φ)) * (v i : ℂ) else 0) +
            ∑ j : Fin n, (if j = i then (0 : ℂ) else -(A i j : ℂ)) * (v j : ℂ) by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => hterm j]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i), hoff i, hcos]; ring
    · simp only [hpi, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      have hterm : ∀ j : Fin n,
          ((if i = j then (1 : ℤ) else 0 : ℤ) : ℂ) *
            (if plus j = true then (v j : ℂ) else Complex.exp (-Complex.I * φ) * (v j : ℂ)) =
          if j = i then (v i : ℂ) else 0 := fun j => by
        by_cases hji : j = i
        · subst hji; simp [hpi]
        · rw [if_neg (Ne.symm hji), if_neg hji, Int.cast_zero, zero_mul]
      rw [show (∑ j : Fin n, ((if i = j then (1 : ℤ) else 0 : ℤ) : ℂ) *
            (if plus j = true then (v j : ℂ) else Complex.exp (-Complex.I * φ) * (v j : ℂ))) =
          ∑ j : Fin n, if j = i then (v i : ℂ) else 0 from
          Finset.sum_congr rfl fun j _ => hterm j]
      simp
  rw [bipartCoxeter, show matC (reflPlus A plus * reflPlus A (fun i => !plus i)) =
      matC (reflPlus A plus) * matC (reflPlus A (fun i => !plus i)) from
      (Int.castRingHom ℂ).mapMatrix.map_mul _ _, ← Matrix.mulVec_mulVec, hcm]
  ext i
  simp only [Matrix.mulVec, dotProduct, matC, Matrix.map_apply, reflPlus, coxeterLift,
    Pi.smul_apply, smul_eq_mul, Int.coe_castRingHom]
  rcases (Bool.eq_false_or_eq_true (plus i)).symm with hpi | hpi
  · simp only [hpi, Bool.false_eq_true, ↓reduceIte]
    have hterm : ∀ j : Fin n,
        ((if i = j then (1 : ℤ) else 0 : ℤ) : ℂ) *
          (if plus j = true then (v j : ℂ) else Complex.exp (Complex.I * φ) * (v j : ℂ)) =
        if j = i then Complex.exp (Complex.I * φ) * (v i : ℂ) else 0 := fun j => by
      by_cases hji : j = i
      · subst hji; simp [hpi]
      · rw [if_neg (Ne.symm hji), if_neg hji, Int.cast_zero, zero_mul]
    rw [show (∑ j : Fin n, ((if i = j then (1 : ℤ) else 0 : ℤ) : ℂ) *
          (if plus j = true then (v j : ℂ) else Complex.exp (Complex.I * φ) * (v j : ℂ))) =
        ∑ j : Fin n, if j = i then Complex.exp (Complex.I * φ) * (v i : ℂ) else 0 from
        Finset.sum_congr rfl fun j _ => hterm j]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i),
      show -Complex.I * (φ : ℂ) = -(Complex.I * φ) by ring, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  · simp only [hpi, ↓reduceIte]
    have hterm : ∀ j : Fin n,
        ((if i = j then (-1 : ℤ) else -A i j : ℤ) : ℂ) *
          (if plus j = true then (v j : ℂ) else Complex.exp (Complex.I * φ) * (v j : ℂ)) =
        (if j = i then -(v i : ℂ) else 0) +
        Complex.exp (Complex.I * φ) * ((if j = i then (0 : ℂ) else -(A i j : ℂ)) * (v j : ℂ)) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [hpi]
      · have hij : i ≠ j := Ne.symm hji
        rw [if_neg hij, if_neg hji, if_neg hji, zero_add, Int.cast_neg]
        rcases (Bool.eq_false_or_eq_true (plus j)).symm with hpj | hpj
        · simp [hpj]; ring
        · simp [hpj, hbip i j (by rw [hpi, hpj]) hij]
    rw [show (∑ j : Fin n, ((if i = j then (-1 : ℤ) else -A i j : ℤ) : ℂ) *
          (if plus j = true then (v j : ℂ) else Complex.exp (Complex.I * φ) * (v j : ℂ))) =
        (∑ j : Fin n, if j = i then -(v i : ℂ) else 0) +
          Complex.exp (Complex.I * φ) * ∑ j : Fin n, (if j = i then (0 : ℂ) else -(A i j : ℂ)) * (v j : ℂ) by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => hterm j]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i), hoff i, hcos]
    have h1 : Complex.exp (Complex.I * φ) * Complex.exp (-(Complex.I * φ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : Complex.exp (2 * Complex.I * φ) = Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * φ) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h2]; linear_combination (v i : ℂ) * h1

private lemma coxeterLift_ne_zero {n : ℕ} (plus : Fin n → Bool) (θ : ℝ) (v : Fin n → ℝ)
    (hv : v ≠ 0) : coxeterLift plus θ v ≠ 0 := by
  intro hz; apply hv; ext i
  have hi := congrFun hz i
  simp only [coxeterLift, Pi.zero_apply] at hi
  rcases (Bool.eq_false_or_eq_true (plus i)).symm with hpi | hpi
  · simp only [hpi, Bool.false_eq_true, ↓reduceIte] at hi
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (Complex.exp_ne_zero _))
  · simp only [hpi, ↓reduceIte] at hi
    exact Complex.ofReal_eq_zero.mp hi

private lemma exp_two_pi_I_div_inj (h : ℕ) (hh : 0 < h) :
    Set.InjOn (fun m : ℕ => Complex.exp (2 * Real.pi * Complex.I * m / h)) { m : ℕ | m < h } := by
  intro a ha b hb heq
  have h1 : Complex.exp ((((2 * Real.pi * ((a : ℝ) - b) / h : ℝ)) : ℂ) * Complex.I) = 1 := by
    have heq' : Complex.exp (2 * Real.pi * Complex.I * a / h) =
        Complex.exp (2 * Real.pi * Complex.I * b / h) := heq
    have : Complex.exp (2 * Real.pi * Complex.I * a / h) /
        Complex.exp (2 * Real.pi * Complex.I * b / h) = 1 := by
      rw [heq', div_self (Complex.exp_ne_zero _)]
    rw [← Complex.exp_sub] at this
    convert this using 2; push_cast; ring
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hki : ((a : ℝ) - b) = (k : ℝ) * h := by
    have hk' := hk
    rw [show (k : ℂ) * (2 * Real.pi * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hk'
    have h2 : (2 * Real.pi * ((a : ℝ) - b) / h) = (k : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk'
      simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using this
    field_simp [hh', hpi] at h2
    linarith
  have hk0 : k = 0 := by
    have hlt1 : (a : ℝ) - b < h := by
      have : (a : ℝ) < h := by exact_mod_cast ha
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith
    have hlt2 : -(h : ℝ) < (a : ℝ) - b := by
      have : (b : ℝ) < h := by exact_mod_cast hb
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      linarith
    have hklt : (k : ℝ) < 1 := by nlinarith [show (0 : ℝ) < h by exact_mod_cast hh]
    have hkgt : (-1 : ℝ) < k := by nlinarith [show (0 : ℝ) < h by exact_mod_cast hh]
    have : k < 1 := by exact_mod_cast hklt
    have : -1 < k := by exact_mod_cast hkgt
    omega
  rw [hk0] at hki
  have : (a : ℝ) = b := by simp at hki; linarith
  exact_mod_cast this

private lemma coxeter_order_of_charpoly_and_eig {n h : ℕ} (hh : 0 < h)
    (W : Matrix (Fin n) (Fin n) ℤ) (q : ℤ[X])
    (hdvd : W.charpoly * q = X ^ h - 1)
    (u : Fin n → ℂ) (hu : u ≠ 0)
    (heig : (matC W).mulVec u = Complex.exp (2 * Real.pi * Complex.I / h) • u) :
    W ^ h = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < h → W ^ k ≠ 1 := by
  constructor
  · have hch := Matrix.aeval_self_charpoly W
    have hzero : (Polynomial.aeval W) (X ^ h - 1 : ℤ[X]) = 0 := by
      rw [← hdvd, map_mul, hch, zero_mul]
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at hzero
    exact sub_eq_zero.mp hzero
  · intro k hk1 hkh hwk
    have hpow : ∀ r : ℕ, (matC W ^ r).mulVec u =
        (Complex.exp (2 * Real.pi * Complex.I / h)) ^ r • u := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih, smul_smul,
            ← pow_succ']
    have h1 : (matC W ^ k).mulVec u = u := by
      have : matC W ^ k = 1 := by
        change (Int.castRingHom ℂ).mapMatrix W ^ k = 1
        rw [← map_pow, hwk, map_one]
      rw [this, Matrix.one_mulVec]
    have hkpow := hpow k
    rw [h1] at hkpow
    have he1 : Complex.exp (2 * Real.pi * Complex.I * k / h) = 1 := by
      have hsub : ((Complex.exp (2 * Real.pi * Complex.I / h)) ^ k - 1) • u = 0 := by
        rw [sub_smul, one_smul, ← hkpow, sub_self]
      have hz := (smul_eq_zero.mp hsub).resolve_right hu
      have hpow_exp : (Complex.exp (2 * Real.pi * Complex.I / h)) ^ k =
          Complex.exp (2 * Real.pi * Complex.I * k / h) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [← hpow_exp]; exact sub_eq_zero.mp hz
    have heq := exp_two_pi_I_div_inj h hh (show k ∈ { m : ℕ | m < h } from hkh)
      (show 0 ∈ { m : ℕ | m < h } from hh) (by simpa using he1)
    omega

private lemma bipart_E6 : ∀ i j : Fin 6, plusE6 i = plusE6 j → i ≠ j → cartanE6 i j = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [plusE6, cartanE6]

private lemma bipart_E7 : ∀ i j : Fin 7, plusE7 i = plusE7 j → i ≠ j → cartanE7 i j = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [plusE7, cartanE7]

private lemma bipart_E8 : ∀ i j : Fin 8, plusE8 i = plusE8 j → i ≠ j → cartanE8 i j = 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [plusE8, cartanE8]

private lemma diag_E6 : ∀ i : Fin 6, cartanE6 i i = 2 := by intro i; fin_cases i <;> decide
private lemma diag_E7 : ∀ i : Fin 7, cartanE7 i i = 2 := by intro i; fin_cases i <;> decide
private lemma diag_E8 : ∀ i : Fin 8, cartanE8 i i = 2 := by intro i; fin_cases i <;> decide

private lemma coxeter_E6_facts :
    (bipartCoxeter cartanE6 plusE6) ^ 12 = 1 ∧
    (∀ k : ℕ, 1 ≤ k → k < 12 → (bipartCoxeter cartanE6 plusE6) ^ k ≠ 1) ∧
    (bipartCoxeter cartanE6 plusE6).charpoly = (X ^ 4 - X ^ 2 + 1) * (X ^ 2 + X + 1) ∧
    (matC (bipartCoxeter cartanE6 plusE6)).charpoly =
      ∏ m ∈ expsE6, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 12))) := by
  have heig : ∀ m ∈ expsE6, ∃ u : Fin 6 → ℂ, u ≠ 0 ∧
      (matC (bipartCoxeter cartanE6 plusE6)).mulVec u =
        Complex.exp (2 * Real.pi * Complex.I * m / 12) • u := by
    intro m hm
    rcases eig_E6_exists m hm with ⟨v, hv, hMv⟩
    have hl := (bipartCoxeter_lift 6 cartanE6 plusE6 diag_E6 bipart_E6
      (m * Real.pi / 12) v hMv).1
    refine ⟨coxeterLift plusE6 (m * Real.pi / 12) v, coxeterLift_ne_zero _ _ _ hv, ?_⟩
    convert hl using 2; push_cast; ring
  have hC : (matC (bipartCoxeter cartanE6 plusE6)).charpoly =
      ∏ m ∈ expsE6, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 12))) :=
    charpoly_eq_prod_of_distinct_eigenvecs _ expsE6 _ (by decide)
      ((exp_two_pi_I_div_inj 12 (by omega)).mono fun m hm => by change m ∈ ({1, 4, 5, 7, 8, 11} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) heig
  have hZ : (bipartCoxeter cartanE6 plusE6).charpoly = (X ^ 4 - X ^ 2 + 1) * (X ^ 2 + X + 1) := by
    apply charpoly_int_eq_of_map_complex
    rw [hC]
    have hp : (((X ^ 4 - X ^ 2 + 1) * (X ^ 2 + X + 1) : ℤ[X]).map (Int.castRingHom ℂ)) =
        ∏ m ∈ expsE6, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 12))) := by
      refine poly_eq_prod_of_distinct_roots expsE6 _ ?_ ?_
        ((exp_two_pi_I_div_inj 12 (by omega)).mono fun m hm => by change m ∈ ({1, 4, 5, 7, 8, 11} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide) ?_
      · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one]
        have : (X ^ 4 - X ^ 2 + 1 : ℂ[X]) * (X ^ 2 + X + 1) =
            X ^ 6 + X ^ 5 - X ^ 3 + X + 1 := by ring
        rw [this]; monicity!
      · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one]
        have : (X ^ 4 - X ^ 2 + 1 : ℂ[X]) * (X ^ 2 + X + 1) =
            X ^ 6 + X ^ 5 - X ^ 3 + X + 1 := by ring
        rw [this]; compute_degree!
      · intro m hm
        simp only [IsRoot.def, eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_add,
          Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
        set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / 12)
        by_cases h48 : m = 4 ∨ m = 8
        · rw [mul_eq_zero]; right
          have hw3 : w ^ 3 = 1 := by
            rw [← Complex.exp_nat_mul]
            rcases h48 with rfl | rfl
            · rw [show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((4 : ℕ) : ℂ) / 12) = 2 * Real.pi * Complex.I by push_cast; ring,
                Complex.exp_two_pi_mul_I]
            · rw [show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((8 : ℕ) : ℂ) / 12) = ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
                Complex.exp_nat_mul_two_pi_mul_I]
          have hw1 : w ≠ 1 := by
            have hinj := exp_two_pi_I_div_inj 12 (by norm_num)
            intro he
            have := hinj (show m ∈ { k : ℕ | k < 12 } by rcases h48 with rfl | rfl <;> norm_num)
              (show (0 : ℕ) ∈ { k : ℕ | k < 12 } by norm_num) (by simpa using he)
            rcases h48 with rfl | rfl <;> omega
          exact (mul_eq_zero.mp (show (w - 1) * (w ^ 2 + w + 1) = 0 by linear_combination hw3)).resolve_left
            (sub_ne_zero.mpr hw1)
        · rw [mul_eq_zero]; left
          have hm' : m ∈ ({1, 5, 7, 11} : Finset ℕ) := by change m ∈ ({1, 4, 5, 7, 8, 11} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
          have hw6 : w ^ 6 = -1 := by
            rw [← Complex.exp_nat_mul, show (6 : ℕ) * (2 * Real.pi * Complex.I * m / 12) =
              (m : ℂ) * Real.pi * Complex.I by push_cast; ring]
            exact exp_pi_mul_I_odd m (by fin_cases hm' <;> decide)
          have hw2 : w ^ 2 ≠ -1 := by
            rw [← Complex.exp_nat_mul, show (2 : ℕ) * (2 * Real.pi * Complex.I * m / 12) =
              (((m : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact exp_mul_I_ne_neg_one_of_cos (cos_pi_div_three_ne_neg_one m (by fin_cases hm' <;> decide))
          exact (mul_eq_zero.mp (show (w ^ 2 + 1) * (w ^ 4 - w ^ 2 + 1) = 0 by linear_combination hw6)).resolve_left
            (fun h => hw2 (eq_neg_of_add_eq_zero_left h))
    exact hp.symm
  rcases heig 1 (by decide) with ⟨u, hu, he1⟩
  have hord := coxeter_order_of_charpoly_and_eig (h := 12) (by norm_num) (bipartCoxeter cartanE6 plusE6)
    (X ^ 6 - X ^ 5 + X ^ 4 - X ^ 2 + X - 1) (by rw [hZ]; ring) u hu (by convert he1 using 2; push_cast; ring)
  exact ⟨hord.1, hord.2, hZ, hC⟩

private lemma coxeter_E7_facts :
    (bipartCoxeter cartanE7 plusE7) ^ 18 = 1 ∧
    (∀ k : ℕ, 1 ≤ k → k < 18 → (bipartCoxeter cartanE7 plusE7) ^ k ≠ 1) ∧
    (bipartCoxeter cartanE7 plusE7).charpoly = (X ^ 6 - X ^ 3 + 1) * (X + 1) ∧
    (matC (bipartCoxeter cartanE7 plusE7)).charpoly =
      ∏ m ∈ expsE7, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 18))) := by
  have heig : ∀ m ∈ expsE7, ∃ u : Fin 7 → ℂ, u ≠ 0 ∧
      (matC (bipartCoxeter cartanE7 plusE7)).mulVec u =
        Complex.exp (2 * Real.pi * Complex.I * m / 18) • u := by
    intro m hm
    rcases eig_E7_exists m hm with ⟨v, hv, hMv⟩
    have hl := (bipartCoxeter_lift 7 cartanE7 plusE7 diag_E7 bipart_E7
      (m * Real.pi / 18) v hMv).1
    refine ⟨coxeterLift plusE7 (m * Real.pi / 18) v, coxeterLift_ne_zero _ _ _ hv, ?_⟩
    convert hl using 2; push_cast; ring
  have hC : (matC (bipartCoxeter cartanE7 plusE7)).charpoly =
      ∏ m ∈ expsE7, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 18))) :=
    charpoly_eq_prod_of_distinct_eigenvecs _ expsE7 _ (by decide)
      ((exp_two_pi_I_div_inj 18 (by omega)).mono fun m hm => by change m ∈ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) heig
  have hZ : (bipartCoxeter cartanE7 plusE7).charpoly = (X ^ 6 - X ^ 3 + 1) * (X + 1) := by
    apply charpoly_int_eq_of_map_complex
    rw [hC]
    have hp : (((X ^ 6 - X ^ 3 + 1) * (X + 1) : ℤ[X]).map (Int.castRingHom ℂ)) =
        ∏ m ∈ expsE7, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 18))) := by
      refine poly_eq_prod_of_distinct_roots expsE7 _ ?_ ?_
        ((exp_two_pi_I_div_inj 18 (by omega)).mono fun m hm => by change m ∈ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) ?_
      · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one]
        have : (X ^ 6 - X ^ 3 + 1 : ℂ[X]) * (X + 1) =
            X ^ 7 + X ^ 6 - X ^ 4 - X ^ 3 + X + 1 := by ring
        rw [this]; monicity!
      · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one]
        have : (X ^ 6 - X ^ 3 + 1 : ℂ[X]) * (X + 1) =
            X ^ 7 + X ^ 6 - X ^ 4 - X ^ 3 + X + 1 := by ring
        rw [this]; compute_degree!
      · intro m hm
        simp only [IsRoot.def, eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_add,
          Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
        set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / 18)
        by_cases h9 : m = 9
        · rw [mul_eq_zero]; right; subst h9
          have : w = -1 := by
            show Complex.exp (2 * Real.pi * Complex.I * 9 / 18) = -1
            rw [show (2 * Real.pi * Complex.I * 9 / 18 : ℂ) = Real.pi * Complex.I by ring,
              Complex.exp_pi_mul_I]
          rw [this]; ring
        · rw [mul_eq_zero]; left
          have hm' : m ∈ ({1, 5, 7, 11, 13, 17} : Finset ℕ) := by change m ∈ ({1, 5, 7, 9, 11, 13, 17} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
          have hw9 : w ^ 9 = -1 := by
            rw [← Complex.exp_nat_mul, show (9 : ℕ) * (2 * Real.pi * Complex.I * m / 18) =
              (m : ℂ) * Real.pi * Complex.I by push_cast; ring]
            exact exp_pi_mul_I_odd m (by fin_cases hm' <;> decide)
          have hw3 : w ^ 3 ≠ -1 := by
            rw [← Complex.exp_nat_mul, show (3 : ℕ) * (2 * Real.pi * Complex.I * m / 18) =
              (((m : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact exp_mul_I_ne_neg_one_of_cos (cos_pi_div_three_ne_neg_one m (by fin_cases hm' <;> decide))
          exact (mul_eq_zero.mp (show (w ^ 3 + 1) * (w ^ 6 - w ^ 3 + 1) = 0 by linear_combination hw9)).resolve_left
            (fun h => hw3 (eq_neg_of_add_eq_zero_left h))
    exact hp.symm
  rcases heig 1 (by decide) with ⟨u, hu, he1⟩
  have hord := coxeter_order_of_charpoly_and_eig (h := 18) (by norm_num) (bipartCoxeter cartanE7 plusE7)
    (X ^ 11 - X ^ 10 + X ^ 9 - X ^ 2 + X - 1) (by rw [hZ]; ring) u hu (by convert he1 using 2; push_cast; ring)
  exact ⟨hord.1, hord.2, hZ, hC⟩

private lemma coxeter_E8_facts :
    (bipartCoxeter cartanE8 plusE8) ^ 30 = 1 ∧
    (∀ k : ℕ, 1 ≤ k → k < 30 → (bipartCoxeter cartanE8 plusE8) ^ k ≠ 1) ∧
    (bipartCoxeter cartanE8 plusE8).charpoly =
      X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 ∧
    (matC (bipartCoxeter cartanE8 plusE8)).charpoly =
      ∏ m ∈ expsE8, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 30))) := by
  have heig : ∀ m ∈ expsE8, ∃ u : Fin 8 → ℂ, u ≠ 0 ∧
      (matC (bipartCoxeter cartanE8 plusE8)).mulVec u =
        Complex.exp (2 * Real.pi * Complex.I * m / 30) • u := by
    intro m hm
    rcases eig_E8_exists m hm with ⟨v, hv, hMv⟩
    have hl := (bipartCoxeter_lift 8 cartanE8 plusE8 diag_E8 bipart_E8
      (m * Real.pi / 30) v hMv).1
    refine ⟨coxeterLift plusE8 (m * Real.pi / 30) v, coxeterLift_ne_zero _ _ _ hv, ?_⟩
    convert hl using 2; push_cast; ring
  have hC : (matC (bipartCoxeter cartanE8 plusE8)).charpoly =
      ∏ m ∈ expsE8, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 30))) :=
    charpoly_eq_prod_of_distinct_eigenvecs _ expsE8 _ (by decide)
      ((exp_two_pi_I_div_inj 30 (by omega)).mono fun m hm => by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) heig
  have hZ : (bipartCoxeter cartanE8 plusE8).charpoly =
      X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
    apply charpoly_int_eq_of_map_complex
    rw [hC]
    have hp : ((X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom ℂ)) =
        ∏ m ∈ expsE8, (X - C (Complex.exp (2 * Real.pi * Complex.I * m / 30))) := by
      refine poly_eq_prod_of_distinct_roots expsE8 _ ?_ ?_
        ((exp_two_pi_I_div_inj 30 (by omega)).mono fun m hm => by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) ?_
      · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one]
        monicity!
      · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one]
        compute_degree!
      · intro m hm
        simp only [IsRoot.def, eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
        set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / 30)
        have hw15 : w ^ 15 = -1 := by
          rw [← Complex.exp_nat_mul, show (15 : ℕ) * (2 * Real.pi * Complex.I * m / 30) =
            (m : ℂ) * Real.pi * Complex.I by push_cast; ring]
          exact exp_pi_mul_I_odd m (by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        have hw5 : w ^ 5 ≠ -1 := by
          rw [← Complex.exp_nat_mul, show (5 : ℕ) * (2 * Real.pi * Complex.I * m / 30) =
            (((m : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact exp_mul_I_ne_neg_one_of_cos (cos_pi_div_three_ne_neg_one m (by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
        have hw3 : w ^ 3 ≠ -1 := by
          rw [← Complex.exp_nat_mul, show (3 : ℕ) * (2 * Real.pi * Complex.I * m / 30) =
            (((m : ℝ) * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring]
          apply exp_mul_I_ne_neg_one_of_cos
          exact cos_pi_div_five_ne_neg_one m (by change m ∈ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        have h10 : w ^ 10 - w ^ 5 + 1 = 0 :=
          (mul_eq_zero.mp (show (w ^ 5 + 1) * (w ^ 10 - w ^ 5 + 1) = 0 by linear_combination hw15)).resolve_left
            (fun h => hw5 (eq_neg_of_add_eq_zero_left h))
        have hw2 : w ^ 2 - w + 1 ≠ 0 := fun h => hw3 (by linear_combination (w + 1) * h)
        exact (mul_eq_zero.mp (show (w ^ 2 - w + 1) *
            (w ^ 8 + w ^ 7 - w ^ 5 - w ^ 4 - w ^ 3 + w + 1) = 0 by linear_combination h10)).resolve_left hw2
    exact hp.symm
  rcases heig 1 (by decide) with ⟨u, hu, he1⟩
  have hord := coxeter_order_of_charpoly_and_eig (h := 30) (by norm_num) (bipartCoxeter cartanE8 plusE8)
    (X ^ 22 - X ^ 21 + X ^ 20 + X ^ 17 - X ^ 16 + X ^ 15 - X ^ 7 + X ^ 6 - X ^ 5 - X ^ 2 + X - 1)
    (by rw [hZ]; ring) u hu (by convert he1 using 2; push_cast; ring)
  exact ⟨hord.1, hord.2, hZ, hC⟩

end OMA.S_mo_376639_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_376639_c2.main :=
  ⟨OMA.S_mo_376639_c2.Proof.parent_E6,
   OMA.S_mo_376639_c2.Proof.basic_E678,
   ⟨OMA.S_mo_376639_c2.Proof.charpoly_E6_eq,
    OMA.S_mo_376639_c2.Proof.charpoly_E7_eq,
    OMA.S_mo_376639_c2.Proof.charpoly_E8_eq⟩,
   OMA.S_mo_376639_c2.Proof.real_spec_E678,
   ⟨OMA.S_mo_376639_c2.Proof.eig_E6_exists,
    OMA.S_mo_376639_c2.Proof.eig_E7_exists,
    OMA.S_mo_376639_c2.Proof.eig_E8_exists,
    OMA.S_mo_376639_c2.Proof.bipartFlip_eig OMA.S_mo_376639_c2.cartanE6 OMA.S_mo_376639_c2.plusE6 OMA.S_mo_376639_c2.Proof.diag_E6 OMA.S_mo_376639_c2.Proof.bipart_E6,
    OMA.S_mo_376639_c2.Proof.bipartFlip_eig OMA.S_mo_376639_c2.cartanE7 OMA.S_mo_376639_c2.plusE7 OMA.S_mo_376639_c2.Proof.diag_E7 OMA.S_mo_376639_c2.Proof.bipart_E7,
    OMA.S_mo_376639_c2.Proof.bipartFlip_eig OMA.S_mo_376639_c2.cartanE8 OMA.S_mo_376639_c2.plusE8 OMA.S_mo_376639_c2.Proof.diag_E8 OMA.S_mo_376639_c2.Proof.bipart_E8,
    fun _ A hA v₁ v₂ l₁ l₂ hl h1 h2 => OMA.S_mo_376639_c2.Proof.symm_eig_orth A hA v₁ v₂ l₁ l₂ hl h1 h2⟩,
   ⟨OMA.S_mo_376639_c2.Proof.bipartCoxeter_lift,
    OMA.S_mo_376639_c2.Proof.coxeter_E6_facts,
    OMA.S_mo_376639_c2.Proof.coxeter_E7_facts,
    OMA.S_mo_376639_c2.Proof.coxeter_E8_facts⟩⟩
