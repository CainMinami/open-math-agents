import OMAStatements.S_mo_470654_c2

/- The two general matrix lemmas unit_pencil and blk are adapted from the
   original proofs/mo-470654.lean. The path reduction and spectral argument follow. -/
namespace OMA.X_mo_470654_c2
open Matrix OMA.S_mo_470654_c2
lemma unit_pencil {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (hM : M.IsHermitian)
    (z : ℂ) (hz : z.im ≠ 0) : IsUnit (Matrix.scalar n z - M) := by
  rw [isUnit_iff_isUnit_det, ← eval_charpoly, hM.charpoly_eq, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _ h
  apply hz
  have := congrArg Complex.im h
  simpa using this

lemma blk {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (K : Matrix n n ℂ)
    (hK : IsUnit K) (hP : IsUnit (fromBlocks A B C K)) :
    IsUnit (A - B * K⁻¹ * C) ∧ (fromBlocks A B C K).det = K.det * (A - B * K⁻¹ * C).det ∧
      (fromBlocks A B C K)⁻¹ = fromBlocks (A - B * K⁻¹ * C)⁻¹ (-((A - B * K⁻¹ * C)⁻¹ * B * K⁻¹))
        (-(K⁻¹ * C * (A - B * K⁻¹ * C)⁻¹))
        (K⁻¹ + K⁻¹ * C * (A - B * K⁻¹ * C)⁻¹ * B * K⁻¹) := by
  let := hK.invertible
  have hdet : (fromBlocks A B C K).det = K.det * (A - B * K⁻¹ * C).det := by
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  have hS : IsUnit (A - B * K⁻¹ * C) := by
    rw [isUnit_iff_isUnit_det]
    rw [isUnit_iff_isUnit_det, hdet] at hP
    exact isUnit_of_mul_isUnit_right hP
  refine ⟨hS, hdet, ?_⟩
  let : Invertible (A - B * ⅟K * C) := by rw [invOf_eq_nonsing_inv]; exact hS.invertible
  let := hP.invertible
  have key := invOf_fromBlocks₂₂_eq A B C K
  simp only [invOf_eq_nonsing_inv] at key
  exact key

lemma hp (n : ℕ) : (path n).IsHermitian := by
  ext i j
  simp [path, or_comm]

lemma hd (t : Theta) : (direct t).IsHermitian := by
  ext i j
  simp [direct, ne_comm]


lemma hsep (t : Theta) : (separate t path).IsHermitian := by
  exact (hp t.a).fromBlocks (by simp) ((hp t.b).fromBlocks (by simp) (hp t.c))

lemma splitP {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (z : ℂ) (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    pencil z (fromBlocks A B C D) = fromBlocks (pencil z A) (-B) (-C) (pencil z D) := by
  ext (i | i) (j | j) <;> simp [pencil, Matrix.sub_apply, Matrix.diagonal_apply]

lemma internal (t : Theta) (z : ℂ) (hz : z.im ≠ 0) :
    (pencil z (separate t path))⁻¹ = separate t (green z) ∧
    (pencil z (separate t path)).det =
      (pencil z (path t.a)).det * ((pencil z (path t.b)).det * (pencil z (path t.c)).det) := by
  have u (n : ℕ) : IsUnit (pencil z (path n)) := unit_pencil _ (hp n) z hz
  simp only [separate, splitP, neg_zero, det_fromBlocks_zero₂₁, green, and_true]
  rw [inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true (u t.a)
    (isUnit_fromBlocks_zero₂₁.mpr ⟨u t.b, u t.c⟩)),
    inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true (u t.b) (u t.c))]
  simp

lemma reduction (t : Theta) (z : ℂ) :
    pencil z (direct t) - (-links t) * separate t (green z) * (-(links t)ᴴ) = terminal t z := by
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, links, separate, terminal, response,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromBlocks,
    Matrix.mul_zero, zero_add, add_zero, fromCols_mul_fromRows]


lemma compute (t : Theta) (z : ℂ) (hz : z.im ≠ 0) :
    (adjacency t).charpoly.eval z = secular t z ∧
    IsUnit (terminal t z) ∧ IsUnit (pencil z (adjacency t)) ∧
    (pencil z (adjacency t))⁻¹ = resolventFormula t z := by
  have hA : (adjacency t).IsHermitian := (hd t).fromBlocks rfl (hsep t)
  have hu : IsUnit (pencil z (adjacency t)) := unit_pencil _ hA z hz
  have hk : IsUnit (pencil z (separate t path)) := unit_pencil _ (hsep t) z hz
  have hu' := hu
  rw [adjacency, splitP] at hu'
  obtain ⟨hs, hdet, hi⟩ := blk _ _ _ _ hk hu'
  obtain ⟨hg, hd'⟩ := internal t z hz
  rw [hg, reduction] at hs hdet hi
  rw [hd'] at hdet
  refine ⟨?_, hs, hu, ?_⟩
  · rw [eval_charpoly]
    change (pencil z (adjacency t)).det = _
    rw [adjacency, splitP]
    exact hdet
  · rw [adjacency, splitP, hi]
    simp only [resolventFormula, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

end OMA.X_mo_470654_c2

open Matrix OMA.S_mo_470654_c2 OMA.X_mo_470654_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_470654_c2.main := by
  intro t
  have unique (p : Polynomial ℂ) (h : ∀ z : ℂ, z.im ≠ 0 → p.eval z = secular t z) :
      p = (adjacency t).charpoly := by
    apply Polynomial.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun x : ℝ => (x : ℂ) + Complex.I) := by
      intro x y hxy
      simpa using congrArg Complex.re hxy
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨x, rfl⟩
    have hx : ((x : ℂ) + Complex.I).im ≠ 0 := by simp
    exact (h _ hx).trans (compute t _ hx).1.symm
  refine ⟨fun p => ⟨unique p, ?_⟩, ?_, fun z hz => (compute t z hz).2⟩
  · rintro rfl z hz
    exact (compute t z hz).1
  · intro p h w
    rw [unique p h]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly

