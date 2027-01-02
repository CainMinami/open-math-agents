import OMAStatements.S_arxiv_2609_30242_c2
import Mathlib

/-!
Proof of arxiv-2609.30242-c2. Source of the argument: Changzheng Li, Konstanze Rietsch, Mingzhi Yang, A Peterson
program for general Schubert varieties and mirror symmetry, Section 12, https://arxiv.org/abs/2609.30242

A solution `(x, q)` of the relations makes the matrix `M` of the divisor nilpotent, and then `u = (e, M e, M^2 e, ...)`
is the unique upper unitriangular matrix with `u F u⁻¹ = M`. The first row `r` of `u⁻¹` is a left null vector of `M`;
its last entry is, up to sign, the determinant of the upper left block of `M`, and this is the extra relation. The
symmetric bilinear form that makes the tridiagonal conjugate of `M` self-adjoint gives a Hankel matrix, and from it
the factorisation of `u` in the double coset of `w⁻¹`. Conversely the two vanishing and invertibility conditions on a
point, together with the null vector `r`, force the entry next to the corner of `u F u⁻¹` to be `x_{n-1} q_{n-1}`.
-/

namespace LTSProof

open Matrix Polynomial OMA.S_arxiv_2609_30242_c2

section basics
variable {R : Type*} [CommRing R]

lemma sum_two {n : ℕ} (f : Fin n → R) (a b : Fin n) (hab : a ≠ b)
    (h : ∀ k, k ≠ a → k ≠ b → f k = 0) : ∑ k, f k = f a + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}), Finset.sum_pair hab]
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact h k hk.1 hk.2

lemma sum_three {n : ℕ} (f : Fin n → R) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ k, k ≠ a → k ≠ b → k ≠ c → f k = 0) : ∑ k, f k = f a + f b + f c := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}), Finset.sum_insert (by simp [hab, hac]),
    Finset.sum_pair hbc, add_assoc]
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact h k hk.1 hk.2.1 hk.2.2

lemma upper_tri {n : ℕ} {u : Matrix (Fin n) (Fin n) R} (hu : IsUpperUnipotent u) :
    u.IsUpperTriangular := fun i j h => hu.1 i j h

lemma upper_det {n : ℕ} {u : Matrix (Fin n) (Fin n) R} (hu : IsUpperUnipotent u) : u.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (upper_tri hu)]
  exact Finset.prod_eq_one fun i _ => hu.2 i

lemma upper_inv {n : ℕ} {u : Matrix (Fin n) (Fin n) R} (hu : IsUpperUnipotent u) :
    IsUpperUnipotent u⁻¹ ∧ u * u⁻¹ = 1 ∧ u⁻¹ * u = 1 := by
  have hdet : IsUnit u.det := by rw [upper_det hu]; exact isUnit_one
  have h1 : u * u⁻¹ = 1 := Matrix.mul_nonsing_inv u hdet
  have h2 : u⁻¹ * u = 1 := Matrix.nonsing_inv_mul u hdet
  have : Invertible u := Matrix.invertibleOfIsUnitDet u hdet
  have h3 : ∀ i j, j < i → u⁻¹ i j = 0 := fun i j h =>
    Matrix.blockTriangular_inv_of_blockTriangular (upper_tri hu) h
  refine ⟨⟨h3, fun i => ?_⟩, h1, h2⟩
  have := congrFun (congrFun h1 i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, hu.2 i, one_mul, Matrix.one_apply_eq] at this
  · exact this
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hu.1 i k h, zero_mul]
    · rw [h3 k i h, mul_zero]
  · simp

lemma lower_inv {n : ℕ} {b : Matrix (Fin n) (Fin n) R} (hb : IsLowerBorel b) :
    IsLowerBorel b⁻¹ ∧ b * b⁻¹ = 1 ∧ b⁻¹ * b = 1 := by
  have htri : b.IsLowerTriangular := fun i j h => hb.1 i j h
  have hdet : IsUnit b.det := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    exact (IsUnit.prod_univ_iff).2 hb.2
  have h1 : b * b⁻¹ = 1 := Matrix.mul_nonsing_inv b hdet
  have h2 : b⁻¹ * b = 1 := Matrix.nonsing_inv_mul b hdet
  have : Invertible b := Matrix.invertibleOfIsUnitDet b hdet
  have h3 : ∀ i j, i < j → b⁻¹ i j = 0 := fun i j h =>
    Matrix.blockTriangular_inv_of_blockTriangular htri h
  refine ⟨⟨h3, fun i => ?_⟩, h1, h2⟩
  have := congrFun (congrFun h1 i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_eq] at this
  · exact IsUnit.of_mul_eq_one (b i i) (by rw [mul_comm]; exact this)
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [h3 k i h, mul_zero]
    · rw [hb.1 i k h, zero_mul]
  · simp


lemma mulF_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j k : Fin n) (h : k.val = j.val + 1) :
    (A * principalNilpotent n R) i j = A i k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [principalNilpotent, h]
  · intro b _ hb
    have : ¬ b.val = j.val + 1 := fun h' => hb (Fin.ext (h'.trans h.symm))
    simp [principalNilpotent, this]
  · simp

lemma mulF_last {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) (h : j.val + 1 = n) :
    (A * principalNilpotent n R) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : ¬ b.val = j.val + 1 := by omega
  simp [principalNilpotent, this]

lemma Fmul_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j k : Fin n) (h : i.val = k.val + 1) :
    (principalNilpotent n R * A) i j = A k j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [principalNilpotent, h]
  · intro b _ hb
    have : ¬ i.val = b.val + 1 := fun h' => hb (Fin.ext (by omega))
    simp [principalNilpotent, this]
  · simp

lemma Fmul_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) (h : i.val = 0) :
    (principalNilpotent n R * A) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp [principalNilpotent, h]

lemma FTmul_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i j k : Fin n) (h : k.val = i.val + 1) :
    ((principalNilpotent n R)ᵀ * A) i j = A k j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [principalNilpotent, h]
  · intro b _ hb
    have : ¬ b.val = i.val + 1 := fun h' => hb (Fin.ext (h'.trans h.symm))
    simp [principalNilpotent, this]
  · simp

/-- Hessenberg shape. -/
def Hess {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i j, j.val + 1 < i.val → M i j = 0) ∧ ∀ i j, i.val = j.val + 1 → M i j = 1

/-- The matrix with columns `M^j e_0`. -/
def kry {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => (M ^ j.val) i 0

lemma kry_aux {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : Hess M) (j : ℕ) :
    (∀ i : Fin (n + 1), j < i.val → (M ^ j) i 0 = 0) ∧
      ∀ i : Fin (n + 1), i.val = j → (M ^ j) i 0 = 1 := by
  induction j with
  | zero =>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [pow_zero, Matrix.one_apply_ne]
      intro h; rw [h] at hi; simp at hi
    · have : i = 0 := Fin.ext (by simpa using hi)
      rw [pow_zero, this, Matrix.one_apply_eq]
  | succ j ih =>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : k.val + 1 < i.val
      · rw [hM.1 i k h, zero_mul]
      · rw [ih.1 k (by omega), mul_zero]
    · rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single ⟨j, by omega⟩]
      · rw [hM.2 i _ (by simpa using hi), ih.2 _ rfl, one_mul]
      · intro k _ hk
        have hk' : k.val ≠ j := fun h => hk (Fin.ext h)
        by_cases h : k.val + 1 < i.val
        · rw [hM.1 i k h, zero_mul]
        · rw [ih.1 k (by omega), mul_zero]
      · simp

lemma kry_upper {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : Hess M) :
    IsUpperUnipotent (kry M) :=
  ⟨fun i j h => (kry_aux hM j.val).1 i h, fun i => (kry_aux hM i.val).2 i rfl⟩

lemma kry_mul {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M ^ (n + 1) = 0) :
    M * kry M = kry M * principalNilpotent (n + 1) R := by
  ext i j
  have h1 : (M * kry M) i j = (M ^ (j.val + 1)) i 0 := by
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]; rfl
  rw [h1]
  by_cases h : j.val + 1 = n + 1
  · rw [mulF_last _ _ _ h, h, hM]; rfl
  · rw [mulF_succ _ i j ⟨j.val + 1, by omega⟩ rfl]; rfl

lemma kry_unique {n : ℕ} {M u : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hu : IsUpperUnipotent u)
    (h : M * u = u * principalNilpotent (n + 1) R) : u = kry M := by
  have key : ∀ j : ℕ, ∀ hj : j < n + 1, ∀ i, u i ⟨j, hj⟩ = (M ^ j) i 0 := by
    intro j
    induction j with
    | zero =>
      intro hj i
      rw [pow_zero]
      by_cases hi : i = 0
      · subst hi; rw [Matrix.one_apply_eq]; exact hu.2 0
      · rw [Matrix.one_apply_ne hi]
        exact hu.1 _ _ (Fin.pos_of_ne_zero hi)
    | succ j ih =>
      intro hj i
      have := congrFun (congrFun h i) ⟨j, by omega⟩
      rw [mulF_succ _ i _ ⟨j + 1, hj⟩ rfl] at this
      rw [← this, pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [ih (by omega) k]
  ext i j
  exact key j.val j.isLt i

lemma kry_super {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : Hess M) (x : ℕ → R)
    (hx : ∀ i, M i i = x i.val) : ∀ (i : ℕ) (hi : i < n + 1),
    (M ^ (i + 1)) ⟨i, hi⟩ 0 = ∑ k ∈ Finset.range (i + 1), x k := by
  intro i
  induction i with
  | zero =>
    intro hi
    have := hx 0
    simpa using this
  | succ i ih =>
    intro hi
    rw [pow_succ', Matrix.mul_apply, sum_two _ ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.ext_iff]),
      ih (by omega), hM.2 _ _ rfl, hx, (kry_aux hM (i + 1)).2 _ rfl, Finset.sum_range_succ _ (i + 1)]
    · simp
    · intro k h1 h2
      have h1' : k.val ≠ i := fun h => h1 (Fin.ext h)
      have h2' : k.val ≠ i + 1 := fun h => h2 (Fin.ext h)
      by_cases h : k.val < i
      · rw [hM.1 _ k (by simp; omega), zero_mul]
      · rw [(kry_aux hM (i + 1)).1 k (by omega), mul_zero]

/-- The polynomial `det (1 + λ M)`. -/
noncomputable def detP {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : R[X] :=
  Matrix.det (1 + (X : R[X]) • M.map C)

lemma detP_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    detP M = Matrix.det ((X : R[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) R).map C) := by
  rw [detP, add_comm]; congr 2; simp

lemma detP_card {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : (detP M).coeff n = M.det := by
  have := coeff_det_X_add_C_card M (1 : Matrix (Fin n) (Fin n) R)
  rw [Fintype.card_fin] at this
  rw [detP_eq]
  exact this

lemma detP_one {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (h : ∀ i, 1 ≤ i → i ≤ n → (detP M).coeff i = 0) :
    detP M = 1 := by
  ext i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [detP_eq, coeff_det_X_add_C_zero]; simp
  · rw [Polynomial.coeff_one, if_neg (by omega)]
    by_cases hi' : i ≤ n
    · exact h i hi hi'
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [detP_eq]
      have := natDegree_det_X_add_C_le M (1 : Matrix (Fin n) (Fin n) R)
      rw [Fintype.card_fin] at this
      omega

lemma nilp_of_detP {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (h : detP M = 1) : M ^ n = 0 := by
  nontriviality R
  have h1 : (-M).charpolyRev = 1 := by
    rw [← h, detP, Matrix.charpolyRev]; congr 1; ext i j; simp
  rw [← Matrix.reverse_charpoly] at h1
  have h2 : (-M).charpoly = X ^ n := by
    have hd : (-M).charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    ext i
    by_cases hi : i ≤ n
    · have := congrArg (fun p => Polynomial.coeff p (n - i)) h1
      simp only [Polynomial.coeff_reverse, hd, Polynomial.revAt_le (Nat.sub_le n i)] at this
      rw [Nat.sub_sub_self hi, Polynomial.coeff_one] at this
      rw [this, Polynomial.coeff_X_pow]
      congr 1; apply propext; omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_X_pow, if_neg (by omega)]
  have h3 := Matrix.aeval_self_charpoly (-M)
  rw [h2, map_pow, aeval_X, neg_pow] at h3
  have h4 : ((-1 : Matrix (Fin n) (Fin n) R) ^ n) * ((-1) ^ n * M ^ n) = 0 := by rw [h3, mul_zero]
  rwa [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h4

lemma detP_conj {n : ℕ} {u : Matrix (Fin n) (Fin n) R} (hu : IsUpperUnipotent u) :
    detP (u * principalNilpotent n R * u⁻¹) = 1 := by
  obtain ⟨-, h1, -⟩ := upper_inv hu
  have hF : detP (principalNilpotent n R) = 1 := by
    rw [detP, Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [principalNilpotent]
    · intro i j hij
      have hij' : i < j := hij
      have h2 : ¬ i.val = j.val + 1 := by
        have : i.val < j.val := hij'
        omega
      simp [principalNilpotent, h2, Matrix.one_apply_ne hij'.ne]
  have h2 : (1 : Matrix (Fin n) (Fin n) R[X]) + (X : R[X]) • (u * principalNilpotent n R * u⁻¹).map C
      = u.map C * (1 + (X : R[X]) • (principalNilpotent n R).map C) * u⁻¹.map C := by
    have h3 : u.map (C : R →+* R[X]) * u⁻¹.map C = 1 := by
      rw [← Matrix.map_mul, h1]; simp
    rw [mul_add, add_mul, mul_one, h3, Matrix.map_mul, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [detP, h2, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Matrix.map_mul, h1]
  have : ((1 : Matrix (Fin n) (Fin n) R).map (C : R →+* R[X])) = 1 := by simp
  rw [this, Matrix.det_one, one_mul]
  exact hF

end basics

section divisor
variable {R : Type*} [CommRing R]

lemma dM_diag {n : ℕ} (x q : ℕ → R) (i j : Fin n) (h : i.val = j.val) :
    divisorMatrix n x q i j = x i.val := by simp [divisorMatrix, h]

lemma dM_sub {n : ℕ} (x q : ℕ → R) (i j : Fin n) (h : i.val = j.val + 1) :
    divisorMatrix n x q i j = 1 := by simp [divisorMatrix, h]

lemma dM_sup {n : ℕ} (x q : ℕ → R) (i j : Fin n) (h : j.val = i.val + 1) (h2 : j.val + 1 < n) :
    divisorMatrix n x q i j = -q i.val := by
  have h1 : ¬ i.val = j.val := by omega
  have h3 : ¬ i.val = j.val + 1 := by omega
  have h4 : ¬ j.val + 1 = n := by omega
  simp only [divisorMatrix, Matrix.of_apply, if_neg h1, if_neg h3, if_pos h, if_neg h4]

lemma dM_supLast {n : ℕ} (x q : ℕ → R) (i j : Fin n) (h : j.val = i.val + 1) (h2 : j.val + 1 = n) :
    divisorMatrix n x q i j = x i.val * q i.val := by
  have h1 : ¬ i.val = j.val := by omega
  have h3 : ¬ i.val = j.val + 1 := by omega
  simp only [divisorMatrix, Matrix.of_apply, if_neg h1, if_neg h3, if_pos h, if_pos h2]

lemma dM_corner {n : ℕ} (x q : ℕ → R) (i j : Fin n) (h : j.val = i.val + 2) (h2 : j.val + 1 = n) :
    divisorMatrix n x q i j = -(q i.val * q (i.val + 1)) := by
  have h1 : ¬ i.val = j.val := by omega
  have h3 : ¬ i.val = j.val + 1 := by omega
  have h4 : ¬ j.val = i.val + 1 := by omega
  simp only [divisorMatrix, Matrix.of_apply, if_neg h1, if_neg h3, if_neg h4, if_pos (And.intro h h2)]

lemma dM_zero {n : ℕ} (x q : ℕ → R) (i j : Fin n) (h1 : ¬ i.val = j.val) (h3 : ¬ i.val = j.val + 1)
    (h4 : ¬ j.val = i.val + 1) (h5 : ¬ (j.val = i.val + 2 ∧ j.val + 1 = n)) :
    divisorMatrix n x q i j = 0 := by
  simp only [divisorMatrix, Matrix.of_apply, if_neg h1, if_neg h3, if_neg h4, if_neg h5]

lemma dM_hess {n : ℕ} (x q : ℕ → R) : Hess (divisorMatrix n x q) :=
  ⟨fun i j h => dM_zero x q i j (by omega) (by omega) (by omega) (by omega), fun i j h => dM_sub x q i j h⟩

lemma dM_flag {m : ℕ} (x q : ℕ → R) (i j : Fin (m + 2)) :
    divisorMatrix (m + 3) x q i.castSucc j.castSucc = flagMatrix (m + 2) x q i j := by
  have h4 : ¬ j.val + 1 = m + 3 := by omega
  simp only [divisorMatrix, flagMatrix, Matrix.of_apply, Fin.val_castSucc, if_neg h4]
  have h5 : ¬ (j.val = i.val + 2 ∧ j.val + 1 = m + 3) := by omega
  rw [if_neg h5]

/-- The top minor is the last entry of a left null vector. -/
lemma det_link {m : ℕ} (M' : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (hM : Hess M')
    (r : Fin (m + 2) → R) (t : R) (hr0 : r 0 = 1)
    (h1 : ∀ j : Fin (m + 2), j.val < m + 1 → ∑ k, r k * M' k j = 0)
    (h2 : ∑ k, r k * M' k (Fin.last (m + 1)) = -t) :
    M'.det = (-1) ^ m * t := by
  have h3 := Matrix.det_updateRow_sum M' 0 r
  rw [hr0, one_smul] at h3
  rw [← h3, Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last (m + 1))]
  · rw [Matrix.updateRow_self, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.succAbove_last, Fin.val_last]
    rw [h2, Matrix.det_of_isUpperTriangular]
    · rw [Finset.prod_eq_one]
      · ring
      · intro i _
        rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero i)]
        exact hM.2 _ _ (by simp)
    · intro i j hij
      have hij' : j < i := hij
      rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero i)]
      refine hM.1 _ _ ?_
      have : j.val < i.val := hij'
      simp; omega
  · intro j _ hj
    have hj' : j.val < m + 1 := by
      have := Fin.val_ne_of_ne hj
      have := j.isLt
      simp at *; omega
    rw [Matrix.updateRow_self, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h1 j hj']; ring
  · simp

lemma flag_hess {n : ℕ} (x q : ℕ → R) : Hess (flagMatrix n x q) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · have h1 : ¬ i.val = j.val := by omega
    have h3 : ¬ i.val = j.val + 1 := by omega
    have h4 : ¬ j.val = i.val + 1 := by omega
    simp only [flagMatrix, Matrix.of_apply, if_neg h1, if_neg h3, if_neg h4]
  · simp [flagMatrix, h]

/-- For a left null vector `r` of the matrix of the divisor. -/
lemma flag_det {m : ℕ} (x q : ℕ → R) (r : Fin (m + 3) → R) (hr0 : r 0 = 1)
    (h : ∀ j, ∑ k, r k * divisorMatrix (m + 3) x q k j = 0) :
    (flagMatrix (m + 2) x q).det = (-1) ^ m * r (Fin.last (m + 2)) := by
  refine det_link _ (flag_hess x q) (fun k => r k.castSucc) _ hr0 (fun j hj => ?_) ?_
  · have := h j.castSucc
    rw [Fin.sum_univ_castSucc] at this
    simp only [dM_flag] at this
    rw [dM_zero x q _ _ (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega), mul_zero,
      add_zero] at this
    exact this
  · have := h (Fin.last (m + 1)).castSucc
    rw [Fin.sum_univ_castSucc] at this
    simp only [dM_flag] at this
    rw [dM_sub x q _ _ (by simp), mul_one] at this
    exact eq_neg_of_add_eq_zero_left this

lemma det_divisor {m : ℕ} (x q : ℕ → R) :
    (divisorMatrix (m + 3) x q).det = (x (m + 2) - q (m + 1)) * (flagMatrix (m + 2) x q).det := by
  set p : Fin (m + 3) := ⟨m + 1, by omega⟩ with hp
  set l : Fin (m + 3) := Fin.last (m + 2) with hl
  have hpl : p ≠ l := by simp [hp, hl, Fin.ext_iff]
  have h1 : (divisorMatrix (m + 3) x q * Matrix.transvection p l (-q (m + 1))).det
      = (divisorMatrix (m + 3) x q).det := by
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hpl, mul_one]
  rw [← h1, Matrix.det_succ_column _ l, Finset.sum_eq_single l]
  · rw [Matrix.mul_transvection_apply_same, dM_diag x q l l rfl, dM_sub x q l p (by simp [hp, hl])]
    have h2 : (divisorMatrix (m + 3) x q * Matrix.transvection p l (-q (m + 1))).submatrix
        l.succAbove l.succAbove = flagMatrix (m + 2) x q := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.mul_transvection_apply_of_ne _ _ _ _ (Fin.succAbove_ne _ _), hl,
        Fin.succAbove_last, dM_flag]
    rw [h2]
    have h3 : ((-1 : R)) ^ (l.val + l.val) = 1 := Even.neg_one_pow ⟨_, rfl⟩
    rw [h3]; simp [hl]; ring
  · intro i _ hi
    have hi' : i.val < m + 2 := by
      have := Fin.val_ne_of_ne hi
      have := i.isLt
      simp [hl] at *; omega
    rw [Matrix.mul_transvection_apply_same]
    rcases Nat.lt_or_ge i.val m with h | h
    · rw [dM_zero x q i l (by simp [hl]; omega) (by simp [hl]; omega) (by simp [hl]; omega)
        (by simp [hl]; omega), dM_zero x q i p (by simp [hp]; omega) (by simp [hp]; omega)
        (by simp [hp]; omega) (by simp [hp])]
      ring
    · rcases Nat.eq_or_lt_of_le h with h | h
      · rw [dM_corner x q i l (by simp [hl]; omega) (by simp [hl]), dM_sup x q i p (by simp [hp]; omega)
          (by simp [hp]), ← h]
        ring
      · have h' : i.val = m + 1 := by omega
        rw [dM_supLast x q i l (by simp [hl]; omega) (by simp [hl]), dM_diag x q i p (by simp [hp]; omega), h']
        ring
  · simp

/-- The relations of the localised ring, for a pair of sequences in a ring. -/
structure Data (m : ℕ) (x q : ℕ → R) : Prop where
  hq : ∀ i, i < m + 2 → IsUnit (q i)
  hE : ∀ i, 1 ≤ i → i ≤ m + 2 → detCoeff (divisorMatrix (m + 3) x q) i = 0
  hF : detCoeff (flagMatrix (m + 2) x q) (m + 2) = 0

lemma Data.flag {m : ℕ} {x q : ℕ → R} (h : Data m x q) : (flagMatrix (m + 2) x q).det = 0 := by
  rw [← detP_card]; exact h.hF

lemma Data.detP {m : ℕ} {x q : ℕ → R} (h : Data m x q) : detP (divisorMatrix (m + 3) x q) = 1 := by
  apply detP_one
  intro i h1 h2
  rcases Nat.lt_or_ge i (m + 3) with h3 | h3
  · exact h.hE i h1 (by omega)
  · have : i = m + 3 := by omega
    rw [this, detP_card, det_divisor, h.flag, mul_zero]

lemma Data.nilp {m : ℕ} {x q : ℕ → R} (h : Data m x q) : divisorMatrix (m + 3) x q ^ (m + 3) = 0 :=
  nilp_of_detP _ h.detP

/-- Descending recurrence: the next-to-last entry divides all earlier ones. -/
lemma descend (r : ℕ → R) (q x : ℕ → R) (N : ℕ) (hq : ∀ i, i < N → IsUnit (q i)) (hN : r (N + 1) = 0)
    (h : ∀ j, j < N → q j * r j = x (j + 1) * r (j + 1) + r (j + 2)) :
    r N ∣ r 0 := by
  have key : ∀ k j, j + k = N → r N ∣ r j ∧ r N ∣ r (j + 1) := by
    intro k
    induction k with
    | zero => intro j hj; rw [add_zero] at hj; subst hj; exact ⟨dvd_rfl, by rw [hN]; exact dvd_zero _⟩
    | succ k ih =>
      intro j hj
      obtain ⟨h1, h2⟩ := ih (j + 1) (by omega)
      refine ⟨?_, h1⟩
      have h3 : r N ∣ q j * r j := by
        rw [h j (by omega)]
        exact dvd_add (Dvd.dvd.mul_left h1 _) h2
      exact ((hq j (by omega)).dvd_mul_left).1 h3
  exact (key N 0 (by omega)).1

end divisor

section perm

lemma perm_val {m : ℕ} (h : 3 ≤ m + 3) (i : Fin (m + 3)) :
    (divisorPerm (m + 3) h i).val =
      if i.val = m + 1 then 0 else if i.val = m + 2 then 1 else m + 2 - i.val := by
  have hi := i.isLt
  simp only [divisorPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.revPerm_apply, Fin.val_rev,
    Fin.ext_iff]
  split_ifs <;> simp at * <;> omega

lemma inv_iff {m : ℕ} (h : 3 ≤ m + 3) (i j : Fin (m + 3)) :
    IsInversion (divisorPerm (m + 3) h) i j ↔ i.val < j.val ∧ i.val ≠ m + 1 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [IsInversion, Fin.lt_def, Fin.lt_def, perm_val, perm_val]
  split_ifs <;> omega

lemma indec_iff {m : ℕ} (h : 3 ≤ m + 3) (i j : Fin (m + 3)) :
    IsIndecomposableInversion (divisorPerm (m + 3) h) i j ↔
      (j.val = i.val + 1 ∧ j.val < m + 2) ∨ (j.val = i.val + 2 ∧ j.val = m + 2) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [IsIndecomposableInversion, inv_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra h4
    apply h3
    refine ⟨⟨i.val + 1, by omega⟩, ⟨by simp, h2⟩, ?_, ?_⟩ <;> simp <;> omega
  · intro h1
    refine ⟨by omega, ?_⟩
    rintro ⟨k, h3, h4⟩
    omega

end perm

section forward
variable {R : Type*} [CommRing R]

/-- Superdiagonal of the tridiagonal form. -/
def pp (m : ℕ) (x q : ℕ → R) (i : ℕ) : R :=
  if i = m + 1 then q (m + 1) * (x (m + 2) - q (m + 1)) else -q i

/-- The tridiagonal conjugate of the matrix of the divisor. -/
def TT (m : ℕ) (x q : ℕ → R) : Matrix (Fin (m + 3)) (Fin (m + 3)) R :=
  Matrix.of fun i j =>
    if i.val = j.val then
      (if i.val = m + 1 then x (m + 1) + q (m + 1)
        else if i.val = m + 2 then x (m + 2) - q (m + 1) else x i.val)
    else if i.val = j.val + 1 then 1
    else if j.val = i.val + 1 then pp m x q i.val
    else 0

/-- The products of the superdiagonal entries. -/
def dd (m : ℕ) (x q : ℕ → R) (i : ℕ) : R := ∏ k ∈ Finset.range i, pp m x q k

lemma conj_TT {m : ℕ} (x q : ℕ → R) (p l : Fin (m + 3)) (hp : p.val = m + 1) (hl : l.val = m + 2) :
    Matrix.transvection p l (q (m + 1)) * divisorMatrix (m + 3) x q =
      TT m x q * Matrix.transvection p l (q (m + 1)) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  by_cases h1 : i = p <;> by_cases h2 : j = l
  · rw [h1, h2, Matrix.transvection_mul_apply_same, Matrix.mul_transvection_apply_same]
    simp only [divisorMatrix, TT, pp, Matrix.of_apply, hp, hl]
    simp; ring
  · have h2' : j.val ≠ m + 2 := fun h => h2 (Fin.ext (h.trans hl.symm))
    rw [h1, Matrix.transvection_mul_apply_same, Matrix.mul_transvection_apply_of_ne _ _ _ _ h2]
    simp only [divisorMatrix, TT, pp, Matrix.of_apply, hp, hl]
    split_ifs <;> first | omega | simp
  · have h1' : i.val ≠ m + 1 := fun h => h1 (Fin.ext (h.trans hp.symm))
    rw [h2, Matrix.transvection_mul_apply_of_ne _ _ _ _ h1, Matrix.mul_transvection_apply_same]
    simp only [divisorMatrix, TT, pp, Matrix.of_apply, hp, hl]
    split_ifs <;> first | omega | (simp; done) | (simp_all; done) | skip
    · have : i.val = m := by omega
      rw [this]; ring
  · have h1' : i.val ≠ m + 1 := fun h => h1 (Fin.ext (h.trans hp.symm))
    have h2' : j.val ≠ m + 2 := fun h => h2 (Fin.ext (h.trans hl.symm))
    rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ h1, Matrix.mul_transvection_apply_of_ne _ _ _ _ h2]
    simp only [divisorMatrix, TT, pp, Matrix.of_apply]
    split_ifs <;> first | omega | rfl

lemma dd_TT {m : ℕ} (x q : ℕ → R) :
    Matrix.diagonal (fun i : Fin (m + 3) => dd m x q i.val) * TT m x q =
      (TT m x q)ᵀ * Matrix.diagonal (fun i : Fin (m + 3) => dd m x q i.val) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [TT, Matrix.of_apply]
  rcases lt_trichotomy i.val j.val with h | h | h
  · by_cases h1 : j.val = i.val + 1
    · rw [if_neg (by omega), if_neg (by omega), if_pos h1, if_neg (by omega), if_pos h1, h1, dd, dd,
        Finset.prod_range_succ]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]; ring
  · simp [h]; ring
  · by_cases h1 : i.val = j.val + 1
    · rw [if_neg (by omega), if_pos h1, if_neg (by omega), if_neg (by omega), if_pos h1, h1, dd, dd,
        Finset.prod_range_succ]; ring
    · rw [if_neg (by omega), if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]; ring

/-- A matrix intertwining `F` and its transpose is constant on the antidiagonal and zero below it. -/
lemma hankel {n : ℕ} (H : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : (principalNilpotent (n + 1) R)ᵀ * H = H * principalNilpotent (n + 1) R) :
    ∀ (i : ℕ) (hi : i < n + 1) (j : Fin (n + 1)),
      (n < i + j.val → H ⟨i, hi⟩ j = 0) ∧ (i + j.val = n → H ⟨i, hi⟩ j = H 0 (Fin.last n)) := by
  intro i
  induction i with
  | zero =>
    intro hi j
    refine ⟨fun h1 => by have := j.isLt; omega, fun h1 => ?_⟩
    have : j = Fin.last n := Fin.ext (by simpa using h1)
    rw [this]; rfl
  | succ i ih =>
    intro hi j
    have h1 := congrFun (congrFun h ⟨i, by omega⟩) j
    rw [FTmul_succ H _ j ⟨i + 1, hi⟩ rfl] at h1
    by_cases h2 : j.val + 1 = n + 1
    · rw [mulF_last _ _ _ h2] at h1
      exact ⟨fun _ => h1, fun h3 => by omega⟩
    · rw [mulF_succ _ _ j ⟨j.val + 1, by omega⟩ rfl] at h1
      obtain ⟨h3, h4⟩ := ih (by omega) ⟨j.val + 1, by omega⟩
      exact ⟨fun h5 => by rw [h1]; exact h3 (by simp; omega),
        fun h5 => by rw [h1]; exact h4 (by simp; omega)⟩

lemma weyl_mul {n : ℕ} (w : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (weylMatrix R w⁻¹ * A) i j = A (w i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w i)]
  · simp [weylMatrix]
  · intro b _ hb
    have : ¬ i = w⁻¹ b := fun h => hb (by rw [h]; simp)
    rw [weylMatrix, Matrix.of_apply, if_neg this, zero_mul]
  · simp

/-- Facts about the first two rows of the inverse matrix. -/
lemma rows {m : ℕ} {x q : ℕ → R} (hD : Data m x q) {v : Matrix (Fin (m + 3)) (Fin (m + 3)) R}
    (hv : IsUpperUnipotent v) (h : v * divisorMatrix (m + 3) x q = principalNilpotent (m + 3) R * v)
    (p l : Fin (m + 3)) (hp : p.val = m + 1) (hl : l.val = m + 2) :
    v 0 l = 0 ∧ IsUnit (v 0 p) ∧ IsUnit (x (m + 2) - q (m + 1)) := by
  have hl' : l = Fin.last (m + 2) := Fin.ext (by simp [hl])
  have h0 : ∀ j, ∑ k, v 0 k * divisorMatrix (m + 3) x q k j = 0 := by
    intro j
    have := congrFun (congrFun h 0) j
    rwa [Fmul_zero _ _ _ (by simp), Matrix.mul_apply] at this
  have h1 : v 0 l = 0 := by
    have := flag_det x q (v 0) (hv.2 0) h0
    rw [hD.flag] at this
    rw [hl']
    have h3 : ((-1 : R) ^ m) * ((-1) ^ m * v 0 (Fin.last (m + 2))) = 0 := by rw [← this, mul_zero]
    rwa [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h3
  have h2 : IsUnit (v 0 p) := by
    set r : ℕ → R := fun i => if hi : i < m + 3 then v 0 ⟨i, hi⟩ else 0 with hr
    have hr' : ∀ i : Fin (m + 3), v 0 i = r i.val := fun i => by simp [hr]
    have h3 : r (m + 1) ∣ r 0 := by
      apply descend r q (fun i => x i) (m + 1) (fun i hi => hD.hq i (by omega))
      · rw [← hl, ← hr', h1]
      · intro j hj
        have h4 := h0 ⟨j + 1, by omega⟩
        rw [sum_three _ ⟨j, by omega⟩ ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩ (by simp) (by simp) (by simp),
          dM_sup x q _ _ rfl (by simp; omega), dM_diag x q _ _ rfl, dM_sub x q _ _ rfl] at h4
        · simp only [hr'] at h4
          linear_combination -h4
        · intro k k1 k2 k3
          have k1' : k.val ≠ j := fun h => k1 (Fin.ext h)
          have k2' : k.val ≠ j + 1 := fun h => k2 (Fin.ext h)
          have k3' : k.val ≠ j + 2 := fun h => k3 (Fin.ext h)
          rw [dM_zero x q _ _ k2' (by simp; omega) (by simp; omega) (by simp; omega), mul_zero]
    have h4 : r 0 = 1 := by have := hr' 0; rw [hv.2 0] at this; exact this.symm
    rw [hr' p, hp]
    exact isUnit_of_dvd_one (h4 ▸ h3)
  refine ⟨h1, h2, ?_⟩
  have h3 : ∀ j, ∑ k, v 1 k * divisorMatrix (m + 3) x q k j = v 0 j := by
    intro j
    have := congrFun (congrFun h 1) j
    rwa [Fmul_succ _ _ _ 0 (by simp), Matrix.mul_apply] at this
  have h4 := h3 l
  have h5 := h3 p
  have e1 : (⟨m, by omega⟩ : Fin (m + 3)) ≠ p := by simp [Fin.ext_iff, hp]
  have e2 : (⟨m, by omega⟩ : Fin (m + 3)) ≠ l := by simp [Fin.ext_iff, hl]
  have e3 : p ≠ l := by simp [Fin.ext_iff, hp, hl]
  rw [sum_three _ ⟨m, by omega⟩ p l e1 e2 e3, dM_corner x q _ _ (by simp [hl]) (by simp [hl]),
    dM_supLast x q _ _ (by simp [hl, hp]) (by simp [hl]), dM_diag x q _ _ rfl, h1] at h4
  · rw [sum_three _ ⟨m, by omega⟩ p l e1 e2 e3, dM_sup x q _ _ (by simp [hp]) (by simp [hp]),
      dM_diag x q _ _ rfl, dM_sub x q _ _ (by simp [hl, hp])] at h5
    · rw [hp, hl] at h4
      rw [hp] at h5
      have h6 : v 1 l * (x (m + 2) - q (m + 1)) = -(q (m + 1) * v 0 p) := by
        simp only at h4 h5
        linear_combination h4 - q (m + 1) * h5
      have h7 : IsUnit (v 1 l * (x (m + 2) - q (m + 1))) := by
        rw [h6]; exact ((hD.hq (m + 1) (by omega)).mul h2).neg
      exact isUnit_of_mul_isUnit_right h7
    · intro k k1 k2 k3
      have k1' : k.val ≠ m := fun h => k1 (Fin.ext h)
      have k2' : k.val ≠ p.val := fun h => k2 (Fin.ext h)
      have k3' : k.val ≠ l.val := fun h => k3 (Fin.ext h)
      rw [dM_zero x q _ _ k2' (by omega) (by omega) (by omega), mul_zero]
  · intro k k1 k2 k3
    have k1' : k.val ≠ m := fun h => k1 (Fin.ext h)
    have k2' : k.val ≠ p.val := fun h => k2 (Fin.ext h)
    have k3' : k.val ≠ l.val := fun h => k3 (Fin.ext h)
    rw [dM_zero x q _ _ k3' (by omega) (by omega) (by omega), mul_zero]

/-- The upper right corner of `u` is a unit. -/
lemma corner {m : ℕ} {x q : ℕ → R} (hD : Data m x q) {V : Matrix (Fin (m + 3)) (Fin (m + 3)) R}
    (hV : IsUpperUnipotent V) (h : TT m x q * V = V * principalNilpotent (m + 3) R)
    (hg : IsUnit (x (m + 2) - q (m + 1))) : IsUnit (V 0 (Fin.last (m + 2))) := by
  set r : ℕ → R := fun i => if hi : i < m + 3 then V ⟨i, hi⟩ (Fin.last (m + 2)) else 0 with hr
  have hr' : ∀ i : Fin (m + 3), V i (Fin.last (m + 2)) = r i.val := fun i => by simp [hr]
  have h0 : ∀ i, ∑ k, TT m x q i k * V k (Fin.last (m + 2)) = 0 := by
    intro i
    have := congrFun (congrFun h i) (Fin.last (m + 2))
    rwa [mulF_last _ _ _ (by simp), Matrix.mul_apply] at this
  have hlast : r (m + 2) = 1 := by
    have := hr' (Fin.last (m + 2)); rw [hV.2] at this; exact this.symm
  have h1 : r (m + 1) = -(x (m + 2) - q (m + 1)) := by
    have h2 := h0 (Fin.last (m + 2))
    rw [sum_two _ ⟨m + 1, by omega⟩ (Fin.last (m + 2)) (by simp [Fin.ext_iff])] at h2
    · simp only [hr'] at h2
      simp [TT, hlast] at h2
      linear_combination h2
    · intro k k1 k2
      have k1' : k.val ≠ m + 1 := fun h => k1 (Fin.ext h)
      have k2' : k.val ≠ m + 2 := fun h => k2 (Fin.ext (by simpa using h))
      have := k.isLt
      simp only [TT, Matrix.of_apply, Fin.val_last]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
  have key : ∀ i, i ≤ m → r 0 ∣ r i ∧ r 0 ∣ r (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨dvd_rfl, ?_⟩
      have h2 := h0 ⟨0, by omega⟩
      rw [sum_two _ ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)] at h2
      · simp only [hr'] at h2
        simp [TT, pp] at h2
        refine ((hD.hq 0 (by omega)).dvd_mul_left).1 ⟨x 0, ?_⟩
        linear_combination -h2
      · intro k k1 k2
        have k1' : k.val ≠ 0 := fun h => k1 (Fin.ext h)
        have k2' : k.val ≠ 1 := fun h => k2 (Fin.ext h)
        simp only [TT, Matrix.of_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
    | succ i ih =>
      intro hi
      obtain ⟨h2, h3⟩ := ih (by omega)
      refine ⟨h3, ?_⟩
      have h4 := h0 ⟨i + 1, by omega⟩
      rw [sum_three _ ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ (by simp) (by simp) (by simp)] at h4
      · simp only [hr'] at h4
        have e1 : ¬ i + 1 = m + 1 := by omega
        have e2 : ¬ i + 1 = m + 2 := by omega
        have e3 : ¬ i = m := by omega
        have e4 : ¬ i = m + 1 := by omega
        simp [TT, pp, e3, e4] at h4
        refine ((hD.hq (i + 1) (by omega)).dvd_mul_left).1 ?_
        have h5 : q (i + 1) * r (i + 1 + 1) = r i + x (i + 1) * r (i + 1) := by
          linear_combination -h4
        rw [h5]
        exact dvd_add h2 (Dvd.dvd.mul_left h3 _)
      · intro k k1 k2 k3
        have k1' : k.val ≠ i := fun h => k1 (Fin.ext h)
        have k2' : k.val ≠ i + 1 := fun h => k2 (Fin.ext h)
        have k3' : k.val ≠ i + 2 := fun h => k3 (Fin.ext h)
        simp only [TT, Matrix.of_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
  have h2 := (key m le_rfl).2
  rw [h1] at h2
  have h3 := isUnit_of_dvd_unit h2 hg.neg
  have h4 := hr' 0
  rw [h4]; exact h3

end forward

section cell
variable {R : Type*} [CommRing R]

lemma dd_unit {m : ℕ} {x q : ℕ → R} (hD : Data m x q) (hg : IsUnit (x (m + 2) - q (m + 1))) :
    ∀ i, i ≤ m + 2 → IsUnit (dd m x q i) := by
  intro i hi
  rw [dd]
  refine (IsUnit.prod_iff).2 fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [pp]
  split_ifs with h
  · exact (hD.hq _ (by omega)).mul hg
  · exact (hD.hq _ (by omega)).neg

/-- The matrix attached to a solution of the relations lies in the double coset `B_- w⁻¹ B_-`. -/
lemma cell {m : ℕ} (hn : 3 ≤ m + 3) {x q : ℕ → R} (hD : Data m x q)
    {u : Matrix (Fin (m + 3)) (Fin (m + 3)) R} (hu : IsUpperUnipotent u)
    (h : divisorMatrix (m + 3) x q * u = u * principalNilpotent (m + 3) R) :
    ∃ b₁ b₂ : Matrix (Fin (m + 3)) (Fin (m + 3)) R, IsLowerBorel b₁ ∧ IsLowerBorel b₂ ∧
      u = b₁ * weylMatrix R (divisorPerm (m + 3) hn)⁻¹ * b₂ := by
  obtain ⟨p, hp⟩ : ∃ p : Fin (m + 3), p.val = m + 1 := ⟨⟨m + 1, by omega⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin (m + 3), l.val = m + 2 := ⟨⟨m + 2, by omega⟩, rfl⟩
  have hl' : l = Fin.last (m + 2) := Fin.ext (by simp [hl])
  have hpl : p ≠ l := by simp [Fin.ext_iff, hp, hl]
  obtain ⟨hv, huv, hvu⟩ := upper_inv hu
  have hvM : u⁻¹ * divisorMatrix (m + 3) x q = principalNilpotent (m + 3) R * u⁻¹ := by
    calc u⁻¹ * divisorMatrix (m + 3) x q
        = u⁻¹ * (divisorMatrix (m + 3) x q * u) * u⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, huv, Matrix.mul_one]
      _ = _ := by rw [h, ← Matrix.mul_assoc, hvu, Matrix.one_mul]
  obtain ⟨h0l, h0p, hg⟩ := rows hD hv hvM p l hp hl
  set c := q (m + 1) with hc
  have hcu : IsUnit c := hD.hq _ (by omega)
  set S := Matrix.transvection p l c with hS
  set S' := Matrix.transvection p l (-c) with hS'
  have hS'S : S' * S = 1 := by
    rw [hS, hS', Matrix.transvection_mul_transvection_same _ _ hpl]; simp
  set V := S * u with hVdef
  clear_value V
  have hV : IsUpperUnipotent V := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · by_cases hi : i = p
      · rw [hVdef, hi, hS, Matrix.transvection_mul_apply_same, hu.1 _ _ (hi ▸ hij), hu.1, mul_zero, add_zero]
        rw [Fin.lt_def] at hij ⊢; rw [hi] at hij; omega
      · rw [hVdef, hS, Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hu.1 _ _ hij]
    · by_cases hi : i = p
      · rw [hVdef, hi, hS, Matrix.transvection_mul_apply_same, hu.2, hu.1, mul_zero, add_zero]
        rw [Fin.lt_def]; omega
      · rw [hVdef, hS, Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hu.2]
  have hTV : TT m x q * V = V * principalNilpotent (m + 3) R := by
    rw [hVdef, ← Matrix.mul_assoc, ← conj_TT x q p l hp hl, Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hcor := corner hD hV hTV hg
  obtain ⟨hZ, hVZ, hZV⟩ := upper_inv hV
  set Z := V⁻¹ with hZdef
  have hZT : Z * TT m x q = principalNilpotent (m + 3) R * Z := by
    calc Z * TT m x q = Z * (TT m x q * V) * Z := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hVZ, Matrix.mul_one]
      _ = _ := by rw [hTV, ← Matrix.mul_assoc, hZV, Matrix.one_mul]
  have hZpl : Z p l = x (m + 2) - c := by
    have h1 := congrFun (congrFun hZT l) l
    rw [Fmul_succ _ l l p (by omega), Matrix.mul_apply, Finset.sum_eq_single l, hZ.2] at h1
    · rw [← h1]; simp [TT, hl, hc]
    · intro k _ hk
      have h2 : k.val ≠ l.val := fun h => hk (Fin.ext h)
      rw [hZ.1 l k (by rw [Fin.lt_def]; omega), zero_mul]
    · simp
  have hdu := dd_unit hD hg
  choose! e he using fun (i : ℕ) (hi : i ≤ m + 2) => (hdu i hi).exists_right_inv
  set D := Matrix.diagonal (fun i : Fin (m + 3) => dd m x q i.val) with hDdef
  set E := Matrix.diagonal (fun i : Fin (m + 3) => e i.val) with hEdef
  have hED : E * D = 1 := by
    rw [hDdef, hEdef, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; rw [mul_comm]; exact he i.val (by omega)
  set H := Vᵀ * D * V with hHdef
  clear_value H
  have hH : (principalNilpotent (m + 3) R)ᵀ * H = H * principalNilpotent (m + 3) R := by
    calc (principalNilpotent (m + 3) R)ᵀ * H
        = (V * principalNilpotent (m + 3) R)ᵀ * D * V := by
          rw [hHdef, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Vᵀ * ((TT m x q)ᵀ * D) * V := by
          rw [← hTV, Matrix.transpose_mul, Matrix.mul_assoc Vᵀ]
      _ = Vᵀ * D * (TT m x q * V) := by
          rw [hDdef, ← dd_TT]; simp only [Matrix.mul_assoc]
      _ = H * principalNilpotent (m + 3) R := by rw [hTV, hHdef]; simp only [Matrix.mul_assoc]
  have hhan := hankel H hH
  have hH0 : IsUnit (H 0 (Fin.last (m + 2))) := by
    have h1 : H 0 (Fin.last (m + 2)) = V 0 (Fin.last (m + 2)) := by
      rw [hHdef, Matrix.mul_apply, Finset.sum_eq_single 0]
      · rw [hDdef, Matrix.mul_diagonal, Matrix.transpose_apply, hV.2]; simp [dd]
      · intro k _ hk
        rw [hDdef, Matrix.mul_diagonal, Matrix.transpose_apply, hV.1 k 0 (Fin.pos_of_ne_zero hk)]; simp
      · simp
    rw [h1]; exact hcor
  set L := E * Zᵀ with hL
  have hLH : L * H = V := by
    calc L * H = E * ((V * Z)ᵀ * D) * V := by
          rw [hL, hHdef, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = V := by rw [hVZ, Matrix.transpose_one, Matrix.one_mul, hED, Matrix.one_mul]
  have hLa : ∀ i j, L i j = e i.val * Z j i := fun i j => by
    rw [hL, hEdef, Matrix.diagonal_mul, Matrix.transpose_apply]
  have hL0 : ∀ i j, i < j → L i j = 0 := fun i j hij => by rw [hLa, hZ.1 _ _ hij, mul_zero]
  have heu : ∀ i, i ≤ m + 2 → IsUnit (e i) := fun i hi =>
    IsUnit.of_mul_eq_one (dd m x q i) (by rw [mul_comm]; exact he i hi)
  have hLd : ∀ i, IsUnit (L i i) := fun i => by
    rw [hLa, hZ.2, mul_one]; exact heu _ (by omega)
  refine ⟨(S' * L).submatrix id (Equiv.swap p l), H.submatrix Fin.rev id, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    rw [Fin.lt_def] at hij
    have hj := j.isLt
    rw [Matrix.submatrix_apply, id]
    by_cases hi : i = p
    · have hj' : j = l := Fin.ext (by rw [hi] at hij; omega)
      rw [hi, hj', Equiv.swap_apply_right, hS', Matrix.transvection_mul_apply_same, hLa, hLa, hZ.2, hZpl,
        hp, hl]
      have h1 := he (m + 1) (by omega)
      have h2 := he (m + 2) le_rfl
      have h3 : dd m x q (m + 2) = dd m x q (m + 1) * (c * (x (m + 2) - c)) := by
        rw [dd, Finset.prod_range_succ, ← dd]; simp [pp, hc]
      have h4 : dd m x q (m + 1) * (e (m + 1) * 1 + -c * (e (m + 2) * (x (m + 2) - c))) = 0 := by
        rw [h3] at h2
        linear_combination h1 - h2
      exact (((hdu (m + 1) (by omega)).mul_right_eq_zero).1 h4)
    · rw [hS', Matrix.transvection_mul_apply_of_ne _ _ _ _ hi]
      have hi' : i.val ≠ m + 1 := fun h => hi (Fin.ext (by omega))
      apply hL0
      rw [Fin.lt_def, Equiv.swap_apply_def]
      split_ifs <;> omega
  · intro i
    rw [Matrix.submatrix_apply, id]
    by_cases hi : i = p
    · rw [hi, Equiv.swap_apply_left, hS', Matrix.transvection_mul_apply_same, hL0 p l (by rw [Fin.lt_def]; omega),
        zero_add]
      exact hcu.neg.mul (hLd l)
    · rw [hS', Matrix.transvection_mul_apply_of_ne _ _ _ _ hi]
      by_cases hi2 : i = l
      · rw [hi2, Equiv.swap_apply_right, hLa, hZpl]
        exact (heu _ (by omega)).mul hg
      · rw [Equiv.swap_apply_of_ne_of_ne hi hi2]; exact hLd i
  · intro i j hij
    rw [Fin.lt_def] at hij
    have hj := j.isLt
    rw [Matrix.submatrix_apply, id]
    exact (hhan i.rev.val i.rev.isLt j).1 (by rw [Fin.val_rev]; omega)
  · intro i
    rw [Matrix.submatrix_apply, id]
    have h1 := (hhan i.rev.val i.rev.isLt i).2 (by rw [Fin.val_rev]; omega)
    have h2 : H i.rev i = H 0 (Fin.last (m + 2)) := h1
    rw [h2]; exact hH0
  · have h1 : weylMatrix R (divisorPerm (m + 3) hn)⁻¹ * H.submatrix Fin.rev id
        = H.submatrix (Equiv.swap p l) id := by
      ext i j
      rw [weyl_mul, Matrix.submatrix_apply, Matrix.submatrix_apply]
      congr 1
      rw [divisorPerm, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]
      have hp' : p = ⟨m + 3 - 2, by omega⟩ := Fin.ext (by simp [hp])
      have hl'' : l = ⟨m + 3 - 1, by omega⟩ := Fin.ext (by simp [hl])
      rw [← hp', ← hl'']
    rw [Matrix.mul_assoc, h1, Matrix.submatrix_mul_equiv, Matrix.mul_assoc, hLH, hVdef, ← Matrix.mul_assoc,
      hS'S, Matrix.one_mul, Matrix.submatrix_id_id]

/-- Solutions of the relations give points of the generalised Peterson variety. -/
lemma forward {m : ℕ} (hn : 3 ≤ m + 3) {x q : ℕ → R} (hD : Data m x q) :
    kry (divisorMatrix (m + 3) x q) ∈ petersonPoints (divisorPerm (m + 3) hn) R ∧
    kry (divisorMatrix (m + 3) x q) * principalNilpotent (m + 3) R * (kry (divisorMatrix (m + 3) x q))⁻¹
      = divisorMatrix (m + 3) x q := by
  have hu := kry_upper (dM_hess (n := m + 3) x q)
  have h := kry_mul hD.nilp
  obtain ⟨-, h1, -⟩ := upper_inv hu
  have h2 : kry (divisorMatrix (m + 3) x q) * principalNilpotent (m + 3) R *
      (kry (divisorMatrix (m + 3) x q))⁻¹ = divisorMatrix (m + 3) x q := by
    rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one]
  refine ⟨⟨hu, cell hn hD hu h, ?_, ?_⟩, h2⟩
  · intro i j hij
    rw [h2]
    rcases (indec_iff hn i j).1 hij with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [dM_sup x q i j h3 (by omega)]; exact (hD.hq _ (by omega)).neg
    · rw [dM_corner x q i j h3 (by omega)]; exact ((hD.hq _ (by omega)).mul (hD.hq _ (by omega))).neg
  · intro i j hij hij2
    rw [h2]
    rw [inv_iff] at hij
    rw [indec_iff] at hij2
    have := j.isLt
    exact dM_zero x q i j (by omega) (by omega) (by omega) (by omega)

/-- Conjugates of `F` have Hessenberg shape. -/
lemma conj_hess {n : ℕ} {u v : Matrix (Fin n) (Fin n) R} (hu : IsUpperUnipotent u) (hv : IsUpperUnipotent v) :
    Hess (u * principalNilpotent n R * v) := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : j < k
    · rw [hv.1 _ _ h1, mul_zero]
    · rw [Fin.lt_def] at h1
      have := i.isLt
      rw [mulF_succ _ i k ⟨k.val + 1, by omega⟩ rfl, hu.1 _ _ (by rw [Fin.lt_def]; simp; omega), zero_mul]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [mulF_succ _ i j i hij, hu.2, hv.2, one_mul]
    · intro k _ hk
      have hk' : k.val ≠ j.val := fun h => hk (Fin.ext h)
      by_cases h1 : j < k
      · rw [hv.1 _ _ h1, mul_zero]
      · rw [Fin.lt_def] at h1
        have := i.isLt
        rw [mulF_succ _ i k ⟨k.val + 1, by omega⟩ rfl, hu.1 _ _ (by rw [Fin.lt_def]; simp; omega), zero_mul]
    · simp

/-- Every point of the generalised Peterson variety comes from a solution of the relations. -/
lemma backward {m : ℕ} (hn : 3 ≤ m + 3) {u : Matrix (Fin (m + 3)) (Fin (m + 3)) R}
    (hu : u ∈ petersonPoints (divisorPerm (m + 3) hn) R) :
    ∃ x q : ℕ → R, Data m x q ∧ (∀ i, m + 3 ≤ i → x i = 0) ∧ (∀ i, m + 2 ≤ i → q i = 0) ∧
      u = kry (divisorMatrix (m + 3) x q) := by
  obtain ⟨hu1, ⟨b₁, b₂, hb₁, hb₂, hub⟩, hunit, hzero⟩ := hu
  obtain ⟨hv, huv, hvu⟩ := upper_inv hu1
  set M := u * principalNilpotent (m + 3) R * u⁻¹ with hM
  have hH : Hess M := conj_hess hu1 hv
  have hMu : M * u = u * principalNilpotent (m + 3) R := by
    rw [hM, Matrix.mul_assoc, hvu, Matrix.mul_one]
  have hvM : u⁻¹ * M = principalNilpotent (m + 3) R * u⁻¹ := by
    rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hvu, Matrix.one_mul]
  obtain ⟨o, ho⟩ : ∃ o : Fin (m + 3), o.val = m := ⟨⟨m, by omega⟩, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin (m + 3), p.val = m + 1 := ⟨⟨m + 1, by omega⟩, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin (m + 3), l.val = m + 2 := ⟨⟨m + 2, by omega⟩, rfl⟩
  have hl' : l = Fin.last (m + 2) := Fin.ext (by simp [hl])
  have hop : o ≠ p := by simp [Fin.ext_iff, hp, ho]
  have hol : o ≠ l := by simp [Fin.ext_iff, hl, ho]
  have hpl : p ≠ l := by simp [Fin.ext_iff, hp, hl]
  obtain ⟨hc₁, h11, h11'⟩ := lower_inv hb₁
  obtain ⟨hc₂, h22, h22'⟩ := lower_inv hb₂
  set w := divisorPerm (m + 3) hn with hw
  have hwp : w p = 0 := Fin.ext (by rw [hw, perm_val, if_pos hp]; rfl)
  have hrow : ∀ j, u⁻¹ 0 j = b₂⁻¹ 0 0 * b₁⁻¹ p j := by
    intro j
    have h1 : b₁⁻¹ * u = weylMatrix R w⁻¹ * b₂ := by
      rw [hub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h11', Matrix.one_mul]
    have h2 : b₁⁻¹ = weylMatrix R w⁻¹ * (b₂ * u⁻¹) := by
      rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, huv, Matrix.mul_one]
    have h3 : b₁⁻¹ p j = (b₂ * u⁻¹) 0 j := by
      conv_lhs => rw [h2]
      rw [weyl_mul, hwp]
    have h4 : (b₂ * u⁻¹) 0 j = b₂ 0 0 * u⁻¹ 0 j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · intro k _ hk
        rw [hb₂.1 0 k (Fin.pos_of_ne_zero hk), zero_mul]
      · simp
    have h5 : b₂⁻¹ 0 0 * b₂ 0 0 = 1 := by
      have := congrFun (congrFun h22 0) 0
      rw [Matrix.mul_apply, Finset.sum_eq_single 0, Matrix.one_apply_eq] at this
      · rw [mul_comm]; exact this
      · intro k _ hk
        rw [hb₂.1 0 k (Fin.pos_of_ne_zero hk), zero_mul]
      · simp
    rw [h3, h4, ← mul_assoc, h5, one_mul]
  have h0l : u⁻¹ 0 l = 0 := by rw [hrow, hc₁.1 p l (by rw [Fin.lt_def]; omega), mul_zero]
  have h0p : IsUnit (u⁻¹ 0 p) := by rw [hrow]; exact (hc₂.2 0).mul (hc₁.2 p)
  have hMop : IsUnit (M o p) := hunit o p ((indec_iff hn o p).2 (Or.inl ⟨by omega, by omega⟩))
  have hMol : IsUnit (M o l) := hunit o l ((indec_iff hn o l).2 (Or.inr ⟨by omega, by omega⟩))
  obtain ⟨a, ha⟩ := hMop.exists_right_inv
  have hau : IsUnit a := IsUnit.of_mul_eq_one (M o p) (by rw [mul_comm]; exact ha)
  have hzero' : ∀ i j : Fin (m + 3), i.val < j.val → i.val ≠ m + 1 → j.val ≠ i.val + 1 →
      ¬ (j.val = i.val + 2 ∧ j.val = m + 2) → M i j = 0 := by
    intro i j h1 h2 h3 h4
    exact hzero i j ((inv_iff hn i j).2 ⟨h1, h2⟩) (fun h => by
      rcases (indec_iff hn i j).1 h with h5 | h5
      · exact h3 h5.1
      · exact h4 h5)
  have hr : ∀ j, ∑ k, u⁻¹ 0 k * M k j = 0 := by
    intro j
    have := congrFun (congrFun hvM 0) j
    rwa [Fmul_zero _ _ _ (by simp), Matrix.mul_apply] at this
  have hy : M p l = M p p * (M o l * a) := by
    have h1 := hr l
    have h2 := hr p
    rw [sum_three _ o p l hop hol hpl, h0l] at h1
    · rw [sum_three _ o p l hop hol hpl, h0l] at h2
      · have h3 : u⁻¹ 0 p * (M p l - M p p * (M o l * a)) = 0 := by
          linear_combination h1 - M o l * a * h2 + u⁻¹ 0 o * M o l * ha
        exact sub_eq_zero.1 ((h0p.mul_right_eq_zero).1 h3)
      · intro k k1 k2 k3
        have k1' : k.val ≠ o.val := fun h => k1 (Fin.ext h)
        have k2' : k.val ≠ p.val := fun h => k2 (Fin.ext h)
        have k3' : k.val ≠ l.val := fun h => k3 (Fin.ext h)
        have := k.isLt
        rw [hzero' k p (by omega) (by omega) (by omega) (by omega), mul_zero]
    · intro k k1 k2 k3
      have k1' : k.val ≠ o.val := fun h => k1 (Fin.ext h)
      have k2' : k.val ≠ p.val := fun h => k2 (Fin.ext h)
      have k3' : k.val ≠ l.val := fun h => k3 (Fin.ext h)
      have := k.isLt
      rw [hzero' k l (by omega) (by omega) (by omega) (by omega), mul_zero]
  set x : ℕ → R := fun i => if h : i < m + 3 then M ⟨i, h⟩ ⟨i, h⟩ else 0 with hx
  set q : ℕ → R := fun i => if h : i < m + 1 then -M ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    else if i = m + 1 then M o l * a else 0 with hq
  have hxM : ∀ i : Fin (m + 3), x i.val = M i i := fun i => by simp [hx]
  have hqM : ∀ i j : Fin (m + 3), j.val = i.val + 1 → i.val < m + 1 → q i.val = -M i j := by
    intro i j h1 h2
    have : j = ⟨i.val + 1, by omega⟩ := Fin.ext h1
    rw [this]; simp only [hq]; rw [dif_pos h2]
  have hqlast : q (m + 1) = M o l * a := by simp [hq]
  have hMd : M = divisorMatrix (m + 3) x q := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_trichotomy i.val j.val with h | h | h
    · by_cases h1 : j.val = i.val + 1
      · by_cases h2 : j.val < m + 2
        · rw [dM_sup x q i j h1 (by omega), hqM i j h1 (by omega), neg_neg]
        · have e1 : i = p := Fin.ext (by omega)
          have e2 : j = l := Fin.ext (by omega)
          rw [dM_supLast x q i j h1 (by omega), e1, e2, hxM, hp, hqlast, hy]
      · by_cases h2 : j.val = i.val + 2 ∧ j.val = m + 2
        · have e1 : i = o := Fin.ext (by omega)
          have e2 : j = l := Fin.ext (by omega)
          rw [dM_corner x q i j h2.1 (by omega), e1, e2, hqM o p (by omega) (by omega), ho, hqlast]
          linear_combination (-M o l) * ha
        · rw [dM_zero x q i j (by omega) (by omega) h1 (by omega)]
          by_cases h3 : i.val = m + 1
          · omega
          · exact hzero' i j h h3 h1 h2
    · have : i = j := Fin.ext h
      rw [dM_diag x q i j h, hxM, this]
    · by_cases h1 : i.val = j.val + 1
      · rw [dM_sub x q i j h1, hH.2 i j h1]
      · rw [dM_zero x q i j (by omega) h1 (by omega) (by omega), hH.1 i j (by omega)]
  have hP : detP (divisorMatrix (m + 3) x q) = 1 := by rw [← hMd, hM]; exact detP_conj hu1
  refine ⟨x, q, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · have h1 := hqM ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl h
      simp only at h1
      rw [h1]
      exact (hunit _ _ ((indec_iff hn _ _).2 (Or.inl ⟨rfl, by simp; omega⟩))).neg
    · have : i = m + 1 := by omega
      rw [this, hqlast]; exact hMol.mul hau
  · intro i h1 h2
    have : (detP (divisorMatrix (m + 3) x q)).coeff i = 0 := by
      rw [hP, Polynomial.coeff_one, if_neg (by omega)]
    exact this
  · have h1 : (flagMatrix (m + 2) x q).det = 0 := by
      rw [flag_det x q (u⁻¹ 0) (hv.2 0) (fun j => by rw [← hMd]; exact hr j), ← hl', h0l, mul_zero]
    rw [← detP_card] at h1
    exact h1
  · intro i hi; simp [hx]; omega
  · intro i hi
    have h1 : ¬ i < m + 1 := by omega
    have h2 : ¬ i = m + 1 := by omega
    simp only [hq]; rw [dif_neg h1, if_neg h2]
  · rw [← hMd]; exact kry_unique hu1 hMu

end cell

section transfer
variable {R S : Type*} [CommRing R] [CommRing S]

lemma detCoeff_map (f : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : ℕ) :
    detCoeff (M.map f) i = f (detCoeff M i) := by
  rw [detCoeff, detCoeff, ← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 2
  ext a b
  by_cases h : a = b
  · simp [h]
  · simp [Matrix.one_apply_ne h]

lemma divisorMatrix_map (f : R →+* S) (n : ℕ) (x q : ℕ → R) :
    (divisorMatrix n x q).map f = divisorMatrix n (fun i => f (x i)) (fun i => f (q i)) := by
  ext i j
  simp only [divisorMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma flagMatrix_map (f : R →+* S) (n : ℕ) (x q : ℕ → R) :
    (flagMatrix n x q).map f = flagMatrix n (fun i => f (x i)) (fun i => f (q i)) := by
  ext i j
  simp only [flagMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma Data.map {m : ℕ} {x q : ℕ → R} (h : Data m x q) (f : R →+* S) :
    Data m (fun i => f (x i)) (fun i => f (q i)) := by
  refine ⟨fun i hi => (h.hq i hi).map f, fun i h1 h2 => ?_, ?_⟩
  · rw [← divisorMatrix_map, detCoeff_map, h.hE i h1 h2, map_zero]
  · rw [← flagMatrix_map, detCoeff_map, h.hF, map_zero]

lemma kry_map (f : R →+* S) {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (kry M).map f = kry (M.map f) := by
  ext i j
  have := congrFun (congrFun (map_pow f.mapMatrix M j.val) i) 0
  simpa [kry] using this

end transfer

section final

/-- The quotient and localisation map as an algebra homomorphism. -/
noncomputable def phi (n : ℕ) : PolyRing n →ₐ[ℂ] LocalizedQH n :=
  (IsScalarTower.toAlgHom ℂ (QH n) (LocalizedQH n)).comp (Ideal.Quotient.mkₐ ℂ (relations n))

lemma phi_apply (n : ℕ) (f : PolyRing n) : phi n f = cls n f := rfl

lemma phi_rel (n : ℕ) {f : PolyRing n} (hf : f ∈ relations n) : phi n f = 0 := by
  rw [phi_apply, cls, Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]

lemma univData (m : ℕ) :
    Data m (fun i => cls (m + 3) (xVar (m + 3) i)) (fun i => cls (m + 3) (qVar (m + 3) i)) := by
  refine ⟨fun i hi => ?_, fun i h1 h2 => ?_, ?_⟩
  · have h1 : IsUnit (algebraMap (QH (m + 3)) (LocalizedQH (m + 3))
        (∏ i ∈ Finset.range (m + 3 - 1), Ideal.Quotient.mk (relations (m + 3)) (qVar (m + 3) i))) :=
      IsLocalization.Away.algebraMap_isUnit _
    refine isUnit_of_dvd_unit (map_dvd _ ?_) h1
    exact Finset.dvd_prod_of_mem (fun i => Ideal.Quotient.mk (relations (m + 3)) (qVar (m + 3) i))
      (Finset.mem_range.2 (by omega))
  · have h3 := detCoeff_map (phi (m + 3)).toRingHom (divisorMatrix (m + 3) (xVar (m + 3)) (qVar (m + 3))) i
    rw [divisorMatrix_map] at h3
    refine h3.trans (phi_rel _ (Ideal.subset_span (Or.inl ⟨i, h1, by omega, rfl⟩)))
  · have h3 := detCoeff_map (phi (m + 3)).toRingHom (flagMatrix (m + 2) (xVar (m + 3)) (qVar (m + 3))) (m + 2)
    rw [flagMatrix_map] at h3
    exact h3.trans (phi_rel _ (Ideal.subset_span (Or.inr rfl)))

/-- A solution of the relations in `R` gives an algebra homomorphism. -/
lemma exists_hom {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ} {x q : ℕ → R} (hD : Data m x q)
    (hx : ∀ i, m + 3 ≤ i → x i = 0) (hq : ∀ i, m + 2 ≤ i → q i = 0) :
    ∃ f : LocalizedQH (m + 3) →ₐ[ℂ] R,
      (∀ i, f (cls (m + 3) (xVar (m + 3) i)) = x i) ∧ ∀ i, f (cls (m + 3) (qVar (m + 3) i)) = q i := by
  let f₀ : PolyRing (m + 3) →ₐ[ℂ] R :=
    MvPolynomial.aeval (Sum.elim (fun i => x i.val) (fun i => q i.val))
  have hx0 : ∀ i, f₀ (xVar (m + 3) i) = x i := by
    intro i
    rw [xVar, extend]
    split_ifs with h
    · simp [f₀]
    · rw [map_zero, hx i (by omega)]
  have hq0 : ∀ i, f₀ (qVar (m + 3) i) = q i := by
    intro i
    rw [qVar, extend]
    split_ifs with h
    · simp [f₀]
    · rw [map_zero, hq i (by omega)]
  have hker : ∀ a ∈ relations (m + 3), f₀ a = 0 := by
    have : relations (m + 3) ≤ RingHom.ker f₀.toRingHom := by
      rw [relations, Ideal.span_le]
      rintro a (⟨i, h1, h2, rfl⟩ | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker, ← detCoeff_map, divisorMatrix_map]
        have e1 : (fun i => f₀.toRingHom (xVar (m + 3) i)) = x := funext hx0
        have e2 : (fun i => f₀.toRingHom (qVar (m + 3) i)) = q := funext hq0
        rw [e1, e2]; exact hD.hE i h1 (by omega)
      · rw [SetLike.mem_coe, RingHom.mem_ker, ← detCoeff_map, flagMatrix_map]
        have e1 : (fun i => f₀.toRingHom (xVar (m + 3) i)) = x := funext hx0
        have e2 : (fun i => f₀.toRingHom (qVar (m + 3) i)) = q := funext hq0
        rw [e1, e2]; exact hD.hF
    intro a ha
    exact this ha
  let f₁ : QH (m + 3) →ₐ[ℂ] R := Ideal.Quotient.liftₐ (relations (m + 3)) f₀ hker
  have hf₁ : ∀ a, f₁ (Ideal.Quotient.mk (relations (m + 3)) a) = f₀ a := fun a => rfl
  have hun : IsUnit (f₁ (∏ i ∈ Finset.range (m + 3 - 1),
      Ideal.Quotient.mk (relations (m + 3)) (qVar (m + 3) i))) := by
    rw [map_prod]
    refine (IsUnit.prod_iff).2 fun i hi => ?_
    rw [hf₁, hq0]
    have := Finset.mem_range.1 hi
    exact hD.hq i (by omega)
  let f₂ : LocalizedQH (m + 3) →ₐ[ℂ] R := IsLocalization.Away.liftAlgHom _ hun
  have hf₂ : ∀ a, f₂ (cls (m + 3) a) = f₀ a := by
    intro a
    have := IsLocalization.Away.lift_eq (S := LocalizedQH (m + 3)) _ (g := f₁.toRingHom) hun
      (Ideal.Quotient.mk (relations (m + 3)) a)
    exact this
  exact ⟨f₂, fun i => by rw [hf₂, hx0], fun i => by rw [hf₂, hq0]⟩

/-- An algebra homomorphism is determined by the images of the variables. -/
lemma hom_ext {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ} {f g : LocalizedQH (m + 3) →ₐ[ℂ] R}
    (hx : ∀ i, i < m + 3 → f (cls (m + 3) (xVar (m + 3) i)) = g (cls (m + 3) (xVar (m + 3) i)))
    (hq : ∀ i, i < m + 2 → f (cls (m + 3) (qVar (m + 3) i)) = g (cls (m + 3) (qVar (m + 3) i))) :
    f = g := by
  have h1 : f.comp (phi (m + 3)) = g.comp (phi (m + 3)) := by
    apply MvPolynomial.algHom_ext
    rintro (i | i)
    · have := hx i.val i.isLt
      have h2 : xVar (m + 3) i.val = MvPolynomial.X (Sum.inl i) := by simp [xVar, extend]
      rw [h2] at this; exact this
    · have := hq i.val (by have := i.isLt; omega)
      have h2 : qVar (m + 3) i.val = MvPolynomial.X (Sum.inr i) := by
        have := i.isLt
        rw [qVar, extend, dif_pos this]
      rw [h2] at this; exact this
  apply IsLocalization.algHom_ext (Submonoid.powers (∏ i ∈ Finset.range (m + 3 - 1),
      Ideal.Quotient.mk (relations (m + 3)) (qVar (m + 3) i)))
  apply Ideal.Quotient.algHom_ext
  exact h1

lemma solution_aux (m : ℕ) (hn : 3 ≤ m + 3) :
    ∃ U : Matrix (Fin (m + 3)) (Fin (m + 3)) (LocalizedQH (m + 3)),
      (∀ (R : Type) [CommRing R] [Algebra ℂ R],
        Set.BijOn (fun f : LocalizedQH (m + 3) →ₐ[ℂ] R => U.map f) Set.univ
          (petersonPoints (divisorPerm (m + 3) hn) R)) ∧
      (∀ i j : Fin (m + 3), j.val = i.val + 1 →
        U i j = ∑ k ∈ Finset.range (i.val + 1), cls (m + 3) (xVar (m + 3) k)) ∧
      (∀ i j : Fin (m + 3), j.val = i.val + 1 → j.val + 1 < m + 3 →
        (U * principalNilpotent (m + 3) (LocalizedQH (m + 3)) * U⁻¹) i j = -cls (m + 3) (qVar (m + 3) i.val)) ∧
      (∀ i j : Fin (m + 3), j.val = i.val + 2 → j.val + 1 = m + 3 →
        (U * principalNilpotent (m + 3) (LocalizedQH (m + 3)) * U⁻¹) i j =
          -(cls (m + 3) (qVar (m + 3) i.val) * cls (m + 3) (qVar (m + 3) (i.val + 1)))) := by
  set xA : ℕ → LocalizedQH (m + 3) := fun i => cls (m + 3) (xVar (m + 3) i) with hxA
  set qA : ℕ → LocalizedQH (m + 3) := fun i => cls (m + 3) (qVar (m + 3) i) with hqA
  have hA : Data m xA qA := univData m
  have hmap : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (f : LocalizedQH (m + 3) →ₐ[ℂ] R),
      (kry (divisorMatrix (m + 3) xA qA)).map f =
        kry (divisorMatrix (m + 3) (fun i => f (xA i)) (fun i => f (qA i))) := by
    intro R _ _ f
    have h1 := kry_map f.toRingHom (divisorMatrix (m + 3) xA qA)
    rw [divisorMatrix_map] at h1
    exact h1
  refine ⟨kry (divisorMatrix (m + 3) xA qA), ?_, ?_, ?_, ?_⟩
  · intro R _ _
    refine ⟨?_, ?_, ?_⟩
    · intro f _
      simp only
      rw [hmap]
      exact (forward hn (hA.map f.toRingHom)).1
    · intro f _ g _ hfg
      simp only at hfg
      rw [hmap, hmap] at hfg
      have h1 := (forward hn (hA.map f.toRingHom)).2
      have h2 := (forward hn (hA.map g.toRingHom)).2
      have h3 : divisorMatrix (m + 3) (fun i => f (xA i)) (fun i => f (qA i)) =
          divisorMatrix (m + 3) (fun i => g (xA i)) (fun i => g (qA i)) := by
        refine h1.symm.trans (Eq.trans ?_ h2)
        have h4 : kry (divisorMatrix (m + 3) (fun i => f.toRingHom (xA i)) (fun i => f.toRingHom (qA i))) =
          kry (divisorMatrix (m + 3) (fun i => g.toRingHom (xA i)) (fun i => g.toRingHom (qA i))) := hfg
        rw [h4]
      have hq1 : ∀ i, i < m + 1 → f (qA i) = g (qA i) := by
        intro i hi
        have := congrFun (congrFun h3 ⟨i, by omega⟩) ⟨i + 1, by omega⟩
        rw [dM_sup _ _ _ _ rfl (by simp; omega), dM_sup _ _ _ _ rfl (by simp; omega)] at this
        exact neg_injective this
      apply hom_ext
      · intro i hi
        have := congrFun (congrFun h3 ⟨i, hi⟩) ⟨i, hi⟩
        rw [dM_diag _ _ _ _ rfl, dM_diag _ _ _ _ rfl] at this
        exact this
      · intro i hi
        rcases Nat.lt_or_ge i (m + 1) with h | h
        · exact hq1 i h
        · have hi' : i = m + 1 := by omega
          subst hi'
          have h4 := congrFun (congrFun h3 ⟨m, by omega⟩) ⟨m + 2, by omega⟩
          rw [dM_corner _ _ _ _ rfl rfl, dM_corner _ _ _ _ rfl rfl] at h4
          have h5 := neg_injective h4
          simp only at h5
          rw [hq1 m (by omega)] at h5
          exact (((hA.hq m (by omega)).map g).mul_right_inj).1 h5
    · intro u hu
      obtain ⟨x, q, hD, hx, hq, rfl⟩ := backward hn hu
      obtain ⟨f, hf1, hf2⟩ := exists_hom hD hx hq
      refine ⟨f, Set.mem_univ _, ?_⟩
      simp only
      rw [hmap]
      have e1 : (fun i => f (xA i)) = x := funext hf1
      have e2 : (fun i => f (qA i)) = q := funext hf2
      rw [e1, e2]
  · intro i j hij
    have h1 := kry_super (dM_hess xA qA) xA (fun i => dM_diag xA qA i i rfl) i.val i.isLt
    rw [← hij] at h1 ⊢
    exact h1
  · intro i j h1 h2
    rw [(forward hn hA).2, dM_sup xA qA i j h1 h2]
  · intro i j h1 h2
    rw [(forward hn hA).2, dM_corner xA qA i j h1 h2]

end final

end LTSProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30242_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact LTSProof.solution_aux m hn
