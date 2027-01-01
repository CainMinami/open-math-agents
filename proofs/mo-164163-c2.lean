import OMAStatements.S_mo_164163_c2
import Mathlib

/-!
Part 1 is block elimination. Part 2 takes `Q = L Lᵀ` with `L` the lower bidiagonal difference matrix, whose inverse is the
all-ones lower triangular matrix, and `B = (I | ... | I)`, so that `S = k Q⁻¹` has positive entries.
-/

namespace KKT164163

open Matrix OMA.S_mo_164163_c2

lemma repeated_posDef {n : ℕ} (k : ℕ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (repeated k Q).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · unfold repeated Matrix.IsHermitian
    rw [blockDiagonal_conjTranspose]
    congr 1
    funext _
    exact hQ.isHermitian
  · intro x hx
    have h : star x ⬝ᵥ (repeated k Q *ᵥ x) =
        ∑ t : Fin k, (star (fun j => x (j, t)) ⬝ᵥ (Q *ᵥ fun j => x (j, t))) := by
      simp only [dotProduct, Matrix.mulVec, repeated, blockDiagonal_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [h]
    obtain ⟨⟨i, t⟩, hit⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun s _ => hQ.posSemidef.dotProduct_mulVec_nonneg _) ⟨t, Finset.mem_univ _, ?_⟩
    exact hQ.dotProduct_mulVec_pos (Function.ne_iff.mpr ⟨i, hit⟩)

lemma repeated_inv {n : ℕ} (k : ℕ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (repeated k Q)⁻¹ = repeated k Q⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  unfold repeated
  rw [← blockDiagonal_mul]
  have h : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)
  simp only [h]
  exact blockDiagonal_one

lemma solveCopies_eq {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (v : Fin n × Fin k → ℝ) :
    solveCopies Q v = (repeated k Q)⁻¹ *ᵥ v := by
  rw [repeated_inv k hQ]
  funext ⟨i, t⟩
  simp [solveCopies, Matrix.mulVec, dotProduct, repeated, blockDiagonal_apply, Fintype.sum_prod_type]

lemma schur_posDef {n k m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n × Fin k) ℝ}
    (hQ : Q.PosDef) (hB : Function.Injective Bᵀ.mulVec) : (schur Q B).PosDef := by
  have h := (repeated_posDef k hQ).inv.mul_mul_conjTranspose_same (B := B) (by
    intro v w hvw
    apply hB
    simpa [Matrix.mulVec_transpose] using hvw)
  simpa [schur, conjTranspose_eq_transpose_of_trivial] using h

lemma solve_iff {n k m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n × Fin k) ℝ}
    (hQ : Q.PosDef) (hB : Function.Injective Bᵀ.mulVec) (b x : Fin n × Fin k → ℝ) (c y : Fin m → ℝ) :
    fromBlocks (repeated k Q) Bᵀ B 0 *ᵥ Sum.elim x y = Sum.elim b c ↔
      y = (schur Q B)⁻¹ *ᵥ (B *ᵥ solveCopies Q b - c) ∧ x = solveCopies Q (b - Bᵀ *ᵥ y) := by
  have hSu := (Matrix.isUnit_iff_isUnit_det _).mp (schur_posDef hQ hB).isUnit
  have hQu := (Matrix.isUnit_iff_isUnit_det _).mp (repeated_posDef k hQ).isUnit
  have hsys : fromBlocks (repeated k Q) Bᵀ B 0 *ᵥ Sum.elim x y = Sum.elim b c ↔
      repeated k Q *ᵥ x + Bᵀ *ᵥ y = b ∧ B *ᵥ x = c := by
    rw [fromBlocks_mulVec, Sum.elim_eq_iff]
    simp
  have hx : repeated k Q *ᵥ x + Bᵀ *ᵥ y = b ↔ x = (repeated k Q)⁻¹ *ᵥ (b - Bᵀ *ᵥ y) := by
    constructor
    · rintro rfl
      rw [add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQu, one_mulVec]
    · rintro rfl
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQu, one_mulVec, sub_add_cancel]
  have hS : B *ᵥ ((repeated k Q)⁻¹ *ᵥ (b - Bᵀ *ᵥ y)) = B *ᵥ ((repeated k Q)⁻¹ *ᵥ b) - schur Q B *ᵥ y := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    congr 1
    simp only [schur, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hsys, hx, solveCopies_eq hQ, solveCopies_eq hQ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [h1, hS] at h2
    rw [← h2, sub_sub_cancel, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSu, one_mulVec]
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have h3 : schur Q B *ᵥ y = B *ᵥ ((repeated k Q)⁻¹ *ᵥ b) - c := by
      rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSu, one_mulVec]
    rw [h2, hS, h3, sub_sub_cancel]

/-- The lower bidiagonal difference matrix. -/
def diffM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l => (if l = i then 1 else 0) - (if (l : ℕ) + 1 = i then 1 else 0)

/-- The all-ones lower triangular matrix. -/
def triM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => if (j : ℕ) ≤ i then 1 else 0

lemma diff_mul_tri (n : ℕ) : diffM n * triM n = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [diffM, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
  have h2 : ∑ l : Fin n, (if (l : ℕ) + 1 = i then triM n l j else 0) = if (j : ℕ) + 1 ≤ i then 1 else 0 := by
    by_cases h0 : (i : ℕ) = 0
    · rw [Finset.sum_eq_zero (fun l _ => if_neg (by omega)), if_neg (by omega)]
    · rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin n)]
      · rw [if_pos (by simp; omega)]
        simp only [triM]
        congr 1
        apply propext; omega
      · intro l _ hl
        rw [if_neg]
        intro h; exact hl (Fin.ext (by simp; omega))
      · simp
  rw [h2, Matrix.one_apply]
  simp only [triM]
  by_cases h : i = j
  · subst h; simp
  · have h' : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
    rw [if_neg h]
    by_cases h3 : (j : ℕ) ≤ i
    · rw [if_pos h3, if_pos (by omega), sub_self]
    · rw [if_neg h3, if_neg (by omega), sub_self]

/-- The tridiagonal matrix `L Lᵀ`. -/
def triQ (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := diffM n * (diffM n)ᵀ

lemma tri_mul_diff (n : ℕ) : triM n * diffM n = 1 := mul_eq_one_comm.mp (diff_mul_tri n)

lemma triQ_posDef (n : ℕ) : (triQ n).PosDef := by
  have h := Matrix.PosDef.mul_conjTranspose_self (diffM n) (by
    intro v w hvw
    have h1 := congrArg (fun z => z ᵥ* triM n) hvw
    simpa [Matrix.vecMul_vecMul, diff_mul_tri] using h1)
  simpa [triQ, conjTranspose_eq_transpose_of_trivial] using h

lemma triQ_inv (n : ℕ) : (triQ n)⁻¹ = (triM n)ᵀ * triM n := by
  refine Matrix.inv_eq_right_inv ?_
  unfold triQ
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diffM n)ᵀ, ← Matrix.transpose_mul, tri_mul_diff,
    Matrix.transpose_one, Matrix.one_mul, diff_mul_tri]

lemma triQ_inv_pos {n : ℕ} (i j : Fin n) : 0 < (triQ n)⁻¹ i j := by
  rw [triQ_inv, Matrix.mul_apply]
  have hn : 0 < n := i.pos
  refine Finset.sum_pos' (fun l _ => ?_) ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
  · simp only [Matrix.transpose_apply, triM]
    split_ifs <;> norm_num
  · simp only [Matrix.transpose_apply, triM]
    rw [if_pos (show (i : ℕ) ≤ n - 1 by omega), if_pos (show (j : ℕ) ≤ n - 1 by omega)]
    norm_num

lemma triQ_band {n : ℕ} (i j : Fin n) (h : triQ n i j ≠ 0) : (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1 := by
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rwa [triQ, Matrix.mul_apply] at h)
  have h1 : ∀ a b : Fin n, diffM n a b ≠ 0 → (b : ℕ) = a ∨ (b : ℕ) + 1 = a := by
    intro a b hab
    by_contra hc
    push Not at hc
    apply hab
    simp only [diffM]
    rw [if_neg (fun h => hc.1 (congrArg Fin.val h)), if_neg hc.2, sub_zero]
  have h2 := h1 i l (left_ne_zero_of_mul hl)
  have h3 := h1 j l (right_ne_zero_of_mul hl)
  omega

/-- The constraint matrix `(I | ... | I)`. -/
def copies (n k : ℕ) : Matrix (Fin n) (Fin n × Fin k) ℝ := fun i p => if p.1 = i then 1 else 0

lemma schur_copies {n k : ℕ} (i j : Fin n) :
    schur (triQ n) (copies n k) i j = k * (triQ n)⁻¹ i j := by
  unfold schur
  rw [repeated_inv k (triQ_posDef n), Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, copies, repeated, blockDiagonal_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq', Finset.sum_ite_irrel]

end KKT164163

open KKT164163 Matrix OMA.S_mo_164163_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_164163_c2.main := by
  refine ⟨fun n k m Q B hQ hB => ⟨schur_posDef hQ hB, fun b x c y => solve_iff hQ hB b x c y⟩,
    fun n k hn hk => ⟨triQ n, copies n k, triQ_posDef n, ?_, triQ_band, ?_, ?_, ?_⟩⟩
  · intro v w hvw
    funext i
    have h := congrFun hvw (i, ⟨0, hk⟩)
    simpa [Matrix.mulVec, dotProduct, copies] using h
  · intro p
    rw [Finset.card_eq_one]
    exact ⟨p.1, by ext i; simp [copies, eq_comm]⟩
  · intro i
    have h : (Finset.univ.filter fun p : Fin n × Fin k => copies n k i p ≠ 0) =
        Finset.univ.image (fun t : Fin k => (i, t)) := by
      ext ⟨a, t⟩; simp [copies, eq_comm]
    rw [h, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    simp
  · intro i j
    rw [schur_copies]
    exact mul_pos (by exact_mod_cast hk) (triQ_inv_pos i j)
