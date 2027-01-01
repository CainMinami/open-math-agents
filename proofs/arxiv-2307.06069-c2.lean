import OMAStatements.S_arxiv_2307_06069_c2
import Mathlib

namespace KC2_2307_06069

open OMA.S_arxiv_2307_06069_c2

lemma Tb_pow_nat (k : ℕ) : Tb ^ k = !![1, 2 * (k : ℚ); 0, 1] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Tb, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Tb_zpow (m : ℤ) : Tb ^ m = !![1, 2 * (m : ℚ); 0, 1] := by
  rcases m with k | k
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, Tb_pow_nat, Int.cast_natCast]
  · rw [zpow_negSucc, Tb_pow_nat]
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma TS (m : ℤ) : Tb ^ m * Sb = !![-(m : ℚ), 2; -1 / 2, 0] := by
  rw [Tb_zpow]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sb, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma sub_shift {m N : ℕ} (c : ℕ) (b : Fin N → ℤ) (f g : Fin m → Fin N) (hf : ∀ i, (f i : ℕ) = i + c)
    (hg : ∀ j, (g j : ℕ) = j + c) :
    (chain N b).submatrix f g = chain m (fun i => b (f i)) := by
  ext i j
  simp only [chain, Matrix.submatrix_apply, Matrix.of_apply, hf, hg]
  have e1 : ((i : ℕ) + c = j + c) ↔ (i : ℕ) = j := by omega
  have e2 : ((i : ℕ) + c + 1 = j + c) ↔ (i : ℕ) + 1 = j := by omega
  have e3 : ((j : ℕ) + c + 1 = i + c) ↔ (j : ℕ) + 1 = i := by omega
  simp only [e1, e2, e3]

lemma det_rec (n : ℕ) (b : Fin (n + 2) → ℤ) :
    (chain (n + 2) b).det =
      (b 0 : ℚ) * (chain (n + 1) (Fin.tail b)).det - (chain n (Fin.tail (Fin.tail b))).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ j : Fin n, (-1 : ℚ) ^ ((j.succ.succ : Fin (n + 2)) : ℕ) *
      chain (n + 2) b 0 j.succ.succ * ((chain (n + 2) b).submatrix Fin.succ j.succ.succ.succAbove).det
        = 0 := by
    intro j
    have : chain (n + 2) b 0 j.succ.succ = 0 := by
      have hv : ((j.succ.succ : Fin (n + 2)) : ℕ) = j + 2 := by simp
      have h0 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
      simp only [chain, Matrix.of_apply, hv, h0]
      split_ifs <;> first | rfl | simp_all
    rw [this]; ring
  rw [Finset.sum_eq_zero (fun j _ => hrest j), add_zero]
  have h0 : (chain (n + 2) b).submatrix Fin.succ (Fin.succAbove 0) = chain (n + 1) (Fin.tail b) :=
    sub_shift 1 b _ _ (fun i => by simp) (fun j => by simp)
  have hM : ((chain (n + 2) b).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det =
      (chain n (Fin.tail (Fin.tail b))).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hrest2 : ∀ i : Fin n, (-1 : ℚ) ^ ((i.succ : Fin (n + 1)) : ℕ) *
        (chain (n + 2) b).submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) i.succ 0 *
        (((chain (n + 2) b).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
          i.succ.succAbove Fin.succ).det = 0 := by
      intro i
      have : (chain (n + 2) b).submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) i.succ 0 = 0 := by
        have hv : ((i.succ.succ : Fin (n + 2)) : ℕ) = i + 2 := by simp
        have h0 : ((Fin.succAbove (Fin.succ 0) (0 : Fin (n + 1)) : Fin (n + 2)) : ℕ) = 0 := by simp
        simp only [chain, Matrix.submatrix_apply, Matrix.of_apply, hv, h0]
        split_ifs <;> first | rfl | simp_all
      rw [this]; ring
    rw [Finset.sum_eq_zero (fun i _ => hrest2 i), add_zero]
    have hsub : ((chain (n + 2) b).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
        (Fin.succAbove 0) Fin.succ = chain n (Fin.tail (Fin.tail b)) := by
      rw [Matrix.submatrix_submatrix]
      exact sub_shift 2 b _ _ (fun i => by simp) (fun j => by simp)
    rw [hsub]
    have h00 : (chain (n + 2) b).submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) 0 0 = 1 := by
      simp [chain]
    rw [h00]; simp
  rw [h0, hM]
  have h01 : chain (n + 2) b 0 (Fin.succ 0) = 1 := by simp [chain]
  have h00 : chain (n + 2) b 0 0 = (b 0 : ℚ) := by simp [chain]
  rw [h01, h00]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, zero_add, pow_one]
  ring

lemma step (m : ℤ) (w : Fin 2 → ℚ) :
    (Tb ^ m * Sb).mulVec w 0 = -(m : ℚ) * w 0 + 2 * w 1 ∧ (Tb ^ m * Sb).mulVec w 1 = -1 / 2 * w 0 := by
  rw [TS]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma key : ∀ (n : ℕ) (b : Fin (n + 1) → ℤ),
    (word (n + 1) b).mulVec ![1, 0] 0 = (-1) ^ (n + 1) * (chain (n + 1) b).det ∧
    (word (n + 1) b).mulVec ![1, 0] 1 = (-1) ^ (n + 1) * (chain n (Fin.tail b)).det / 2 := by
  intro n
  induction n with
  | zero =>
    intro b
    simp only [word, mul_one]
    obtain ⟨h1, h2⟩ := step (b 0) ![1, 0]
    rw [h1, h2, Matrix.det_fin_one]
    simp [chain]
  | succ n ih =>
    intro b
    obtain ⟨i1, i2⟩ := ih (Fin.tail b)
    have hw : word (n + 2) b = Tb ^ (b 0) * Sb * word (n + 1) (Fin.tail b) := rfl
    rw [hw, ← Matrix.mulVec_mulVec]
    obtain ⟨h1, h2⟩ := step (b 0) ((word (n + 1) (Fin.tail b)).mulVec ![1, 0])
    rw [h1, h2, i1, i2, det_rec]
    constructor <;> ring

end KC2_2307_06069

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06069_c2.main := KC2_2307_06069.key
