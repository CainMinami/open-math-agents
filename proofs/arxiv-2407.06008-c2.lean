import OMAStatements.S_arxiv_2407_06008_c2
import Mathlib

namespace KC2_2407_06008

open Polynomial OMA.S_arxiv_2407_06008_c2

/-- The one-dimensional entry: 1 + q^2 on the diagonal, -q for adjacent intervals. -/
noncomputable def t (i k : ℕ) : Polynomial ℤ :=
  if i = k then 1 + X ^ 2 else if i + 1 = k ∨ k + 1 = i then -X else 0

/-- The q-intersection matrix of n + 1 points on a line. -/
noncomputable def T (n : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  Matrix.of fun i j => t i j

lemma entry_eq (i j k l : ℕ) :
    (if Near i k ∧ Near j l then (-X) ^ sep i j k l * (1 + X ^ 2) ^ (2 - sep i j k l) else 0)
      = t i k * t j l := by
  unfold Near sep t
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp only [h1, h2, true_or, true_and,
    and_true, if_true, if_false, false_or] <;> (try split_ifs) <;>
    first | (exfalso; tauto) | ring

lemma sub_shift {m N : ℕ} (c : ℕ) (f g : Fin m → Fin N) (hf : ∀ i, (f i : ℕ) = i + c)
    (hg : ∀ j, (g j : ℕ) = j + c) : (T N).submatrix f g = T m := by
  ext i j
  simp only [T, t, Matrix.submatrix_apply, Matrix.of_apply, hf, hg]
  have e1 : ((i : ℕ) + c = j + c) ↔ (i : ℕ) = j := by omega
  have e2 : ((i : ℕ) + c + 1 = j + c) ↔ (i : ℕ) + 1 = j := by omega
  have e3 : ((j : ℕ) + c + 1 = i + c) ↔ (j : ℕ) + 1 = i := by omega
  simp only [e1, e2, e3]

lemma det_rec (n : ℕ) :
    (T (n + 2)).det = (1 + X ^ 2) * (T (n + 1)).det - X ^ 2 * (T n).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ j : Fin n, (-1 : Polynomial ℤ) ^ ((j.succ.succ : Fin (n + 2)) : ℕ) *
      T (n + 2) 0 j.succ.succ * ((T (n + 2)).submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
    intro j
    have : T (n + 2) 0 j.succ.succ = 0 := by
      have hv : ((j.succ.succ : Fin (n + 2)) : ℕ) = j + 2 := by simp
      have h0 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
      simp only [T, t, Matrix.of_apply, hv, h0]
      split_ifs <;> first | rfl | simp_all
    rw [this]; ring
  rw [Finset.sum_eq_zero (fun j _ => hrest j), add_zero]
  have h0 : (T (n + 2)).submatrix Fin.succ (Fin.succAbove 0) = T (n + 1) :=
    sub_shift 1 _ _ (fun i => by simp) (fun j => by simp)
  have hM : ((T (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det = -X * (T n).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hrest2 : ∀ i : Fin n, (-1 : Polynomial ℤ) ^ ((i.succ : Fin (n + 1)) : ℕ) *
        (T (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) i.succ 0 *
        (((T (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
          i.succ.succAbove Fin.succ).det = 0 := by
      intro i
      have : (T (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) i.succ 0 = 0 := by
        have hv : ((i.succ.succ : Fin (n + 2)) : ℕ) = i + 2 := by simp
        have h0 : ((Fin.succAbove (Fin.succ 0) (0 : Fin (n + 1)) : Fin (n + 2)) : ℕ) = 0 := by simp
        simp only [T, t, Matrix.submatrix_apply, Matrix.of_apply, hv, h0]
        split_ifs <;> first | rfl | simp_all
      rw [this]; ring
    rw [Finset.sum_eq_zero (fun i _ => hrest2 i), add_zero]
    have hsub : ((T (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
        (Fin.succAbove 0) Fin.succ = T n := by
      rw [Matrix.submatrix_submatrix]
      exact sub_shift 2 _ _ (fun i => by simp) (fun j => by simp)
    rw [hsub]
    have h00 : (T (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0)) 0 0 = -X := by
      simp [T, t]
    rw [h00]; simp
  rw [h0, hM]
  have h01 : T (n + 2) 0 (Fin.succ 0) = -X := by simp [T, t]
  have h00 : T (n + 2) 0 0 = 1 + X ^ 2 := by simp [T, t]
  rw [h01, h00]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, zero_add, pow_one]
  ring

lemma qInt_succ (m : ℕ) : qInt (m + 1) = 1 + X ^ 2 * qInt m := by
  unfold qInt
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [mul_zero, pow_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_add]; ring_nf

lemma det_T : ∀ n, (T n).det = qInt (n + 1) ∧ (T (n + 1)).det = qInt (n + 2) := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp [qInt]
    · rw [Matrix.det_fin_one]
      simp [T, t, qInt, Finset.sum_range_succ]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [det_rec, ih.1, ih.2, qInt_succ (n + 2), qInt_succ (n + 1)]
    ring

lemma grid_eq (a b : ℕ) : gridMatrix a b = Matrix.kroneckerMap (· * ·) (T a) (T b) := by
  refine Matrix.ext fun ⟨i, j⟩ ⟨k, l⟩ => ?_
  simp only [gridMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply, T]
  exact entry_eq i j k l

end KC2_2407_06008

open KC2_2407_06008 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06008_c2.main := by
  intro a b
  rw [grid_eq, Matrix.det_kronecker, (det_T a).1, (det_T b).1]
  simp [Fintype.card_fin]
