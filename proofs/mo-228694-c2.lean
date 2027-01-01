import OMAStatements.S_mo_228694_c2
import Mathlib

namespace W6a
open OMA.S_mo_228694_c2

lemma X_transpose {n : ℕ} (hn : Odd n) (M : Matrix (Fin n) (Fin n) Bool) :
    X M.transpose = - X M := by
  have h1 : X M.transpose = ∏ i : Fin n, ∏ j : Fin n,
      (-1 : ℤ) * ((∑ k : Fin n, val (M i k)) - ∑ k : Fin n, val (M k j)) := by
    unfold X
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  rw [h1]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hn.neg_one_pow, hn.neg_one_pow]
  simp [X]

lemma odd_case (n : ℕ) (hn : Odd n) : expect n = 0 := by
  have h : (∑ M : Matrix (Fin n) (Fin n) Bool, (X M : ℚ))
      = ∑ M : Matrix (Fin n) (Fin n) Bool, -(X M : ℚ) := by
    refine Fintype.sum_equiv
      (⟨Matrix.transpose, Matrix.transpose, fun M => M.transpose_transpose,
        fun M => M.transpose_transpose⟩ :
        Matrix (Fin n) (Fin n) Bool ≃ Matrix (Fin n) (Fin n) Bool) _ _ fun M => ?_
    simp [X_transpose hn M]
  rw [Finset.sum_neg_distrib] at h
  have h0 : (∑ M : Matrix (Fin n) (Fin n) Bool, (X M : ℚ)) = 0 := by linarith
  simp [expect, h0]

lemma X_two (M : Matrix (Fin 2) (Fin 2) Bool) :
    X M = ((val (M 0 1) - val (M 1 0)) * (val (M 0 0) - val (M 1 1))) ^ 2 := by
  simp only [X, Fin.prod_univ_two, Fin.sum_univ_two]
  ring

lemma val_sub_ne (a b : Bool) : val a - val b ≠ 0 ↔ a ≠ b := by
  cases a <;> cases b <;> simp [val]

lemma sum_two : (∑ M : Matrix (Fin 2) (Fin 2) Bool, X M) = 4 := by
  decide +kernel

end W6a

theorem OMA.solution : type_of% @OMA.S_mo_228694_c2.main := by
  refine ⟨W6a.odd_case, fun M => ⟨?_, ?_⟩, ?_⟩
  · rw [W6a.X_two]; positivity
  · rw [W6a.X_two, sq_pos_iff, mul_ne_zero_iff, W6a.val_sub_ne, W6a.val_sub_ne, and_comm]
  · have h := W6a.sum_two
    have h' : (∑ M : Matrix (Fin 2) (Fin 2) Bool,
        (OMA.S_mo_228694_c2.X M : ℚ)) = 4 := by exact_mod_cast h
    unfold OMA.S_mo_228694_c2.expect
    rw [h']; norm_num
