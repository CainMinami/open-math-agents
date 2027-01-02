import OMAStatements.S_mo_302130_c2
import Mathlib

namespace OMA.P_mo_302130_c2

open Polynomial Matrix Finset
open scoped Nat

/-! The route (binomial factorisation into two power matrices, Vandermonde factors, the factors
n of the columns 1 and n - 1) is the one in Darij Grinberg's comments on the question page. -/

/-- The unsigned Stirling numbers of the first kind. -/
noncomputable def c (n k : ℕ) : ℕ := (ascPochhammer ℕ n).coeff k

/-- The power matrix on the nodes 0, ..., n. -/
def V (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := vandermonde fun i => (i : ℤ)

lemma top_one (n : ℕ) : c n n = 1 := by
  simpa [c, ascPochhammer_natDegree] using (monic_ascPochhammer ℕ n).coeff_natDegree

lemma top_two (n : ℕ) : 2 * c (n + 1) n = (n + 1) * n := by
  induction n with
  | zero => simp [c]
  | succ n ih =>
    rw [c, ascPochhammer_succ_right, mul_add, coeff_add, coeff_mul_X, coeff_mul_natCast, ← c, ← c,
      top_one]
    push_cast
    linear_combination ih

/-- Leaving out the power `j` multiplies the Vandermonde determinant by `c n j`. -/
lemma minor (n : ℕ) (j : Fin (n + 1)) :
    ((V n).submatrix Fin.castSucc j.succAbove).det
      = ((V n).submatrix Fin.castSucc Fin.castSucc).det * c n j := by
  set A := (V n).updateRow (Fin.last n) (Pi.single (Fin.last n) 1) with hA
  have hq : A *ᵥ (fun k : Fin (n + 1) => (-1) ^ (n + (k : ℕ)) * (c n k : ℤ))
      = Pi.single (Fin.last n) 1 := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [hA, mulVec, top_one, ← two_mul, pow_mul]
    | cast i =>
      have h := ascPochhammer_eval_neg_coe_nat_of_lt (R := ℤ) i.2
      rw [eval_eq_sum_range' (n := n + 1) (by simp [ascPochhammer_natDegree]),
        ← Fin.sum_univ_eq_sum_range] at h
      rw [Pi.single_eq_of_ne i.castSucc_lt_last.ne, ← mul_zero ((-1 : ℤ) ^ n), ← h, mul_sum]
      simp only [mulVec, dotProduct]
      refine sum_congr rfl fun k _ => ?_
      rw [hA, updateRow_ne i.castSucc_lt_last.ne, neg_pow (i.val : ℤ)]
      rw [← ascPochhammer_map (Nat.castRingHom ℤ), coeff_map]
      simp [V, c]
      ring
  have key (j : Fin (n + 1)) : A.det * c n j = ((V n).submatrix Fin.castSucc j.succAbove).det := by
    have h := congrFun (congrArg (A.adjugate *ᵥ ·) hq) j
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_single_one, col_apply,
      adjugate_fin_succ_eq_det_submatrix, hA, submatrix_updateRow_succAbove, Fin.succAbove_last,
      ← hA] at h
    refine mul_left_cancel₀ (pow_ne_zero (n + j) (by norm_num : (-1 : ℤ) ≠ 0)) ?_
    rw [Pi.smul_apply, smul_eq_mul, Fin.val_last] at h
    linear_combination h
  have h := key (Fin.last n)
  simp [top_one] at h
  rw [← key, h]

lemma sign_rev (n : ℕ) : (Equiv.Perm.sign (@Fin.revPerm n) : ℤ) = (-1) ^ (n * (n - 1) / 2) := by
  have h (i : Fin n) : ∏ j ∈ Ioi i, (if i.revPerm < j.revPerm then (1 : ℤˣ) else -1)
      = (-1) ^ (n - 1 - i) := by
    rw [← Fin.card_Ioi, ← prod_const]
    exact prod_congr rfl fun j hj => if_neg (by simpa using (mem_Ioi.1 hj).le)
  simp_rw [Equiv.Perm.sign_eq_prod_prod_Ioi, h, prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i => n - 1 - i), sum_range_reflect (fun i => i), sum_range_id]
  simp

lemma det_formula (n : ℕ) :
    (of fun i j : Fin n => ((i : ℤ) + j) ^ n).det
      = (-1) ^ (n * (n - 1) / 2) * ((V n).submatrix Fin.castSucc Fin.castSucc).det ^ 2
        * ∑ k : Fin (n + 1), ((c n (n - k) * c n k * ∏ j ∈ univ.erase k, n.choose j : ℕ) : ℤ) := by
  have hM : of (fun i j : Fin (n + 1) => ((i : ℤ) + j) ^ n)
      = V n * diagonal (fun k : Fin (n + 1) => (n.choose k : ℤ))
        * ((V n).submatrix id Fin.revPerm)ᵀ := by
    ext i j
    rw [mul_apply, of_apply, add_pow, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    simp [V]
    ring
  have h1 : (of fun i j : Fin n => ((i : ℤ) + j) ^ n).det
      = (of fun i j : Fin (n + 1) => ((i : ℤ) + j) ^ n).adjugate (Fin.last n) (Fin.last n) := by
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    rfl
  rw [h1, hM, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_diagonal, mul_apply, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hW : ((V n).submatrix id Fin.revPerm).submatrix (Fin.last n).succAbove k.succAbove
      = ((V n).submatrix Fin.castSucc k.rev.succAbove).submatrix id Fin.revPerm := by
    ext i j
    simp [Fin.rev_succAbove]
  have h2 : ((-1 : ℤ) ^ (n + k)) ^ 2 = 1 := by simp [← pow_mul, pow_mul']
  rw [diagonal_mul, ← adjugate_transpose, transpose_apply, adjugate_fin_succ_eq_det_submatrix,
    adjugate_fin_succ_eq_det_submatrix, hW, det_permute', Fin.succAbove_last, minor, minor,
    sign_rev, Fin.val_last, Fin.val_rev, Nat.add_sub_add_right]
  push_cast
  linear_combination (-1) ^ (n * (n - 1) / 2) * ((V n).submatrix Fin.castSucc Fin.castSucc).det ^ 2
    * c n (n - k) * c n k * (∏ j ∈ univ.erase k, (n.choose j : ℤ)) * h2

lemma key (m : ℕ) : ∃ w, 0 < w ∧ c (m + 3) (m + 2) * c (m + 3) 1 = (m + 3) * w := by
  have h1 : c (m + 3) 1 = (m + 2)! := by
    rw [c, ascPochhammer_succ_left, coeff_X_mul, coeff_zero_eq_eval_zero]
    simp [ascPochhammer_eval_one]
  obtain ⟨w, hw⟩ : 2 ∣ (m + 2)! := Nat.dvd_factorial two_pos (by omega)
  have := Nat.factorial_pos (m + 2)
  refine ⟨(m + 2) * w, Nat.mul_pos (by omega) (by omega), ?_⟩
  rw [h1, hw]
  linear_combination w * top_two (m + 2)

lemma term_dvd (m : ℕ) (k : Fin (m + 3 + 1)) :
    (m + 3) ^ 2 ∣ c (m + 3) (m + 3 - k) * c (m + 3) k * ∏ j ∈ univ.erase k, (m + 3).choose j := by
  have c0 : c (m + 3) 0 = 0 := by simp [c, coeff_zero_eq_eval_zero]
  have hd (j : Fin (m + 3 + 1)) (hj : j ≠ k) :
      (m + 3).choose j ∣ ∏ j ∈ univ.erase k, (m + 3).choose j :=
    dvd_prod_of_mem (fun j : Fin (m + 3 + 1) => (m + 3).choose j) (mem_erase.2 ⟨hj, mem_univ _⟩)
  obtain ⟨w, _, hw⟩ := key m
  by_cases h0 : (k : ℕ) = 0
  · simp [h0, c0]
  by_cases hn : (k : ℕ) = m + 3
  · simp [hn, c0]
  by_cases h1 : (k : ℕ) = 1
  · have := hd ⟨m + 2, by omega⟩ (by simp [Fin.ext_iff]; omega)
    rw [Nat.choose_succ_self_right] at this
    rw [h1, sq, show m + 3 - 1 = m + 2 from rfl, hw]
    exact mul_dvd_mul (dvd_mul_right _ _) this
  by_cases h2 : (k : ℕ) = m + 2
  · have := hd 1 (by simp [Fin.ext_iff]; omega)
    rw [Fin.val_one, Nat.choose_one_right] at this
    rw [h2, show m + 3 - (m + 2) = 1 by omega, sq, mul_comm (c _ 1), hw]
    exact mul_dvd_mul (dvd_mul_right _ _) this
  · refine Dvd.dvd.mul_left ?_ _
    have := prod_dvd_prod_of_subset {1, ⟨m + 2, by omega⟩} (univ.erase k)
      (fun j : Fin (m + 3 + 1) => (m + 3).choose j) (by simp [insert_subset_iff, Fin.ext_iff]; omega)
    rw [prod_pair (by simp [Fin.ext_iff])] at this
    simpa [sq] using this

theorem final : type_of% @OMA.S_mo_302130_c2.main := by
  refine forall_and.1 fun n => imp_and.1 fun hn => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hD : ((V (m + 3)).submatrix Fin.castSucc Fin.castSucc).det = (m + 2).superFactorial :=
    det_vandermonde_id_eq_superFactorial (m + 2)
  obtain ⟨T, hT⟩ := dvd_sum (s := univ) fun k _ => term_dvd m k
  have hpos : 0 < T := by
    refine Nat.pos_of_mul_pos_left (a := (m + 3) ^ 2) (hT ▸ ?_)
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, mem_univ _, ?_⟩
    obtain ⟨w, h, hw⟩ := key m
    rw [Fin.val_one, show m + 3 - 1 = m + 2 from rfl, hw]
    exact Nat.mul_pos (by positivity) (prod_pos fun j _ => Nat.choose_pos j.is_le)
  unfold OMA.S_mo_302130_c2.a
  rw [det_formula, hD, ← Nat.cast_sum, hT]
  refine ⟨Dvd.dvd.mul_left (by push_cast; exact dvd_mul_right _ _) _, m.superFactorial * T, ?_, ?_⟩
  · have : 0 < m.superFactorial := Nat.prod_Icc_factorial m ▸ prod_pos fun _ _ => Nat.factorial_pos _
    positivity
  · rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    norm_cast
    rw [Nat.prod_Icc_factorial, Nat.superFactorial_succ (m + 2), Nat.superFactorial_succ (m + 1),
      Nat.superFactorial_succ m, Nat.factorial_succ (m + 2), show m + 3 - 2 = m + 1 from rfl]
    ring

end OMA.P_mo_302130_c2

theorem OMA.solution : type_of% @OMA.S_mo_302130_c2.main := OMA.P_mo_302130_c2.final
