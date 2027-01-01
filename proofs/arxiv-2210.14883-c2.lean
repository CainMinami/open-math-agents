import OMAStatements.S_arxiv_2210_14883_c2
import Mathlib

namespace YBX
open OMA.S_arxiv_2210_14883_c2

def P : Mat2 := Matrix.of fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

noncomputable def R (x : ℂ) : Mat2 := 1 + x • P

theorem PP : P * P = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [P, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem e12_smul (c : ℂ) (u : Mat2) : e12 (c • u) = c • e12 u := by
  ext i j; simp [e12]

theorem e23_smul (c : ℂ) (u : Mat2) : e23 (c • u) = c • e23 u := by
  ext i j; simp [e23]

theorem e12_R (x : ℂ) : e12 (R x) = 1 + x • e12 P := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  simp only [e12, R, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem e23_R (x : ℂ) : e23 (R x) = 1 + x • e23 P := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  simp only [e23, R, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem SS : e12 P * e12 P = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [e12, P, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem TT : e23 P * e23 P = 1 := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [e23, P, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem l12 (M : Mat3) (i j k : Fin 2) (q) : (e12 P * M) (i, j, k) q = M (j, i, k) q := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [e12, P, Matrix.mul_apply, Fintype.sum_prod_type]

theorem l23 (M : Mat3) (i j k : Fin 2) (q) : (e23 P * M) (i, j, k) q = M (i, k, j) q := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [e23, P, Matrix.mul_apply, Fintype.sum_prod_type]

theorem r12 (M : Mat3) (i j k : Fin 2) (q) : (M * e12 P) q (i, j, k) = M q (j, i, k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [e12, P, Matrix.mul_apply, Fintype.sum_prod_type]

theorem r23 (M : Mat3) (i j k : Fin 2) (q) : (M * e23 P) q (i, j, k) = M q (i, k, j) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [e23, P, Matrix.mul_apply, Fintype.sum_prod_type]

theorem STS : e12 P * e23 P * e12 P = e23 P * e12 P * e23 P := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  rw [r12, r23, r23, r12]
  simp only [e12, e23, P, Matrix.of_apply]
  split_ifs <;> simp_all

theorem YB_R (x y : ℂ) : YB (R x) (R (x + y)) (R y) := by
  unfold YB
  simp only [e12_R, e23_R]
  have h1 := SS
  have h2 := TT
  have h3 := STS
  generalize e12 P = S at *
  generalize e23 P = T at *
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2, h3]
  module

theorem YB_smul {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (u w v : Mat2) :
    YB (c • u) w (d • v) ↔ YB u w v := by
  unfold YB
  simp only [e12_smul, e23_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm c d]
  exact (smul_right_injective _ (mul_ne_zero hd hc)).eq_iff

theorem YB_smul_mid (c : ℂ) {u w v : Mat2} (h : YB u w v) : YB u (c • w) v := by
  unfold YB at *
  simp only [e12_smul, e23_smul, smul_mul_assoc, mul_smul_comm, h]

/-- The Yang-Baxter equation, entrywise. -/
theorem entry {x y : ℂ} {w : Mat2} (h : YB (R x) w (R y)) (i j k a b c : Fin 2) :
    (if i = a then w (j, k) (b, c) else 0) + x * (if j = a then w (i, k) (b, c) else 0)
      + y * (if i = b then w (j, k) (a, c) else 0) =
    (if k = c then w (i, j) (a, b) else 0) + y * (if j = c then w (i, k) (a, b) else 0)
      + x * (if k = b then w (i, j) (a, c) else 0) := by
  have h' := congrFun (congrFun h (i, j, k)) (a, b, c)
  simp only [e12_R, e23_R, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, r12, r23, l12, l23] at h'
  simp only [e12, e23, Matrix.of_apply] at h'
  linear_combination h'

theorem uniq {x y : ℂ} (hx : x ≠ -1) (hy : y ≠ -1) {w : Mat2} (h : YB (R x) w (R y)) :
    w = w (0, 1) (0, 1) • R (x + y) := by
  have hx' : 1 + x ≠ 0 := fun h => hx (by linear_combination h)
  have hy' : 1 + y ≠ 0 := fun h => hy (by linear_combination h)
  have E := entry h
  have a1 : w (0, 0) (1, 1) = 0 := by
    have := E 0 0 0 0 1 1; simp at this
    exact (mul_eq_zero.1 (by linear_combination this : (1 + x) * _ = 0)).resolve_left hx'
  have a2 : w (1, 1) (0, 0) = 0 := by
    have := E 1 1 1 1 0 0; simp at this
    exact (mul_eq_zero.1 (by linear_combination this : (1 + x) * _ = 0)).resolve_left hx'
  have a3 : w (0, 0) (0, 1) = 0 := by
    have := E 0 0 0 0 0 1; simp at this
    exact (mul_eq_zero.1 (by linear_combination this : (1 + y) * _ = 0)).resolve_left hy'
  have a4 : w (1, 1) (1, 0) = 0 := by
    have := E 1 1 1 1 1 0; simp at this
    exact (mul_eq_zero.1 (by linear_combination this : (1 + y) * _ = 0)).resolve_left hy'
  have a5 : w (0, 0) (1, 0) = 0 := by
    have := E 0 0 0 0 1 0; simp at this
    exact (mul_eq_zero.1 (by linear_combination this + (1 + y) * a3 : (1 + x) * _ = 0)).resolve_left hx'
  have a6 : w (1, 1) (0, 1) = 0 := by
    have := E 1 1 1 1 0 1; simp at this
    exact (mul_eq_zero.1 (by linear_combination this + (1 + y) * a4 : (1 + x) * _ = 0)).resolve_left hx'
  have a7 : w (0, 1) (0, 0) = 0 := by
    have := E 0 0 1 0 0 0; simp at this
    exact (mul_eq_zero.1 (by linear_combination this : (1 + x) * _ = 0)).resolve_left hx'
  have a8 : w (1, 0) (1, 1) = 0 := by
    have := E 1 1 0 1 1 1; simp at this
    exact (mul_eq_zero.1 (by linear_combination this : (1 + x) * _ = 0)).resolve_left hx'
  have a9 : w (1, 0) (0, 0) = 0 := by
    have := E 0 1 0 0 0 0; simp at this
    exact (mul_eq_zero.1 (by linear_combination this + (1 + x) * a7 : (1 + y) * _ = 0)).resolve_left hy'
  have a10 : w (0, 1) (1, 1) = 0 := by
    have := E 1 0 1 1 1 1; simp at this
    exact (mul_eq_zero.1 (by linear_combination this + (1 + x) * a8 : (1 + y) * _ = 0)).resolve_left hy'
  have b1 : w (0, 0) (0, 0) = (1 + x + y) * w (0, 1) (0, 1) := by
    have := E 0 0 1 0 0 1; simp at this; linear_combination -this
  have b2 : w (1, 1) (1, 1) = (1 + x + y) * w (1, 0) (1, 0) := by
    have := E 1 1 0 1 1 0; simp at this; linear_combination -this
  have b3 : w (0, 1) (1, 0) = (x + y) * w (0, 1) (0, 1) := by
    have := E 0 0 1 0 1 0; simp at this
    exact mul_left_cancel₀ hx' (by linear_combination this + x * b1)
  have b4 : w (1, 0) (0, 1) = (x + y) * w (1, 0) (1, 0) := by
    have := E 1 1 0 1 0 1; simp at this
    exact mul_left_cancel₀ hx' (by linear_combination this + x * b2)
  have b6 : w (1, 0) (1, 0) = w (0, 1) (0, 1) := by
    have := E 0 1 0 0 1 0; simpa using this
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [R, P, Matrix.one_apply, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b1, b2, b3, b4, b6] <;> ring

theorem R_mul (x y : ℂ) : R x * R y = (1 + x * y) • (1 : Mat2) + (x + y) • P := by
  unfold R
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, PP]
  module

theorem R_inv_mul (x : ℂ) : R x * R (-x) = (1 - x ^ 2) • (1 : Mat2) := by
  rw [R_mul]; simp; congr 1; ring

theorem R_apply1 (c x : ℂ) : (c • R x) (0, 1) (0, 1) = c := by
  simp [R, P, Matrix.one_apply]

theorem R_apply2 (c x : ℂ) : (c • R x) (0, 1) (1, 0) = c * x := by
  simp [R, P, Matrix.one_apply]

theorem R_inj {c d x y : ℂ} (hc : c ≠ 0) (h : c • R x = d • R y) : c = d ∧ x = y := by
  have h1 := congrFun (congrFun h (0, 1)) (0, 1)
  have h2 := congrFun (congrFun h (0, 1)) (1, 0)
  rw [R_apply1, R_apply1] at h1
  rw [R_apply2, R_apply2, ← h1] at h2
  exact ⟨h1, mul_left_cancel₀ hc h2⟩

def A : Set Mat2 := {M | ∃ c x : ℂ, c ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ M = c • R x}

theorem comp_iff {c d x y : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ -1) (hy : y ≠ -1) {w : Mat2}
    (h : Comp A (c • R x) (d • R y) w) :
    x + y ≠ 1 ∧ x + y ≠ -1 ∧ ∃ e : ℂ, e ≠ 0 ∧ w = e • R (x + y) := by
  obtain ⟨⟨e, z, he, hz1, hz2, rfl⟩, h⟩ := h
  rw [YB_smul hc hd] at h
  obtain ⟨-, rfl⟩ := R_inj he (uniq hx hy h)
  exact ⟨hz1, hz2, e, he, rfl⟩

end YBX

open YBX OMA.S_arxiv_2210_14883_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883_c2.main := by
  refine ⟨A, ⟨?_, ?_⟩, ⟨1, 0, one_ne_zero, zero_ne_one, by norm_num, by simp [R]⟩, ?_, ?_⟩
  · rintro _ ⟨c, x, hc, -, hx, rfl⟩ _ ⟨d, y, hd, -, hy, rfl⟩
    refine ⟨R (x + y), fun h => ?_, (YB_smul hc hd _ _ _).2 (YB_R x y), fun w' h => ?_⟩
    · have := R_apply1 1 (x + y)
      rw [one_smul, h] at this
      simp at this
    · exact ⟨_, uniq hx hy ((YB_smul hc hd _ _ _).1 h)⟩
  · rintro _ ⟨c, x, hc, hx1, hx2, rfl⟩
    have hne : 1 - x ^ 2 ≠ 0 := by
      intro h
      rcases mul_eq_zero.1 (by linear_combination h : (1 - x) * (1 + x) = 0) with h | h
      · exact hx1 (by linear_combination -h)
      · exact hx2 (by linear_combination h)
    have hm : (c • R x) * ((c⁻¹ * (1 - x ^ 2)⁻¹) • R (-x)) = 1 := by
      rw [smul_mul_assoc, mul_smul_comm, R_inv_mul, smul_smul, smul_smul]
      rw [show c * (c⁻¹ * (1 - x ^ 2)⁻¹) * (1 - x ^ 2) = 1 by field_simp, one_smul]
    refine ⟨IsUnit.of_mul_eq_one _ hm, ?_⟩
    rw [Matrix.inv_eq_right_inv hm]
    exact ⟨_, -x, mul_ne_zero (inv_ne_zero hc) (inv_ne_zero hne),
      fun h => hx2 (by linear_combination -h), fun h => hx1 (by linear_combination -h), rfl⟩
  · refine ⟨(1 : ℂ) • R (1 / 3), ⟨1, 1 / 3, one_ne_zero, by norm_num, by norm_num, rfl⟩,
      (1 : ℂ) • R (2 / 3), ⟨⟨1, 2 / 3, one_ne_zero, by norm_num, by norm_num, rfl⟩, ?_⟩, ?_, ?_⟩
    · rw [YB_smul one_ne_zero one_ne_zero, one_smul]
      have := YB_R (1 / 3) (1 / 3)
      rwa [show (1 / 3 + 1 / 3 : ℂ) = 2 / 3 by norm_num] at this
    · rintro ⟨z, hz⟩
      exact (comp_iff one_ne_zero one_ne_zero (by norm_num) (by norm_num) hz).1 (by norm_num)
    · rintro ⟨z, hz⟩
      exact (comp_iff one_ne_zero one_ne_zero (by norm_num) (by norm_num) hz).1 (by norm_num)
  · rintro _ ⟨c, x, hc, -, hx, rfl⟩ _ ⟨d, y, hd, -, hy, rfl⟩ _ ⟨e, t, he, -, ht, rfl⟩ uv vw z z' h1 h2 h3 h4
    obtain ⟨-, hxy, a, ha, rfl⟩ := comp_iff hc hd hx hy h1
    obtain ⟨-, hyt, b, hb, rfl⟩ := comp_iff hd he hy ht h2
    obtain ⟨-, -, p, hp, rfl⟩ := comp_iff ha he hxy ht h3
    obtain ⟨-, -, q, hq, rfl⟩ := comp_iff hc hb hx hyt h4
    refine ⟨q / p, div_ne_zero hq hp, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hp, add_assoc]
