import OMAStatements.S_arxiv_2210_14883_c2
import Mathlib

namespace YBX
open OMA.S_arxiv_2210_14883_c2

def P : Mat2 := Matrix.of fun i j => if i = j.swap then 1 else 0

noncomputable def R (x : ℂ) : Mat2 := 1 + x • P

theorem PP : P * P = 1 := by
  ext
  simp [P, Matrix.mul_apply, Matrix.one_apply]

theorem e12_smul (c : ℂ) (u : Mat2) : e12 (c • u) = c • e12 u := by
  ext; simp [e12]

theorem e23_smul (c : ℂ) (u : Mat2) : e23 (c • u) = c • e23 u := by
  ext; simp [e23]

theorem e12_R (x : ℂ) : e12 (R x) = 1 + x • e12 P := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  by_cases h : c = f <;> simp [e12, R, Matrix.one_apply, h]

theorem e23_R (x : ℂ) : e23 (R x) = 1 + x • e23 P := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  by_cases h : a = d <;> simp [e23, R, Matrix.one_apply, h]

theorem l12 (M : Mat3) (i j k q) : (e12 P * M) (i, j, k) q = M (j, i, k) q := by
  simp [e12, P, Matrix.mul_apply, Fintype.sum_prod_type, ite_and]

theorem l23 (M : Mat3) (i j k q) : (e23 P * M) (i, j, k) q = M (i, k, j) q := by
  simp [e23, P, Matrix.mul_apply, Fintype.sum_prod_type, ite_and]

theorem r12 (M : Mat3) (i j k q) : (M * e12 P) q (i, j, k) = M q (j, i, k) := by
  simp [e12, P, Matrix.mul_apply, Fintype.sum_prod_type, ite_and]

theorem r23 (M : Mat3) (i j k q) : (M * e23 P) q (i, j, k) = M q (i, k, j) := by
  simp [e23, P, Matrix.mul_apply, Fintype.sum_prod_type]

theorem YB_R (x y : ℂ) : YB (R x) (R (x + y)) (R y) := by
  ext ⟨i, j, k⟩ ⟨a, b, c⟩
  simp [e12_R, e23_R, add_mul, mul_add, r12, r23]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [e12, e23, P] <;> ring

theorem YB_smul {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (u w v : Mat2) :
    YB (c • u) w (d • v) ↔ YB u w v := by
  simp [YB, e12_smul, e23_smul, smul_smul, mul_comm c, hc, hd]

theorem uniq {x y : ℂ} (hx : x ≠ -1) (hy : y ≠ -1) {w : Mat2} (h : YB (R x) w (R y)) :
    w = w (0, 1) (0, 1) • R (x + y) := by
  have hx' : 1 + x ≠ 0 := fun h => hx (by linear_combination h)
  have hy' : 1 + y ≠ 0 := fun h => hy (by linear_combination h)
  replace h := fun i j k a b c => congrFun₂ h (i, j, k) (a, b, c)
  simp [e12_R, e23_R, add_mul, mul_add, r12, r23, l12, l23] at h
  simp [e12, e23, ← one_add_mul, hx', hy'] at h
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [R, P] <;> grind

theorem R_inj {c d x y : ℂ} (hc : c ≠ 0) (h : c • R x = d • R y) : x = y := by
  have h1 := congrFun₂ h (0, 1) (0, 1)
  have h2 := congrFun₂ h (0, 1) (1, 0)
  simp [R, P] at h1 h2
  exact mul_left_cancel₀ hc (h1 ▸ h2)

def A : Set Mat2 := {M | ∃ c x : ℂ, c ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ M = c • R x}

theorem comp_iff {c d x y : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≠ -1) (hy : y ≠ -1) {w : Mat2}
    (h : Comp A (c • R x) (d • R y) w) :
    x + y ≠ 1 ∧ x + y ≠ -1 ∧ ∃ e : ℂ, e ≠ 0 ∧ w = e • R (x + y) := by
  obtain ⟨⟨e, z, he, hz1, hz2, rfl⟩, h⟩ := h
  rw [YB_smul hc hd] at h
  obtain rfl := R_inj he (uniq hx hy h)
  exact ⟨hz1, hz2, e, he, rfl⟩

end YBX

open YBX OMA.S_arxiv_2210_14883_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14883_c2.main := by
  refine ⟨A, ⟨?_, ?_⟩, ⟨1, 0, one_ne_zero, zero_ne_one, by norm_num, by simp [R]⟩, ?_, ?_⟩
  · rintro _ ⟨c, x, hc, -, hx, rfl⟩ _ ⟨d, y, hd, -, hy, rfl⟩
    refine ⟨R (x + y), fun h => ?_, (YB_smul hc hd _ _ _).2 (YB_R x y),
      fun w' h => ⟨_, uniq hx hy ((YB_smul hc hd _ _ _).1 h)⟩⟩
    simpa [R, P] using congrFun₂ h (0, 1) (0, 1)
  · rintro _ ⟨c, x, hc, hx1, hx2, rfl⟩
    have hne : 1 - x ^ 2 ≠ 0 := sub_ne_zero.2 (sq_ne_one_iff.2 ⟨hx1, hx2⟩).symm
    have hm : (c • R x) * ((c * (1 - x ^ 2))⁻¹ • R (-x)) = 1 := by
      simp [R, add_mul, mul_add, smul_smul, PP]
      match_scalars <;> field_simp <;> ring
    refine ⟨IsUnit.of_mul_eq_one _ hm, ?_⟩
    rw [Matrix.inv_eq_right_inv hm]
    exact ⟨_, -x, inv_ne_zero (mul_ne_zero hc hne), mt neg_eq_iff_eq_neg.1 hx2, mt neg_inj.1 hx1, rfl⟩
  · refine ⟨(1 : ℂ) • R (1 / 3), ⟨1, _, one_ne_zero, by norm_num, by norm_num, rfl⟩,
      (1 : ℂ) • R (1 / 3 + 1 / 3),
      ⟨⟨1, _, one_ne_zero, by norm_num, by norm_num, rfl⟩, by simp only [one_smul, YB_R]⟩, ?_⟩
    constructor <;> rintro ⟨z, hz⟩ <;>
      exact (comp_iff one_ne_zero one_ne_zero (by norm_num) (by norm_num) hz).1 (by norm_num)
  · rintro _ ⟨c, x, hc, -, hx, rfl⟩ _ ⟨d, y, hd, -, hy, rfl⟩ _ ⟨e, t, he, -, ht, rfl⟩ uv vw z z' h1 h2 h3 h4
    obtain ⟨-, hxy, a, ha, rfl⟩ := comp_iff hc hd hx hy h1
    obtain ⟨-, hyt, b, hb, rfl⟩ := comp_iff hd he hy ht h2
    obtain ⟨-, -, p, hp, rfl⟩ := comp_iff ha he hxy ht h3
    obtain ⟨-, -, q, hq, rfl⟩ := comp_iff hc hb hx hyt h4
    refine ⟨q / p, div_ne_zero hq hp, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hp, add_assoc]
