import OMAStatements.S_arxiv_1905_06602_c2
import Mathlib

namespace W21_1905_06602

open OMA.S_arxiv_1905_06602_c2

lemma den_pos {xC xD yC yD : ℝ} (h1 : 0 < xC) (h2 : xC < 1) (h3 : 0 < xD) (h4 : xD < 1)
    (h5 : 0 < yC) (h6 : yC < 1) (h7 : 0 < yD) (h8 : yD < 1) : 0 < den xC xD yC yD := by
  unfold den
  nlinarith [mul_pos (by linarith : 0 < 1 - (xC - xD)) (by linarith : 0 < 1 + (yC - yD)),
    mul_pos (by linarith : 0 < 1 + (xC - xD)) (by linarith : 0 < 1 - (yC - yD))]

end W21_1905_06602

open OMA.S_arxiv_1905_06602_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_06602_c2.main := by
  refine ⟨?_, ?_⟩
  · rintro T R P S xC xD yC yD ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ ⟨h7, h8⟩
    have hd := W21_1905_06602.den_pos h1 h2 h3 h4 h5 h6 h7 h8
    have hx0 : 0 < xe xC xD yC yD := by unfold xe; exact div_pos (by nlinarith) hd
    have hx1 : xe xC xD yC yD < 1 := by
      unfold xe; rw [div_lt_one hd]; unfold den; nlinarith
    have hy0 : 0 < ye xC xD yC yD := by unfold ye; exact div_pos (by nlinarith) hd
    have hy1 : ye xC xD yC yD < 1 := by
      unfold ye; rw [div_lt_one hd]; unfold den; nlinarith
    have kx : (1 - ye xC xD yC yD) * xD * (1 - xD) ≠ 0 := by
      have := mul_pos (mul_pos (sub_pos.2 hy1) h3) (sub_pos.2 h4); exact this.ne'
    have kx' : ye xC xD yC yD * xC * (1 - xC) ≠ 0 := by
      have := mul_pos (mul_pos hy0 h1) (sub_pos.2 h2); exact this.ne'
    have ky : xe xC xD yC yD * yC * (1 - yC) ≠ 0 := by
      have := mul_pos (mul_pos hx0 h5) (sub_pos.2 h6); exact this.ne'
    have gU : gapU T R P S xC xD yC yD = 0 ↔
        (yC - yD) * (xe xC xD yC yD * (R - S) + (1 - xe xC xD yC yD) * (T - P))
          = ye xC xD yC yD * (T - R) + (1 - ye xC xD yC yD) * (P - S) := by
      unfold gapU; simp only
      rw [div_eq_zero_iff, sub_eq_zero]; simp [hd.ne']
    have gV : gapV T R P S xC xD yC yD = 0 ↔
        (xC - xD) * (ye xC xD yC yD * (R - S) + (1 - ye xC xD yC yD) * (T - P))
          = xe xC xD yC yD * (T - R) + (1 - xe xC xD yC yD) * (P - S) := by
      unfold gapV; simp only
      rw [div_eq_zero_iff, sub_eq_zero]; simp [hd.ne']
    rw [← gU, ← gV]
    unfold flow; simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨a, -, c, -⟩
      exact ⟨(mul_eq_zero.1 a).resolve_left kx', (mul_eq_zero.1 c).resolve_left ky⟩
    · rintro ⟨a, c⟩
      simp [a, c]
  · have hx : xe (4/5) (2/5) (3/7) (1/14) = 1/2 := by unfold xe den; norm_num
    have hy : ye (4/5) (2/5) (3/7) (1/14) = 1/4 := by unfold ye den; norm_num
    refine ⟨?_, hx, hy, ?_, ?_⟩
    · have gU : gapU 5 3 1 0 (4/5) (2/5) (3/7) (1/14) = 0 := by
        unfold gapU; simp only; rw [hx, hy]; norm_num
      have gV : gapV 5 3 1 0 (4/5) (2/5) (3/7) (1/14) = 0 := by
        unfold gapV; simp only; rw [hx, hy]; norm_num
      unfold flow; simp only; rw [gU, gV]; simp
    · unfold ue; simp only; rw [hx, hy]; norm_num
    · unfold ve; simp only; rw [hx, hy]; norm_num
