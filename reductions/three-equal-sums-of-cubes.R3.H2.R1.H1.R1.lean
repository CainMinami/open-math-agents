import OMAReductions.R_three_equal_sums_of_cubes_R3_H2_R1
import Mathlib

-- Credit: @TheBeems
-- For each r first enumerate a bounded generalized Pell equation, independent
-- of the gap and correction. Then a single perfect cube test recovers the
-- gap c-v and hence the correction r^2-c*(c-v). No divisor search is needed.
-- For square r the Pell equation factors as a difference of squares.
namespace OMA.R_three_equal_sums_of_cubes_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ t r v w : ℤ, r = t^2 → 1125 < r → r % 3 = 1 → 0 < v → 2*v^8 < r^11 → 0 < w →
    3*(w-t*v)*(w+t*v) = r^3-1 →
    ∀ c : ℤ, c^3 = v^3+3*r^2*v+3*w →
    3 ≤ c-v → 3*(c-v) < r → 1500 < r+(c-v) →
    (r+(c-v))%6 = 1 → (r-(c-v))%6 = 1 → 2*r^5 < (c-v)^8 →
    0 < r^2-c*(c-v) → 3*(r^2-c*(c-v))*r < (c-v)^3 → False

def H2 : Prop :=
  ∀ r v w : ℤ, (∀ t : ℤ, r ≠ t^2) → 1125 < r → r % 3 = 1 → 0 < v → 2*v^8 < r^11 → 0 < w →
    3*(w^2-r*v^2) = r^3-1 →
    ∀ c : ℤ, c^3 = v^3+3*r^2*v+3*w →
    3 ≤ c-v → 3*(c-v) < r → 1500 < r+(c-v) →
    (r+(c-v))%6 = 1 → (r-(c-v))%6 = 1 → 2*r^5 < (c-v)^8 →
    0 < r^2-c*(c-v) → 3*(r^2-c*(c-v))*r < (c-v)^3 → False

theorem main : H1 → H2 → OMA.R_three_equal_sums_of_cubes_R3_H2_R1.H1 := by
  intro hsq h l r x hl hr hb hp hm ht hx hs hd _he
  dsimp only
  intro ha eq
  have lp : 0 < l := by omega
  have rp : 0 < r := by omega
  obtain ⟨b, hb'⟩ := hd
  let v := b-l
  have hu : r^2-l^2-x = l*v := by
    dsimp [v]
    nlinarith only [hb']
  have hxl : x < l^2 := by
    by_contra! hge
    nlinarith only [mul_le_mul_of_nonneg_left hge lp.le, hs,
      mul_pos hx (show 0 < 3*r-l by omega)]
  have hpos : 0 < l*v := by
    nlinarith only [hu, hxl, sq_nonneg l,
      mul_pos (show 0 < r-3*l by omega) (show 0 < r+3*l by omega)]
  have vp : 0 < v := by
    by_contra! hv
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos lp.le hv)) hpos
  have hsmall : l*v < r^2 := by nlinarith only [hu, hx, sq_nonneg l]
  have bound : 2*v^8 < r^11 := by
    have aux := mul_lt_mul_of_pos_right ht (pow_pos vp 8)
    have aux' := pow_le_pow_left₀ hpos.le hsmall.le 8
    by_contra! hge
    nlinarith only [aux, aux', mul_le_mul_of_nonneg_left hge (pow_pos rp 5).le]
  obtain ⟨a, hla⟩ : (3 : ℤ) ∣ l := by omega
  let w := a*l^2-x*v
  have hw : l^4-3*x*(r^2-l^2-x) = 3*l*w := by
    dsimp [w]
    rw [hu]
    linear_combination l^3 * hla
  have wp : 0 < w := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*l by omega) hn
    nlinarith only [ha, hw, hn']
  have pell : 3*(w^2-r*v^2) = r^3-1 := by
    rw [hw, hu] at eq
    apply mul_left_cancel₀ (show 3*l^2 ≠ 0 by positivity)
    linear_combination eq
  have cube : (v+l)^3 = v^3+3*r^2*v+3*w := by
    dsimp [w]
    linear_combination l^2 * hla - 3*v * hu
  have corr : r^2-(v+l)*l = x := by nlinarith only [hu]
  by_cases ht2 : ∃ t : ℤ, r = t^2
  · obtain ⟨t, ht2⟩ := ht2
    have fac : 3*(w-t*v)*(w+t*v) = r^3-1 := by
      linear_combination pell + 3*v^2 * ht2
    have res := hsq t r v w ht2 (by omega) (by omega) vp bound wp fac (v+l) cube
    rw [add_sub_cancel_left, corr] at res
    exact res hl hr hb hp hm ht hx hs
  · have ns : ∀ t : ℤ, r ≠ t^2 := fun t e => ht2 ⟨t, e⟩
    have res := h r v w ns (by omega) (by omega) vp bound wp pell (v+l) cube
    rw [add_sub_cancel_left, corr] at res
    exact res hl hr hb hp hm ht hx hs

end OMA.R_three_equal_sums_of_cubes_R3_H2_R1_H1_R1
