import OMAStatements.S_mo_481875_c2
import Mathlib

namespace MO481875Aux

lemma sq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)

/-- Part A. -/
lemma partA (G g k c : ℝ) (hG : G ≠ 0) (hk : k ≠ 0) (hk1 : k ^ 2 ≠ 1)
    (h1 : Real.sqrt 8 * (2 * g ^ 8 - G ^ 8) / G ^ 2 = c)
    (h2 : (G ^ 8 - g ^ 8) * (G * g) ^ 8 = 1 / 4)
    (h3 : 4 * G ^ 24 = (k ^ 2 - k ^ 4)⁻¹) :
    256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16 = 0 := by
  set s := G ^ 4 with hs
  set Y := g ^ 8 with hY
  have hs0 : s ≠ 0 := pow_ne_zero _ hG
  have hm : k ^ 2 - k ^ 4 ≠ 0 := by
    have : k ^ 2 - k ^ 4 = k ^ 2 * (1 - k ^ 2) := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero _ hk) (sub_ne_zero.mpr (Ne.symm hk1))
  -- c ^ 2 * s = 8 * (2Y - s^2)^2 / s ... use c * G^2 = √8 (2Y - s^2)
  have hc : c * G ^ 2 = Real.sqrt 8 * (2 * Y - s ^ 2) := by
    rw [← h1]; field_simp; rw [hs]; ring
  have hc2 : c ^ 2 * s = 8 * (2 * Y - s ^ 2) ^ 2 := by
    have : (c * G ^ 2) ^ 2 = (Real.sqrt 8 * (2 * Y - s ^ 2)) ^ 2 := by rw [hc]
    have e1 : (c * G ^ 2) ^ 2 = c ^ 2 * s := by rw [hs]; ring
    rw [e1, mul_pow, sq8] at this; exact this
  have h2' : (s ^ 2 - Y) * s ^ 2 * Y = 1 / 4 := by
    rw [hs, hY]; rw [← h2]; ring
  have key : (2 * Y - s ^ 2) ^ 2 * s ^ 2 = s ^ 6 - 1 := by linear_combination (-4) * h2'
  have hc3 : c ^ 2 * s ^ 3 = 8 * (s ^ 6 - 1) := by linear_combination s ^ 2 * hc2 + 8 * key
  have h3' : 4 * s ^ 6 * (k ^ 2 - k ^ 4) = 1 := by
    have : G ^ 24 = s ^ 6 := by rw [hs]; ring
    rw [← this, h3]; field_simp
  -- c^4 s^6 = 64 (s^6-1)^2; with m = k^2 - k^4, 4 s^6 m = 1
  have hc4 : c ^ 4 * s ^ 6 = 64 * (s ^ 6 - 1) ^ 2 := by
    linear_combination (c ^ 2 * s ^ 3 + 8 * (s ^ 6 - 1)) * hc3
  set m := k ^ 2 - k ^ 4 with hmdef
  have hs6 : s ^ 6 ≠ 0 := pow_ne_zero _ hs0
  -- multiply target by 16 s^6 ... target = 16(1-4m)^2 - c^4 m
  have tgt : 256 * k ^ 8 - 512 * k ^ 6 + (384 + c ^ 4) * k ^ 4 - (128 + c ^ 4) * k ^ 2 + 16
      = 16 * (1 - 4 * m) ^ 2 - c ^ 4 * m := by rw [hmdef]; ring
  rw [tgt]
  have hS : (s ^ 6) ^ 2 * (16 * (1 - 4 * m) ^ 2 - c ^ 4 * m) = 0 := by
    linear_combination (-32 * (s ^ 6 - 1) + 16 * (4 * s ^ 6 * m - 1) - 16 * (s ^ 6 - 1) ^ 2) * h3'
      - m * s ^ 6 * hc4
  rcases mul_eq_zero.mp hS with h | h
  · exact absurd h (pow_ne_zero _ hs6)
  · exact h

end MO481875Aux

namespace MO481875Aux

lemma partB (G g k c : ℝ) (hg : g ≠ 0) (hk : k ≠ 0)
    (h1 : Real.sqrt 8 * (g ^ 8 - 2 * G ^ 8) / g ^ 2 = c)
    (h2 : (G ^ 8 - g ^ 8) * (G * g) ^ 8 = 1 / 4)
    (h3 : 2 * g ^ 12 = k⁻¹ - k) :
    k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1 = 0 := by
  set t := g ^ 4 with ht
  set X := G ^ 8 with hX
  have ht0 : t ≠ 0 := pow_ne_zero _ hg
  have hc : c * g ^ 2 = Real.sqrt 8 * (t ^ 2 - 2 * X) := by
    rw [← h1]; field_simp; rw [ht]; ring
  have hc2 : c ^ 2 * t = 8 * (t ^ 2 - 2 * X) ^ 2 := by
    have : (c * g ^ 2) ^ 2 = (Real.sqrt 8 * (t ^ 2 - 2 * X)) ^ 2 := by rw [hc]
    have e1 : (c * g ^ 2) ^ 2 = c ^ 2 * t := by rw [ht]; ring
    rw [e1, mul_pow, sq8] at this; exact this
  have h2' : (X - t ^ 2) * X * t ^ 2 = 1 / 4 := by
    rw [ht, hX]; rw [← h2]; ring
  have key : (t ^ 2 - 2 * X) ^ 2 * t ^ 2 = t ^ 6 + 1 := by linear_combination 4 * h2'
  have hc3 : c ^ 2 * t ^ 3 = 8 * (t ^ 6 + 1) := by linear_combination t ^ 2 * hc2 + 8 * key
  have h3' : 2 * t ^ 3 * k = 1 - k ^ 2 := by
    have : g ^ 12 = t ^ 3 := by rw [ht]; ring
    rw [← this, h3]; field_simp
  -- goal * 4 = 4(k^2+1)^2 - c^2 k (1 - k^2) = 4(k^2+1)^2 - c^2 k * 2 t^3 k
  have : 4 * (k ^ 4 + (c / 2) ^ 2 * k ^ 3 + 2 * k ^ 2 - (c / 2) ^ 2 * k + 1) = 0 := by
    linear_combination (-8 * t ^ 3 * k - 4 + 4 * k ^ 2 + c ^ 2 * k) * h3' - 2 * k ^ 2 * hc3
  linarith

end MO481875Aux

theorem OMA.solution : type_of% @OMA.S_mo_481875_c2.main :=
  ⟨fun G g k c hG hk hk1 h1 h2 h3 => MO481875Aux.partA G g k c hG hk hk1 h1 h2 h3,
   fun G g k c hg hk h1 h2 h3 => MO481875Aux.partB G g k c hg hk h1 h2 h3⟩
