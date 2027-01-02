import OMAStatements.S_arxiv_2610_14893_c2
import Mathlib

namespace P261014893

open OMA.S_arxiv_2610_14893_c2

theorem bound (F : ℝ → ℝ) (L a b x : ℝ) (hab : a < b) (hF : LipOn F L a b)
    (hx : x ∈ Set.Icc a b) : |F x - interp F a b x| ≤ L * (b - a) / 2 := by
  obtain ⟨hx1, hx2⟩ := hx
  have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab.le⟩
  have hb : b ∈ Set.Icc a b := ⟨hab.le, le_refl b⟩
  have h1 := hF x ⟨hx1, hx2⟩ a ha
  have h2 := hF x ⟨hx1, hx2⟩ b hb
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - a)] at h1
  rw [abs_of_nonpos (by linarith : x - b ≤ 0)] at h2
  have hpos : 0 < b - a := by linarith
  have e : F x - interp F a b x = ((b - x) * (F x - F a) + (x - a) * (F x - F b)) / (b - a) := by
    unfold interp
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have k1 : |(b - x) * (F x - F a)| ≤ (b - x) * (L * (x - a)) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ b - x)]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have k2 : |(x - a) * (F x - F b)| ≤ (x - a) * (L * -(x - b)) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - a)]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  have hL : 0 ≤ L := by
    have := hF b hb a ha
    have hba : 0 < |b - a| := abs_pos.mpr (by linarith)
    nlinarith [abs_nonneg (F b - F a)]
  calc |(b - x) * (F x - F a) + (x - a) * (F x - F b)|
      ≤ |(b - x) * (F x - F a)| + |(x - a) * (F x - F b)| := abs_add_le _ _
    _ ≤ (b - x) * (L * (x - a)) + (x - a) * (L * -(x - b)) := add_le_add k1 k2
    _ ≤ L * (b - a) / 2 * (b - a) := by nlinarith [sq_nonneg (b + a - 2 * x)]

theorem tent_lip (L a b : ℝ) (hL : 0 ≤ L) : LipOn (fun x => L * min (x - a) (b - x)) L a b := by
  intro u _ v _
  simp only
  rw [← mul_sub, abs_mul, abs_of_nonneg hL]
  refine mul_le_mul_of_nonneg_left ?_ hL
  rw [abs_le]
  constructor
  · rcases le_total (u - a) (b - u) with h | h <;> rcases le_total (v - a) (b - v) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;>
      cases abs_cases (u - v) <;> linarith
  · rcases le_total (u - a) (b - u) with h | h <;> rcases le_total (v - a) (b - v) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;>
      cases abs_cases (u - v) <;> linarith

theorem tent_mid (L a b : ℝ) (hL : 0 ≤ L) (hab : a < b) :
    |(fun x => L * min (x - a) (b - x)) ((a + b) / 2) -
        interp (fun x => L * min (x - a) (b - x)) a b ((a + b) / 2)| = L * (b - a) / 2 := by
  have hpos : 0 < b - a := by linarith
  have m1 : min ((a + b) / 2 - a) (b - (a + b) / 2) = (b - a) / 2 := by
    rw [min_eq_left (by linarith)]; ring
  have m2 : min (a - a) (b - a) = 0 := by rw [sub_self, min_eq_left hpos.le]
  have m3 : min (b - a) (b - b) = 0 := by rw [sub_self, min_eq_right hpos.le]
  unfold interp
  simp only [m1, m2, m3, mul_zero, zero_add, zero_div, sub_zero]
  rw [abs_of_nonneg (by positivity)]
  ring

end P261014893

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14893_c2.main :=
  ⟨P261014893.bound, fun L a b hL hab => ⟨P261014893.tent_lip L a b hL, P261014893.tent_mid L a b hL hab⟩⟩
