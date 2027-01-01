import OMAStatements.S_mo_229481_c2
import Mathlib

namespace Hirz229481

open OMA.S_mo_229481_c2

/-- `D·D + D·K + 2 = (a - 1)(2b - ea - 2)`. -/
lemma factor (e a b : ℤ) :
    dot e (a, b) (a, b) + dot e (a, b) (canon e) + 2 = (a - 1) * (2 * b - e * a - 2) := by
  unfold dot canon
  ring

lemma hirz (e : ℤ) (he : 0 ≤ e) (D : ℤ × ℤ) (hD : Ample e D) :
    dot e D D + dot e D (canon e) = -2 ↔ D.1 = 1 ∨ (e = 0 ∧ D.2 = 1) := by
  obtain ⟨a, b⟩ := D
  obtain ⟨ha, hb⟩ := hD
  simp only at ha hb ⊢
  have hf := factor e a b
  constructor
  · intro h
    have hz : (a - 1) * (2 * b - e * a - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h1 | h2
    · left; linarith
    · -- `2b = ea + 2` and `b > ea` force `ea < 2`
      have hlt : e * a < 2 := by linarith
      by_cases he0 : e = 0
      · right
        refine ⟨he0, ?_⟩
        subst he0
        linarith
      · left
        have he1 : 1 ≤ e := by omega
        have hea : a ≤ e * a := by nlinarith
        linarith
  · rintro (h1 | ⟨he0, hb1⟩)
    · have : (a - 1) * (2 * b - e * a - 2) = 0 := by rw [h1]; ring
      linarith
    · have : (a - 1) * (2 * b - e * a - 2) = 0 := by rw [he0, hb1]; ring
      linarith

lemma plane (n : ℤ) (hn : 0 < n) : n * n + n * (-3) = -2 ↔ n = 1 ∨ n = 2 := by
  constructor
  · intro h
    have hz : (n - 1) * (n - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hz with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

end Hirz229481

theorem OMA.solution : type_of% @OMA.S_mo_229481_c2.main :=
  ⟨fun e he D hD => Hirz229481.hirz e he D hD, fun n hn => Hirz229481.plane n hn⟩
