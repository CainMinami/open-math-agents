import OMAStatements.S_arxiv_1808_06667_c2
import Mathlib

namespace WB03D
open OMA.S_arxiv_1808_06667_c2

noncomputable def pth (h : ℝ) : ZMod 4 → ℝ × ℝ := fun k =>
  if k = 0 then ((-1 : ℝ) + 1 / (1 + h ^ 2), 1 / (1 + h ^ 2) * h)
  else if k = 2 then ((1 : ℝ) - 1 / (1 + h ^ 2), 1 / (1 + h ^ 2) * h) else ((0 : ℝ), (0 : ℝ))

lemma path_ok (h : ℝ) (hh : 0 < h) : IsPeriodicPath (-1, 0) (1, 0) (0, h) 4 (pth h) := by
  set a : ℝ := 1 / (1 + h ^ 2) with ha
  have hpos : 0 < 1 + h ^ 2 := by positivity
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by
    rw [ha, div_lt_one hpos]; nlinarith
  have key : a * (1 + h ^ 2) = 1 := by rw [ha]; field_simp
  have p0 : pth h 0 = (-1 + a, a * h) := by simp [pth, ha]
  have n10 : (1 : ZMod 4) ≠ 0 := by decide
  have n12 : (1 : ZMod 4) ≠ 2 := by decide
  have n20 : (2 : ZMod 4) ≠ 0 := by decide
  have n30 : (3 : ZMod 4) ≠ 0 := by decide
  have n32 : (3 : ZMod 4) ≠ 2 := by decide
  have p1 : pth h 1 = (0, 0) := by simp [pth, n10, n12]
  have p2 : pth h 2 = (1 - a, a * h) := by simp [pth, ha, n20]
  have p3 : pth h 3 = (0, 0) := by simp [pth, n30, n32]
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have e1 : (0 : ZMod 4) + 1 = 1 := rfl
  have e2 : (1 : ZMod 4) + 1 = 2 := rfl
  have e3 : (2 : ZMod 4) + 1 = 3 := rfl
  have e4 : (3 : ZMod 4) + 1 = 0 := rfl
  have f1 : (0 : ZMod 4) - 1 = 3 := rfl
  have f2 : (1 : ZMod 4) - 1 = 0 := rfl
  have f3 : (2 : ZMod 4) - 1 = 1 := rfl
  have f4 : (3 : ZMod 4) - 1 = 2 := rfl
  intro k
  rcases hk k with rfl | rfl | rfl | rfl
  · rw [e1, f1, p0, p1, p3]
    refine ⟨(0, h), (-1, 0), Or.inr (Or.inr rfl), ⟨1 - a, by linarith, by linarith, ?_⟩, ?_, 1, one_pos, ?_⟩
    · refine Prod.ext ?_ ?_ <;> simp <;> ring
    · rintro ⟨t, ht0, ht1, he⟩
      have := congrArg Prod.fst he
      simp at this
      linarith
    · have hd : -a + 1 + -(a * h * h) = 0 := by nlinarith
      refine Prod.ext ?_ ?_ <;> simp [OMA.S_arxiv_1808_06667_c2.refl] <;> rw [hd] <;> ring
  · rw [e2, f2, p0, p1, p2]
    refine ⟨(-1, 0), (1, 0), Or.inl rfl, ⟨1 / 2, by norm_num, by norm_num, ?_⟩, ?_, 1, one_pos, ?_⟩
    · refine Prod.ext ?_ ?_ <;> simp <;> norm_num
    · rintro ⟨t, ht0, ht1, he⟩
      have h3 : a * h = 0 := by simpa using congrArg Prod.snd he
      have : 0 < a * h := mul_pos ha0 hh
      linarith
    · refine Prod.ext ?_ ?_ <;> simp [OMA.S_arxiv_1808_06667_c2.refl] <;> ring
  · rw [e3, f3, p1, p2, p3]
    refine ⟨(1, 0), (0, h), Or.inr (Or.inl rfl), ⟨a, ha0, ha1, ?_⟩, ?_, 1, one_pos, ?_⟩
    · refine Prod.ext ?_ ?_ <;> simp <;> ring
    · rintro ⟨t, ht0, ht1, he⟩
      have := congrArg Prod.fst he
      simp at this
      linarith
    · have hd : a - 1 + a * h * h = 0 := by nlinarith
      refine Prod.ext ?_ ?_ <;> simp [OMA.S_arxiv_1808_06667_c2.refl] <;> rw [hd] <;> ring
  · rw [e4, f4, p0, p2, p3]
    refine ⟨(-1, 0), (1, 0), Or.inl rfl, ⟨1 / 2, by norm_num, by norm_num, ?_⟩, ?_, 1, one_pos, ?_⟩
    · refine Prod.ext ?_ ?_ <;> simp <;> norm_num
    · rintro ⟨t, ht0, ht1, he⟩
      have h3 : a * h = 0 := by simpa using congrArg Prod.snd he
      have : 0 < a * h := mul_pos ha0 hh
      linarith
    · refine Prod.ext ?_ ?_ <;> simp [OMA.S_arxiv_1808_06667_c2.refl] <;> ring

end WB03D

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_06667_c2.main := by
  intro h hh
  exact ⟨_, WB03D.path_ok h hh⟩
