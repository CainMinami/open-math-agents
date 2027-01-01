import OMAStatements.S_arxiv_2205_09212_c2
import Mathlib

namespace P220509212

open OMA.S_arxiv_2205_09212_c2

theorem pos_of_col {a x : ℤ} (ha : 1 ≤ a) (h : inColumn a x) : 0 < x := by
  have h1 := h.1
  rw [Int.sign_eq_one_of_pos (show 0 < a by omega)] at h1
  exact Int.sign_eq_one_iff_pos.mp h1

theorem ge_of_col {a x : ℤ} (ha : 1 ≤ a) (ha' : a ≤ 9) (h : inColumn a x) : a ≤ x := by
  have hx := pos_of_col ha h
  have h2 := h.2
  unfold Int.ModEq at h2
  omega

theorem counter : ¬ ∃ x y : ℤ, inColumn 9 x ∧ inColumn 9 y ∧ exactAt .add x y 9 := by
  rintro ⟨x, y, hx, hy, h⟩
  have h1 := pos_of_col (by norm_num) hx
  have h2 := pos_of_col (by norm_num) hy
  have h3 := hx.2
  have h4 := hy.2
  simp only [exactAt] at h
  unfold Int.ModEq at h3 h4
  omega

theorem corrected (a b z : ℤ) (ha : 1 ≤ a) (ha' : a ≤ 9) (hb : 1 ≤ b) (hb' : b ≤ 9)
    (hz : a + b ≡ z [ZMOD 9]) :
    (∃ x y : ℤ, inColumn a x ∧ inColumn b y ∧ exactAt .add x y z) ↔ a + b ≤ z := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    have h1 := ge_of_col ha ha' hx
    have h2 := ge_of_col hb hb' hy
    simp only [exactAt] at h
    omega
  · intro h
    refine ⟨a, z - a, ⟨rfl, Int.ModEq.refl a⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [Int.sign_eq_one_of_pos (show 0 < z - a by omega), Int.sign_eq_one_of_pos (show 0 < b by omega)]
    · unfold Int.ModEq at hz ⊢
      omega
    · simp only [exactAt]
      ring

end P220509212

open OMA.S_arxiv_2205_09212_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_09212_c2.main := by
  refine ⟨⟨.add, 9, 9, 9, 9, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_, ⟨1, 1, 2, rfl, rfl, rfl, by
      simp [exactAt]⟩, ⟨rfl, Int.ModEq.refl 9⟩, P220509212.counter⟩, P220509212.corrected⟩
  simp only [compatible, Int.ModEq]
  norm_num
