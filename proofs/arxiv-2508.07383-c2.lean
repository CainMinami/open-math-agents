import OMAStatements.S_arxiv_2508_07383_c2
import Mathlib

namespace ES2508

open OMA.S_arxiv_2508_07383_c2

lemma pos_all (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    1 ≤ p1 x y z ∧ 1 ≤ p2 x y z ∧ 1 ≤ p3 x y z := by
  have hyz : 1 ≤ y * z := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold p1; nlinarith
  · have e : p2 x y z = z * (y * (4 * x - 1) - x) - x := by unfold p2; ring
    have hd : 3 * x - 1 ≤ y * (4 * x - 1) - x := by nlinarith
    have hzd : y * (4 * x - 1) - x ≤ z * (y * (4 * x - 1) - x) := by nlinarith
    rw [e]; linarith
  · unfold p3; nlinarith

lemma miss1 (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : p1 x y z ≠ 72 := by
  unfold p1
  intro h
  obtain ⟨w, hw⟩ : ∃ w, w = y * z := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by rw [hw]; nlinarith
  have e : w * (4 * x - 1) = 72 + x := by rw [hw]; linarith
  have hxb : x ≤ 24 := by nlinarith
  interval_cases x <;> omega

lemma check2 : ∀ x ∈ Finset.Icc (1 : ℤ) 36, ∀ y ∈ Finset.Icc (1 : ℤ) 24,
    ¬ (y * (4 * x - 1) - x ∣ 72 + x) := by
  decide +kernel

lemma miss2 (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) : p2 x y z ≠ 72 := by
  unfold p2
  intro h
  have hd1 : 3 * x - 1 ≤ y * (4 * x - 1) - x := by nlinarith
  have e : z * (y * (4 * x - 1) - x) = 72 + x := by linear_combination h
  have hdb : y * (4 * x - 1) - x ≤ 72 + x := by nlinarith
  have hxb : x ≤ 36 := by linarith
  have hyb : y ≤ 24 := by nlinarith
  exact check2 x (Finset.mem_Icc.mpr ⟨hx, hxb⟩) y (Finset.mem_Icc.mpr ⟨hy, hyb⟩)
    ⟨z, by linarith [e]⟩

lemma miss3 (x y z : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) : p3 x y z ≠ 72 := by
  unfold p3
  intro h
  have hyb : y ≤ 36 := by nlinarith
  interval_cases y <;> omega

end ES2508

open OMA.S_arxiv_2508_07383_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_07383_c2.main := by
  refine ⟨ES2508.pos_all, fun x y z hx hy hz => ?_, ?_⟩
  · refine ⟨fun h => ES2508.miss1 x y z hx hy hz (by linarith),
      fun h => ES2508.miss2 x y z hx hy hz (by linarith),
      fun h => ES2508.miss3 x y z hx hy (by linarith)⟩
  · exact ⟨85, 510, 8670, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
