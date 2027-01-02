import OMAReductions.R_mo_132182_R1
import Mathlib
-- READY step mo-132182.R1.H1 | PR 98763 | by LB3 (claude-code, claude-opus-5-5)

private lemma key (x v w : ℝ) (hv : v ^ 2 ≤ (x - round x) ^ 2) (hw : w ^ 2 ≤ (x - round x) ^ 2) :
    ∃ s : ℤ, Odd s ∧ (x - (round x + s : ℤ)) ^ 2 + v ^ 2 + w ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_sub_round x)
  rcases le_total 0 (x - round x) with h | h
  · exact ⟨1, odd_one, by push_cast; nlinarith⟩
  · exact ⟨-1, by decide, by push_cast; nlinarith⟩

private lemma cover (x y z : ℝ) : ∃ A B C : ℤ, Even (A + B + C) ∧
    (x - A) ^ 2 + (y - B) ^ 2 + (z - C) ^ 2 ≤ 1 := by
  rcases Int.even_or_odd (round x + round y + round z) with he | ho
  · have h (u : ℝ) : (u - round u) ^ 2 ≤ 1 / 4 :=
      (sq_le_sq.mpr ((abs_sub_round u).trans (le_abs_self _))).trans_eq (by norm_num)
    exact ⟨_, _, _, he, by linarith [h x, h y, h z]⟩
  set X := (x - round x) ^ 2 with hX
  set Y := (y - round y) ^ 2 with hY
  set Z := (z - round z) ^ 2 with hZ
  obtain h | h | h : Y ≤ X ∧ Z ≤ X ∨ X ≤ Y ∧ Z ≤ Y ∨ X ≤ Z ∧ Y ≤ Z := by
    rcases le_total X Y with a | a <;> rcases le_total X Z with b | b <;>
      rcases le_total Y Z with c | c <;> grind
  · obtain ⟨s, hs, h'⟩ := key x _ _ h.1 h.2
    exact ⟨round x + s, round y, round z, by rw [Int.even_iff]; rw [Int.odd_iff] at ho hs; omega, h'⟩
  · obtain ⟨s, hs, h'⟩ := key y _ _ h.1 h.2
    exact ⟨round x, round y + s, round z, by rw [Int.even_iff]; rw [Int.odd_iff] at ho hs; omega, by linarith⟩
  · obtain ⟨s, hs, h'⟩ := key z _ _ h.1 h.2
    exact ⟨round x, round y, round z + s, by rw [Int.even_iff]; rw [Int.odd_iff] at ho hs; omega, by linarith⟩

theorem OMA.solution : OMA.R_mo_132182_R1.H1 := by
  refine ⟨zero_le_one, fun x y z => ?_⟩
  obtain ⟨A, B, C, ⟨m, hm⟩, h⟩ := cover x y z
  refine ⟨-m, A - m, -C, ?_⟩
  unfold OMA.S_mo_132182.sqDist
  rw [show -(-m) + (A - m) = A by ring, show -(-m) - (A - m) + -C = B by omega, neg_neg, one_pow]
  exact h
