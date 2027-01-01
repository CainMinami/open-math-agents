import OMAReductions.R_OeisA234246_conjecture_6_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The reduction by @josephabickel includes H1_holds.
   The same exponent e = 0 suffices for the full interval. -/

private def oddPairs : List (ℕ × ℕ × ℕ) :=
  [(225, 13, 11), (151, 51, 13), (229, 13, 15), (231, 13, 11), (221, 19, 14), (223, 19, 15),
   (233, 15, 15), (255, 5, 11), (225, 21, 11), (195, 37, 11), (265, 3, 14), (231, 21, 11),
   (221, 27, 14), (271, 3, 16), (269, 5, 16), (267, 7, 13), (145, 69, 12), (279, 3, 13),
   (249, 19, 13), (203, 43, 14), (257, 17, 16), (243, 25, 13), (97, 99, 12), (275, 11, 14),
   (273, 13, 12), (215, 43, 14), (297, 3, 13), (231, 37, 12), (153, 77, 12), (243, 33, 13),
   (285, 13, 12), (255, 29, 12), (273, 21, 12), (247, 35, 15), (253, 33, 15), (227, 47, 16),
   (309, 7, 14), (303, 11, 14), (309, 9, 14), (299, 15, 16), (245, 43, 14), (135, 99, 11),
   (197, 69, 15), (259, 39, 15), (277, 31, 17), (315, 13, 12), (249, 47, 14), (291, 27, 14),
   (261, 43, 14), (259, 45, 15), (337, 7, 18), (283, 35, 17), (341, 7, 17), (331, 13, 18),
   (345, 7, 13), (323, 19, 17), (345, 9, 13), (335, 15, 16), (301, 33, 16), (343, 13, 17),
   (217, 77, 15), (339, 17, 15), (313, 31, 18), (323, 27, 17), (321, 29, 15), (307, 37, 18),
   (309, 37, 15), (379, 3, 19), (229, 79, 17), (287, 51, 16), (377, 7, 18), (203, 95, 15),
   (377, 9, 18), (375, 11, 14), (237, 81, 14)]

private def represents (n : ℕ) (v : ℕ × ℕ × ℕ) : Prop :=
  let a := v.1
  let b := v.2.1
  let m := v.2.2
  b ≤ 99 ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ a + 2 * b = n ∧
    a.totient + b.totient = m * (m + 1)

private instance (n : ℕ) (v : ℕ × ℕ × ℕ) : Decidable (represents n v) := by
  rcases v with ⟨a, b, m⟩
  unfold represents
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 75,
    represents (251 + 2 * i.val) (oddPairs.getD i.val (0,0,0)) := by
  decide +kernel

private theorem project (n : ℕ) (v : ℕ × ℕ × ℕ) (h : represents n v) :
    ∃ a b e m : ℕ, Odd a ∧ Odd b ∧ a + 2 ^ (e + 1) * b = n ∧ a.totient + 2 ^ e * b.totient = m * (m + 1) := by
  rcases v with ⟨a, b, m⟩
  obtain ⟨_, ha, hb, hn, hs⟩ := h
  refine ⟨a, b, 0, m, Nat.odd_iff.mpr ha, Nat.odd_iff.mpr hb, ?_, ?_⟩
  · simpa using hn
  · simpa using hs

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi he
  obtain ⟨t, ht⟩ := he
  let i : Fin 75 := ⟨(n - 251) / 2, by omega⟩
  have e : 251 + 2 * i.val = n := by dsimp [i]; omega
  rw [← e]
  exact project (251 + 2 * i.val) (oddPairs.getD i.val (0,0,0)) (table i)
