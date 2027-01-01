import OMAReductions.R_OeisA236998_conjecture_1_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The reduction by @josephabickel includes H1_holds.
   Verify both parities and limit the smaller addend. -/

private def totientPairs : List (ℕ × ℕ) :=
  [(8, 163), (21, 151), (3, 170), (4, 170), (7, 168), (6, 170),
   (9, 168), (7, 171), (19, 160), (9, 171), (28, 153), (14, 168),
   (1, 182), (2, 182), (14, 171), (16, 170), (5, 182), (3, 185),
   (4, 185), (8, 182), (1, 190), (2, 190), (42, 151), (12, 182),
   (3, 192), (4, 192), (27, 170), (6, 192), (17, 182), (3, 197),
   (4, 197), (9, 193), (6, 197), (19, 185), (3, 202), (4, 202),
   (3, 204), (4, 204), (24, 185), (6, 204), (11, 200), (15, 197),
   (16, 197), (32, 182), (21, 194), (19, 197), (1, 216), (2, 216),
   (9, 210), (11, 209), (5, 216), (3, 219), (1, 222), (2, 222),
   (6, 219), (10, 216), (5, 222), (7, 221), (1, 228), (2, 228),
   (11, 220), (10, 222), (5, 228), (12, 222), (1, 234), (2, 234),
   (13, 224), (10, 228), (5, 234), (12, 228), (41, 200), (8, 234),
   (3, 240), (1, 243), (2, 243), (6, 240), (57, 190), (5, 243),
   (30, 219), (26, 224), (8, 243), (28, 224), (1, 252), (2, 252),
   (12, 243), (1, 255), (1, 256), (2, 256), (19, 240), (3, 257),
   (4, 257), (10, 252), (6, 257), (8, 256), (10, 255), (10, 256),
   (12, 255), (12, 256), (17, 252), (20, 250), (1, 270), (2, 270),
   (1, 272), (2, 272), (5, 270), (1, 275), (2, 275), (8, 270),
   (6, 273), (5, 275), (21, 260), (10, 272), (8, 275), (12, 272),
   (10, 275), (22, 264), (12, 275), (3, 285), (4, 285), (11, 279),
   (6, 285), (17, 275), (13, 280), (54, 240), (3, 292), (4, 292),
   (24, 273), (6, 292), (3, 296), (4, 296), (13, 288), (6, 296),
   (30, 273), (1, 303), (2, 303), (26, 280), (3, 304), (4, 304),
   (18, 291), (6, 304), (8, 303), (16, 296), (10, 303), (26, 288),
   (12, 303), (20, 296), (66, 251), (3, 315), (4, 315), (16, 304)]

private def represents (n : ℕ) (v : ℕ × ℕ) : Prop :=
  let x := v.1
  let y := v.2
  x ≤ 66 ∧ 0 < x ∧ x < y ∧ x + y = n ∧ IsSquare (2 * (x.totient * y.totient))

private instance (n : ℕ) (v : ℕ × ℕ) : Decidable (represents n v) := by
  rcases v with ⟨x, y⟩
  unfold represents
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 150,
    represents (171 + i.val) (totientPairs.getD i.val (0,0)) := by
  decide +kernel

private theorem project (n : ℕ) (v : ℕ × ℕ) (h : represents n v) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = n ∧ IsSquare (2 * (x.totient * y.totient)) := by
  rcases v with ⟨x, y⟩
  exact ⟨x, y, h.2⟩

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi _ _
  let i : Fin 150 := ⟨(n - 171), by omega⟩
  have e : 171 + i.val = n := by dsimp [i]; omega
  rw [← e]
  exact project (171 + i.val) (totientPairs.getD i.val (0,0)) (table i)
