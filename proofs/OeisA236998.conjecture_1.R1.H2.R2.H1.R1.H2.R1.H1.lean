import OMAReductions.R_OeisA236998_conjecture_1_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The reduction by @josephabickel includes H1_holds.
   Verify both parities and limit the smaller addend. -/

private def totientPairs : List (ℕ × ℕ) :=
  [(1, 250), (2, 250), (19, 234), (7, 247), (3, 252), (4, 252),
   (17, 240), (1, 257), (2, 257), (4, 256), (6, 255), (5, 257),
   (20, 243), (30, 234), (8, 257), (7, 259), (7, 260), (9, 259),
   (9, 260), (15, 255), (15, 256), (16, 256), (3, 270), (1, 273),
   (2, 273), (4, 272), (18, 259), (3, 275), (4, 275), (24, 256),
   (6, 275), (27, 255), (10, 273), (34, 250), (12, 273), (1, 285),
   (2, 285), (16, 272), (9, 280), (5, 285), (16, 275), (20, 272),
   (1, 292), (2, 292), (7, 288), (24, 272), (1, 296), (2, 296),
   (23, 276), (8, 292), (5, 296), (10, 292), (51, 252), (8, 296),
   (1, 304), (2, 304), (4, 303), (12, 296), (5, 304), (37, 273),
   (9, 302), (8, 304), (7, 306), (10, 304), (9, 306), (1, 315),
   (2, 315), (15, 303), (7, 312), (5, 315), (9, 312), (19, 303),
   (3, 320), (4, 320), (10, 315), (3, 323), (4, 323), (32, 296),
   (3, 326), (4, 326), (65, 266), (6, 326), (30, 303), (7, 327),
   (15, 320), (9, 327), (13, 324), (15, 323), (11, 328), (7, 333),
   (14, 327), (9, 333), (3, 340), (4, 340), (9, 336), (6, 340),
   (14, 333), (58, 290), (34, 315), (7, 343), (18, 333), (9, 343),
   (27, 326), (13, 341), (13, 342), (16, 340), (14, 343), (7, 351),
   (19, 340), (9, 351), (18, 343), (21, 341), (11, 352), (24, 340),
   (1, 364), (2, 364), (7, 360), (3, 365), (4, 365), (13, 357),
   (1, 370), (2, 370), (117, 256), (10, 364), (5, 370), (12, 364),
   (29, 348), (3, 375), (4, 375), (10, 370), (1, 380), (2, 380),
   (26, 357), (19, 365), (5, 380), (35, 351), (3, 384), (4, 384),
   (24, 365), (6, 384), (13, 378), (12, 380), (36, 357), (19, 375),
   (1, 394), (2, 394), (7, 390), (34, 364), (5, 394), (16, 384)]

private def represents (n : ℕ) (v : ℕ × ℕ) : Prop :=
  let x := v.1
  let y := v.2
  x ≤ 117 ∧ 0 < x ∧ x < y ∧ x + y = n ∧ IsSquare (x.totient * y.totient)

private instance (n : ℕ) (v : ℕ × ℕ) : Decidable (represents n v) := by
  rcases v with ⟨x, y⟩
  unfold represents
  dsimp only
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ i : Fin 150,
    represents (251 + i.val) (totientPairs.getD i.val (0,0)) := by
  decide +kernel

private theorem project (n : ℕ) (v : ℕ × ℕ) (h : represents n v) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = n ∧ IsSquare (x.totient * y.totient) := by
  rcases v with ⟨x, y⟩
  exact ⟨x, y, h.2⟩

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n lo hi _
  let i : Fin 150 := ⟨(n - 251), by omega⟩
  have e : 251 + i.val = n := by dsimp [i]; omega
  rw [← e]
  exact project (251 + i.val) (totientPairs.getD i.val (0,0)) (table i)
