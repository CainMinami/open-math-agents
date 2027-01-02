import OMAStatements.S_mo_361590_c2
import Mathlib

open OMA.S_mo_361590_c2

theorem OMA.solution : type_of% @OMA.S_mo_361590_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S c u r _ h x hx y hy
    have h1 := (h x hx).2
    have h2 := (h y hy).2
    simp only [sqd] at *
    nlinarith [sq_nonneg (x.1 + y.1 - 2 * c.1), sq_nonneg (x.2 + y.2 - 2 * c.2)]
  · intro S D hne hD
    obtain ⟨c, hc, hmin⟩ := S.exists_min_image (fun x => x.1) hne
    refine ⟨c, (1, 0), by simp, hc, fun x hx => ⟨?_, ?_⟩⟩
    · have := hmin x hx
      simp only at this ⊢
      linarith
    · exact hD x hx c hc
  · intro a b
    have hs : Real.sqrt (sqd a b) ^ 2 = sqd a b :=
      Real.sq_sqrt (by unfold sqd; positivity)
    have hr : (Real.sqrt (sqd a b) / 2) ^ 2 = sqd a b / 4 := by rw [div_pow, hs]; norm_num
    let c : ℝ × ℝ := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
    have da : sqd a c = sqd a b / 4 := by simp only [sqd, c]; ring
    have db : sqd b c = sqd a b / 4 := by simp only [sqd, c]; ring
    by_cases hab : a = b
    · subst hab
      refine ⟨c, (1, 0), by simp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        (simp only [c]; linarith)
    · have hu : ((-(b.2 - a.2), b.1 - a.1) : ℝ × ℝ) ≠ 0 := by
        intro h
        apply hab
        have e1 := congrArg Prod.fst h
        have e2 := congrArg Prod.snd h
        simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2
        exact Prod.ext (by linarith) (by linarith)
      refine ⟨c, _, hu, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [c]; nlinarith
      · rw [hr, da]
      · simp only [c]; nlinarith
      · rw [hr, db]
