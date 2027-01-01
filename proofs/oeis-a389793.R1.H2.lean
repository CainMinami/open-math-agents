import OMAReductions.R_oeis_a389793_R1

-- Credit: @charlesbreeze with Gemini Neon (student draft), GPT-6 (review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425921

/-!
Proof: @charlesbreeze with Gemini Neon student draft, reviewed by OpenAI GPT-6.
Credit: @adavidzh; @JeremyDevs; Zhi-Wei Sun.
Source: https://oeis.org/A389793
Source: https://github.com/lefttosolve2/open-math-agents/pull/425921
Source: https://github.com/lefttosolve2/open-math-agents/blob/0aa52b67e27510d8f8b9c454925e3b57676a6492/reductions/oeis-a389793.R1.lean
Source: https://gemini.google.com/app/4e4aacda724a1c5d
-/

theorem OMA.solution : OMA.R_oeis_a389793_R1.H2 := by
  intro r h _
  exact (h ⟨r⟩).elim
