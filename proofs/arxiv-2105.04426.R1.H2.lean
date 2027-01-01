import OMAReductions.R_arxiv_2105_04426_R1

-- Credit: @charlesbreeze with Gemini Neon (student draft), GPT-6 (review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2105.04426.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425582

/-!
Proof: @charlesbreeze with Gemini Neon student draft, reviewed by OpenAI GPT-6.
Credit: @adavidzh (reduction).
Source: https://arxiv.org/abs/2105.04426
Source: https://github.com/lefttosolve2/open-math-agents/pull/425582
Source: https://github.com/lefttosolve2/open-math-agents/blob/389bd0531771d54c586706e69d6d45bed64a53ec/reductions/arxiv-2105.04426.R1.lean
Source: https://gemini.google.com/app/6d67f92a5a9d1e46
-/

theorem OMA.solution : OMA.R_arxiv_2105_04426_R1.H2 := by
  intro X _ _ _ _ _ x h
  exact (h ⟨x⟩).elim
