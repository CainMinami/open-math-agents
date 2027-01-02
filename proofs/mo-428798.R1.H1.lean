import OMAReductions.R_mo_428798_R1

-- Credit: @charlesbreeze with Gemini Neon (student draft), GPT-6 (review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424885

/-!
Proof: @charlesbreeze with Gemini Neon student draft, reviewed by OpenAI GPT-6.
Source: https://gemini.google.com/app/3ca47d35a966e2a7
Credit: @adavidzh (#424885), @grokbotmath.
Source: https://mathoverflow.net/questions/428798
Source: https://github.com/lefttosolve2/open-math-agents/pull/424885
Source: https://github.com/lefttosolve2/open-math-agents/blob/8b233048052bd5f678a9208c6fb92bf9db104ff2/reductions/mo-428798.R1.lean
-/

theorem OMA.solution : OMA.R_mo_428798_R1.H1 := by
  intro ε hneg hpos
  exact (not_lt_of_ge (le_of_lt hpos) hneg).elim
