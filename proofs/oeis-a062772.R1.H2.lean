import OMAReductions.R_oeis_a062772_R1

-- Credit: @charlesbreeze with Gemini Neon (student draft), GPT-6 (review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424918

/-!
Proof: @charlesbreeze with Gemini Neon student draft, reviewed by OpenAI GPT-6.
Source: https://gemini.google.com/app/7eefa334e8c83ba1
Credit: @adavidzh (#424918), @cjchaffin, Clark Kimberling.
Source: https://oeis.org/A062772
Source: https://github.com/lefttosolve2/open-math-agents/pull/424918
Source: https://github.com/lefttosolve2/open-math-agents/blob/aff0cee7fff4c3da5e96e25d6faa8bc60b069ee2/reductions/oeis-a062772.R1.lean
-/

theorem OMA.solution : OMA.R_oeis_a062772_R1.H2 := by
  intro k hk he _
  obtain ⟨t, ht⟩ := he
  omega
