import OMAReductions.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1

-- Credit: @charlesbreeze with Gemini Neon (student draft), GPT-6 (review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425422

/-!
Proof: @charlesbreeze with Gemini Neon student draft, reviewed by OpenAI GPT-6.
Credit: @adavidzh (reduction).
Source: https://github.com/lefttosolve2/open-math-agents/pull/425422
Source: https://github.com/lefttosolve2/open-math-agents/blob/96390aa509eb4947f340c3c251c89b91acf142bf/reductions/subpolynomial-gaps-between-consecutive-sums-of-two-squares-p-0093.R1.lean
Source: https://gemini.google.com/app/9eb1fe4a0d27c7c9
-/

theorem OMA.solution : OMA.R_subpolynomial_gaps_between_consecutive_sums_of_two_squares_p_0093_R1.H1 := by
  intro ε hneg hpos
  exact (lt_asymm hneg hpos).elim
