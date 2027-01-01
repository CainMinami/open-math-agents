import OMAReductions.R_oeis_a392184_R1

-- Credit: @charlesbreeze with Gemini Neon (student draft), GPT-6 (review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425651

/-!
Proof: @charlesbreeze with Gemini Neon student draft, reviewed by OpenAI GPT-6.
Credit: @adavidzh (reduction); Sudharsan Rajendiran (statement).
Source: https://oeis.org/A392184
Source: https://github.com/lefttosolve2/open-math-agents/pull/425651
Source: https://github.com/lefttosolve2/open-math-agents/blob/c9a5d2c4d14ae1446d28f55bbbd1afeb7b1a20a1/reductions/oeis-a392184.R1.lean
Source: https://gemini.google.com/app/f187422ff6d8908f
-/

theorem OMA.solution : OMA.R_oeis_a392184_R1.H1 := by
  intro p hEven hPrime hGt
  rcases hPrime.eq_two_or_odd with h2 | hOdd <;> omega
