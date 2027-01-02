import OMAReductions.R_oeis_a163846_R1

-- Credit: @charlesbreeze with Gemini Neon (student draft), GPT-6 (review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425013

/-!
Proof: @charlesbreeze with Gemini Neon student draft, reviewed by OpenAI GPT-6.
Credit: @adavidzh, Sudharsan Rajendiran.
Source: https://gemini.google.com/app/55600776227bfa09
Source: https://oeis.org/A163846
Source: https://github.com/lefttosolve2/open-math-agents/pull/425013
Source: https://github.com/lefttosolve2/open-math-agents/blob/94867c9199d1d8079307f4def5870483cd559ce8/reductions/oeis-a163846.R1.lean
-/

theorem OMA.solution : OMA.R_oeis_a163846_R1.H1 := by
  intro p q heven hp _ h3p _
  have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero heven
  rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
