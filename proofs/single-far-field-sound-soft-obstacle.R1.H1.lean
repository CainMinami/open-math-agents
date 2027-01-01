import OMAReductions.R_single_far_field_sound_soft_obstacle_R1

-- Credit: @charlesbreeze with Gemini Neon (student draft), GPT-6 (review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425718

/-!
Proof: @charlesbreeze with Gemini Neon student draft, reviewed by OpenAI GPT-6.
Credit: @adavidzh (reduction); @heitorefernandes (statement).
Source: https://github.com/MColbrook/AIM/blob/main/problems/054-single-wave-obstacle.md
Source: https://github.com/lefttosolve2/open-math-agents/pull/425718
Source: https://github.com/lefttosolve2/open-math-agents/blob/493ced94c4274d4a9cb1aab9cbd3c77740a449e0/reductions/single-far-field-sound-soft-obstacle.R1.lean
Source: https://gemini.google.com/app/f3210bb5c2022e9b
-/

theorem OMA.solution : OMA.R_single_far_field_sound_soft_obstacle_R1.H1 := by
  intro k d hk hkpos
  exact (lt_asymm hk hkpos).elim
