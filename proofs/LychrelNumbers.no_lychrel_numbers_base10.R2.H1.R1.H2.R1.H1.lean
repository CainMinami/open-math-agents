import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1_H2_R1
import Mathlib

-- Instance: n = 363. It is a base-10 palindrome, 11 divides 363,
-- the digit sums 6, 12, 6 include a value at least 10, and
-- lychrelStep^[2] (lychrelStep 363) = 4884, which is a palindrome.
-- The only other n in 301..600 with both the palindrome and divisibility
-- hypotheses is 484, and lychrelStep^[22] (lychrelStep 484) is a palindrome.

open LychrelNumbers

private theorem ly_363 : IsPalindrome10 (lychrelStep^[2] (lychrelStep 363)) := by
  unfold IsPalindrome10
  decide

private theorem ly_484 : IsPalindrome10 (lychrelStep^[22] (lychrelStep 484)) := by
  unfold IsPalindrome10
  decide

private theorem ly_ch301 (n : ℕ) (h1 : 301 ≤ n) (h2 : n ≤ 325)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

private theorem ly_ch326 (n : ℕ) (h1 : 326 ≤ n) (h2 : n ≤ 350)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

private theorem ly_ch351 (n : ℕ) (h1 : 351 ≤ n) (h2 : n ≤ 375)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)
    | exact ⟨2, ly_363⟩

private theorem ly_ch376 (n : ℕ) (h1 : 376 ≤ n) (h2 : n ≤ 400)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

private theorem ly_ch401 (n : ℕ) (h1 : 401 ≤ n) (h2 : n ≤ 425)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

private theorem ly_ch426 (n : ℕ) (h1 : 426 ≤ n) (h2 : n ≤ 450)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

private theorem ly_ch451 (n : ℕ) (h1 : 451 ≤ n) (h2 : n ≤ 475)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

private theorem ly_ch476 (n : ℕ) (h1 : 476 ≤ n) (h2 : n ≤ 500)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)
    | exact ⟨22, ly_484⟩

private theorem ly_ch501 (n : ℕ) (h1 : 501 ≤ n) (h2 : n ≤ 525)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

private theorem ly_ch526 (n : ℕ) (h1 : 526 ≤ n) (h2 : n ≤ 550)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

private theorem ly_ch551 (n : ℕ) (h1 : 551 ≤ n) (h2 : n ≤ 575)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

private theorem ly_ch576 (n : ℕ) (h1 : 576 ≤ n) (h2 : n ≤ 600)
    (h11 : 11 ∣ n) (hpal : IsPalindrome10 n) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n)) := by
  interval_cases n <;> first
    | exact absurd h11 (by decide)
    | exact absurd hpal (by unfold IsPalindrome10; decide)

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi h11 hpal _
  have hc : (301 ≤ n ∧ n ≤ 325) ∨ (326 ≤ n ∧ n ≤ 350) ∨ (351 ≤ n ∧ n ≤ 375) ∨ (376 ≤ n ∧ n ≤ 400) ∨ (401 ≤ n ∧ n ≤ 425) ∨ (426 ≤ n ∧ n ≤ 450) ∨ (451 ≤ n ∧ n ≤ 475) ∨ (476 ≤ n ∧ n ≤ 500) ∨ (501 ≤ n ∧ n ≤ 525) ∨ (526 ≤ n ∧ n ≤ 550) ∨ (551 ≤ n ∧ n ≤ 575) ∨ (576 ≤ n ∧ n ≤ 600) := by omega
  rcases hc with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact ly_ch301 n (by omega) (by omega) h11 hpal
  · exact ly_ch326 n (by omega) (by omega) h11 hpal
  · exact ly_ch351 n (by omega) (by omega) h11 hpal
  · exact ly_ch376 n (by omega) (by omega) h11 hpal
  · exact ly_ch401 n (by omega) (by omega) h11 hpal
  · exact ly_ch426 n (by omega) (by omega) h11 hpal
  · exact ly_ch451 n (by omega) (by omega) h11 hpal
  · exact ly_ch476 n (by omega) (by omega) h11 hpal
  · exact ly_ch501 n (by omega) (by omega) h11 hpal
  · exact ly_ch526 n (by omega) (by omega) h11 hpal
  · exact ly_ch551 n (by omega) (by omega) h11 hpal
  · exact ly_ch576 n (by omega) (by omega) h11 hpal
