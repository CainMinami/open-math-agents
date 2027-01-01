import OMAReductions.R_oeis_a258141_R2
import Mathlib

/-!
For the even windows in A258141, first remove starts within three of
an admissible square. Those have a witness with second prime 2 or 3.
Away from them, the six candidates start at an odd k greater than 3.
Only two can be prime. The converse below shows that this search
restriction does not strengthen the remaining existence question.

Source https://oeis.org/A258141 (Zhi-Wei Sun), statement by @JeremyDevs,
parent #427538 by @JGuilherme2005. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a258141_R2_H1_R1

/-- Two tests for a six-term window starting at an odd number above 3. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 < k → k%2 = 1 →
    ((∃ r : ℕ, r ≤ 5 ∧ (k+r).Prime) ↔
      (k + (if k%3 = 0 then 2 else 0)).Prime ∨
      (k + (if k%3 = 2 then 2 else 4)).Prime)

/-- The residual search away from admissible squares. -/
def H2 : Prop :=
  ∀ n : ℕ, 49 ≤ n → Even n →
    (∀ q : ℕ, q.Prime → ¬ (n ≤ q + 4 ∧ q + 4 ≤ n + 5)) →
    (∀ q : ℕ, q.Prime → ¬ (n ≤ q + 25 ∧ q + 25 ≤ n + 5)) →
    (∀ q : ℕ, q.Prime → ¬ (n ≤ q + 49 ∧ q + 49 ≤ n + 5)) →
    (¬ ∃ p : ℕ, p.Prime ∧ (2*p+3).Prime ∧ p^2 ≤ n+3 ∧ n ≤ p^2+3) →
    ∃ p : ℕ, p.Prime ∧ (2*p+3).Prime ∧ p%2 = 1 ∧ p^2+3 < n ∧
      let k := n-p^2
      (k + (if k%3 = 0 then 2 else 0)).Prime ∨
      (k + (if k%3 = 2 then 2 else 4)).Prime

theorem two_tests : H1 := by
  intro k hk odd
  constructor
  · rintro ⟨r, hr, hp⟩
    have parity := hp.eq_two_or_odd
    have nonzero : (k+r)%3 ≠ 0 := by
      intro h
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
    have cases' : r = (if k%3 = 0 then 2 else 0) ∨
        r = (if k%3 = 2 then 2 else 4) := by
      split_ifs <;> omega
    rcases cases' with e | e
    · left
      rwa [← e]
    · right
      rwa [← e]
  · rintro (h | h)
    · exact ⟨if k%3 = 0 then 2 else 0, by split <;> decide, h⟩
    · exact ⟨if k%3 = 2 then 2 else 4, by split <;> decide, h⟩

lemma odd_start {n p : ℕ} (even : Even n) (odd : p%2 = 1) (lt : p^2+3 < n) :
    (n-p^2)%2 = 1 := by
  have sq : p^2%2 = 1 := by rw [Nat.pow_mod, odd]
  obtain ⟨u, hu⟩ := even
  omega

theorem necessary : OMA.R_oeis_a258141_R2.H1 → H2 := by
  intro h n hn even no2 no5 no7 far
  obtain ⟨r, hr, p, q, hp, hq, ht, eq⟩ := h n hn even no2 no5 no7
  have odd : p%2 = 1 := by
    rcases hp.eq_two_or_odd with e | e
    · subst p
      exact False.elim (no2 q hq (by norm_num at eq; omega))
    · exact e
  have low := hq.two_le
  have lt : p^2+3 < n := by
    by_contra! hle
    exact far ⟨p, hp, ht, by omega, hle⟩
  refine ⟨p, hp, ht, odd, lt, ?_⟩
  apply (two_tests (n-p^2) (by omega) (odd_start even odd lt)).mp
  exact ⟨r, hr, by rwa [show n-p^2+r = q by omega]⟩

theorem main : H1 → H2 → OMA.R_oeis_a258141_R2.H1 := by
  intro tests search n hn even no2 no5 no7
  by_cases near : ∃ p : ℕ, p.Prime ∧ (2*p+3).Prime ∧ p^2 ≤ n+3 ∧ n ≤ p^2+3
  · obtain ⟨p, hp, ht, left, right⟩ := near
    by_cases h : n ≤ p^2+2
    · exact ⟨p^2+2-n, by omega, p, 2, hp, by decide, ht, by omega⟩
    · exact ⟨0, by decide, p, 3, hp, by decide, ht, by omega⟩
  obtain ⟨p, hp, ht, odd, lt, prime⟩ := search n hn even no2 no5 no7 near
  obtain ⟨r, hr, hq⟩ := (tests (n-p^2) (by omega) (odd_start even odd lt)).mpr prime
  exact ⟨r, hr, p, n-p^2+r, hp, hq, ht, by omega⟩

end OMA.R_oeis_a258141_R2_H1_R1
