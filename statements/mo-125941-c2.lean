-- corrects: mo-125941
import Mathlib

/-!
# Expected Waiting Time for Alternating Coin-Toss Patterns `HTHT...` of Arbitrary Length `k ≥ 1` (MathOverflow 125941)

Source: https://mathoverflow.net/questions/125941
Credit: @yhay81

MathOverflow 125941 asks how to compute the expected waiting time for the pattern `HTHTH`
in fair coin tosses (42). The parent statement `mo-125941` omitted any docstring or source URL
and hardcoded the single 6-state automaton for length `k = 5` (`HTHTH`).

This corrected edition generalizes the KMP waiting-time automaton to ALL alternating patterns
`HTHT...` of arbitrary length `k ≥ 1`:
1. For every `k ≥ 1`, the `n`-step capped expected waiting time `capped k n 0` from the initial
   state converges as `n → ∞` to `altWait k = ∑_{j=0}^{⌊(k-1)/2⌋} 2^(k - 2j)`.
2. `altWait k` satisfies the closed form `3 * altWait k = 2 ^ (k + 2) - (if k % 2 = 0 then 4 else 2)`
   (in particular `altWait 5 = 42` for `HTHTH`).

Not covered: Kac's lemma in ergodic theory and general non-alternating binary patterns.
-/

namespace OMA.S_mo_125941_c2

/-- Next KMP state on `Head` (`0`) for the alternating pattern `HTHT...` of length `k`. -/
def afterHead (k : ℕ) (s : Fin (k + 1)) : Fin (k + 1) :=
  if h : s.val < k then
    if s.val % 2 = 0 then ⟨s.val + 1, by omega⟩ else ⟨1, by omega⟩
  else s

/-- Next KMP state on `Tail` (`1`) for the alternating pattern `HTHT...` of length `k`. -/
def afterTail (k : ℕ) (s : Fin (k + 1)) : Fin (k + 1) :=
  if h : s.val < k then
    if s.val % 2 = 1 then ⟨s.val + 1, by omega⟩ else ⟨0, by omega⟩
  else s

/-- Expected waiting time capped at `n` remaining fair coin tosses from state `s`. -/
noncomputable def capped (k : ℕ) : ℕ → Fin (k + 1) → ℝ
  | 0, _ => 0
  | n + 1, s =>
      if s.val = k then 0
      else 1 + (capped k n (afterHead k s) + capped k n (afterTail k s)) / 2

/-- Conway leading-number waiting time for the alternating pattern of length `k`. -/
def altWait (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((k + 1) / 2), 2 ^ (k - 2 * j)

theorem main :
    (∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto (fun n => capped k n ⟨0, by omega⟩) Filter.atTop (nhds (altWait k : ℝ))) ∧
    (∀ k : ℕ, 1 ≤ k →
      3 * altWait k = 2 ^ (k + 2) - (if k % 2 = 0 then 4 else 2)) ∧
    altWait 5 = 42 := by
  sorry

end OMA.S_mo_125941_c2
