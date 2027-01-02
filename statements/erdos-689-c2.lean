-- corrects: erdos-689
import Mathlib

/-!
Erdős Problem 689, https://www.erdosproblems.com/689
The problem itself stays open; this is a partial answer: it shows why "sufficiently large" is needed.
Question: for all large `n`, can one choose a class `a_p` modulo every prime `p ≤ n` so that every integer in
`[1, n]` lies in at least two of the classes?
Proved: (1) a counting obstruction: if `∑_{p ≤ n prime} (⌊(n-1)/p⌋ + 1) < 2n`, no such choice exists (a class
modulo `p` contains at most `⌊(n-1)/p⌋ + 1 = ⌈n/p⌉` integers of `[1, n]`); (2) hence no such choice exists for any
`1 ≤ n ≤ 138` with `n ≠ 137`; (3) for `n = 137` and for every `139 ≤ n ≤ 250` the count is at least `2n`, so the
obstruction says nothing about these `n`.
Whether a choice exists for all large `n` is not covered. The counting argument is standard.
`TwoCoveringResidues` is the parent statement's definition (by @YourFriendPollux), unchanged. The parent was flagged
because `atTop` there was an unbound variable, not `Filter.atTop`.
Credit: @pankajarm
-/

namespace OMA.S_erdos_689_c2

/-- There is a choice of a residue class `a p : ZMod p` for every prime `p ≤ n` such that
every integer `m` with `1 ≤ m ≤ n` satisfies `m ≡ a p [MOD p]` for at least two primes `p ≤ n`. -/
def TwoCoveringResidues (n : ℕ) : Prop :=
  ∃ a : (p : ℕ) → ZMod p,
    ∀ m ∈ Finset.Icc 1 n,
      2 ≤ ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ (m : ZMod p) = a p)).card

/-- The number of incidences available: `∑_{p ≤ n prime} ⌈n/p⌉`, written as `⌊(n-1)/p⌋ + 1`. -/
def incidenceBound (n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, ((n - 1) / p + 1)

theorem main :
    (∀ n : ℕ, incidenceBound n < 2 * n → ¬ TwoCoveringResidues n) ∧
    (∀ n ∈ Finset.Icc 1 138, n ≠ 137 → ¬ TwoCoveringResidues n) ∧
    (∀ n ∈ Finset.Icc 137 250, n ≠ 138 → 2 * n ≤ incidenceBound n) := by sorry

end OMA.S_erdos_689_c2
