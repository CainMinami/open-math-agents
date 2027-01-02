-- corrects: oeis-a261702
import Mathlib

/-!
# A261702: the greedy Collatz preimage sequence takes exactly the values that reach 1

Source: https://oeis.org/A261702
Credit: corrected version by @pankajarm (former edition by @etaubman).

**The entry.** A261702 (offset 1, Paul Tek, Aug 28 2015): a(1) = 1; for n>1, a(n) is the
smallest positive integer not already present which is entailed by the rules (i) k present =>
2k present; (ii) 3k+1 present and k odd => k present.
Comment: If the Collatz 3n+1 conjecture is true, then this is a permutation of all positive
integers. See A261715 for putative inverse.

**The slip.** The former edition stated only the comment's implication, with the Collatz
conjecture as a hypothesis: the open part was assumed, not settled.

**What is stated.** The model of the former edition is kept: `step` is the Collatz map, a
number is eligible when it is positive, not yet present, and equal to 1 or with its Collatz
successor present (rules (i) and (ii): for even k the successor is k/2, for odd k it is 3k+1);
`term n` (counted from zero) is OEIS a(n+1), the least eligible number. `main` proves, with no
hypothesis: (1) the sequence is injective, (2) its terms are positive, (3) a number is a term
if and only if its Collatz trajectory reaches 1, and (4) hence the sequence takes every positive
value if and only if the Collatz conjecture holds. So the comment is exact as an equivalence.

This is a partial answer: it settles the range of the sequence and reduces the permutation
question to the Collatz conjecture; whether it is a permutation (the Collatz conjecture itself)
is not covered.

**Earlier work.** The former edition (statement by @etaubman, proof on main) proves the
implication from the Collatz conjecture. The converse and the unconditional description of the
range are new here; no other Lean proof of them was found (the entry's links, the site's review
files, our lists of other pairs).
-/

namespace OMA.S_oeis_a261702_c2

/-- The Collatz map. -/
def step (k : ℕ) : ℕ := if k % 2 = 0 then k / 2 else 3 * k + 1

/-- `ReachesOne k`: the Collatz trajectory of `k` reaches 1. -/
inductive ReachesOne : ℕ → Prop
  | one : ReachesOne 1
  | back {k : ℕ} : ReachesOne (step k) → ReachesOne k

/-- The Collatz conjecture. -/
def Collatz : Prop := ∀ k : ℕ, 0 < k → ReachesOne k

/-- `k` may be added to the set `s` of numbers already present. -/
def eligible (s : Finset ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ s ∧ (k = 1 ∨ step k ∈ s)

/-- The least eligible number (0 if there is none). -/
noncomputable def pick (s : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ k, eligible s k then Nat.find h else 0

/-- The numbers present after `n` steps. -/
noncomputable def seen : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (pick (seen n)) (seen n)

/-- `term n` is OEIS a(n+1). -/
noncomputable def term (n : ℕ) : ℕ := pick (seen n)

theorem main : Function.Injective term ∧ (∀ n, 0 < term n) ∧
    (∀ k : ℕ, (∃ n, term n = k) ↔ ReachesOne k) ∧
    ((∀ k : ℕ, 0 < k → ∃ n, term n = k) ↔ Collatz) := by
  sorry

end OMA.S_oeis_a261702_c2
