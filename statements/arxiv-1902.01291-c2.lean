-- corrects: arxiv-1902.01291
import Mathlib

/-!
# Linear anti-power bounds: long constant runs forbid them, aperiodicity is necessary

Source: https://arxiv.org/abs/1902.01291
Credit: @pankajarm; the conjecture is by Aaron Berger and Colin Defant (source).

The conjecture asks for `C = C(W)` such that for all `i` and `k ≥ 1` the word `W` has a
`k`-anti-power with block length at most `C k` starting at position `i` (`HasLinearAntiPowers`).
This is a partial answer about which words can satisfy it. (1) Any word with arbitrarily long
constant factors fails it (already for `k = 2`). (2) The characteristic word of the perfect squares
is aperiodic and fails it, so some niceness condition is needed; this word is not recurrent.
(3) Any word satisfying it is aperiodic. The conjecture for morphic words is not covered.
-/

namespace OMA.S_arxiv_1902_01291_c2

/-- Eventually periodic: `W (n + p) = W n` for all `n ≥ N`, for some `p > 0`. -/
def EventuallyPeriodic {α : Type} (W : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, W (n + p) = W n

/-- `W` has a `k`-anti-power with block length `m ≥ 1` starting at position `i`: the blocks
`x ↦ W (i + a * m + x)` (`x < m`), for `a < k`, are pairwise distinct. -/
def AntiPowerAt {α : Type} (W : ℕ → α) (i k m : ℕ) : Prop :=
  0 < m ∧ ∀ a < k, ∀ b < k, a ≠ b → ∃ x < m, W (i + a * m + x) ≠ W (i + b * m + x)

/-- The conclusion of the conjecture: a constant `C` with a `k`-anti-power of block length at most
`C k` at every starting position `i`, for every `k ≥ 1`. -/
def HasLinearAntiPowers {α : Type} (W : ℕ → α) : Prop :=
  ∃ C : ℕ, ∀ i k : ℕ, 1 ≤ k → ∃ m ≤ C * k, AntiPowerAt W i k m

/-- The characteristic word of the perfect squares. -/
def squareWord (n : ℕ) : Bool :=
  decide (Nat.sqrt n * Nat.sqrt n = n)

theorem main :
    (∀ (α : Type) (W : ℕ → α), (∀ L : ℕ, ∃ i, ∀ j < L, W (i + j) = W i) →
      ¬ HasLinearAntiPowers W) ∧
    (¬ EventuallyPeriodic squareWord ∧ ¬ HasLinearAntiPowers squareWord) ∧
    (∀ (α : Type) (W : ℕ → α), HasLinearAntiPowers W → ¬ EventuallyPeriodic W) := by
  sorry

end OMA.S_arxiv_1902_01291_c2
