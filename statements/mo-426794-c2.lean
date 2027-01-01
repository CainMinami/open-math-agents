-- corrects: mo-426794
import Mathlib

/-!
A game of harmonic series(s), https://mathoverflow.net/questions/426794
Credit: @pankajarm
Three facts about the game `H_A`, built on Will Brian's comment that a one-term block ends the game. A play is modelled
as `K 0 = 0 < K 1 < K 2 < ...` with `K (n+1)` the question's `k_n`; strategies see the whole history and must be legal.
(1) After the first block, a one-term block forces every later block to have one term. (2) If `A` contains `log 2` and
`1 - log 2`, then player 1 has a winning strategy, so a payoff set with two points can suffice (unlike Baker's game, where
countable payoff sets lose). (3) Let `r_k` be the sum of the play in which player 1 opens with `k` and all later blocks
have one term. If `A` contains none of the countably many numbers `r_1, r_2, ...`, player 2 has a winning strategy.
This is a partial answer: it gives one sufficient and one necessary condition for Question 2, open `A` or not; it gives no
characterisation of the winning open sets and says nothing on Question 1 (an undetermined `H_A`).
-/

namespace OMA.S_mo_426794_c2

/-- The sum of `1 / i` over the block `a < i ≤ b`. -/
noncomputable def mass (a b : ℕ) : ℝ := ∑ i ∈ Finset.Ioc a b, 1 / (i : ℝ)

/-- The move from `K n` to `K (n + 1)` is legal. -/
def LegalMove (K : ℕ → ℕ) (n : ℕ) : Prop :=
  K n < K (n + 1) ∧ (0 < n → mass (K n) (K (n + 1)) < mass (K (n - 1)) (K n))

/-- A complete legal play. -/
def IsPlay (K : ℕ → ℕ) : Prop := K 0 = 0 ∧ ∀ n, LegalMove K n

/-- The history `[K 0, ..., K n]` seen before the move to `K (n + 1)`. -/
def history (K : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range (n + 1)).map K

/-- `σ` always answers legally at the moves `n` with `n % 2 = p` (player 1: `p = 0`, player 2: `p = 1`). -/
def LegalStrategy (p : ℕ) (σ : List ℕ → ℕ) : Prop :=
  ∀ (K : ℕ → ℕ) (n : ℕ), K 0 = 0 → (∀ m < n, LegalMove K m) → n % 2 = p →
    LegalMove (Function.update K (n + 1) (σ (history K n))) n

def Follows (p : ℕ) (σ : List ℕ → ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ n, n % 2 = p → K (n + 1) = σ (history K n)

/-- The signed harmonic series of the play `K` converges to `x`; block number `n` carries the sign `(-1) ^ n`. -/
def HasValue (K : ℕ → ℕ) (x : ℝ) : Prop :=
  ∃ s : ℕ → ℝ, (∀ n i, K n < i → i ≤ K (n + 1) → s i = (-1) ^ n) ∧
    Filter.Tendsto (fun N => ∑ i ∈ Finset.Ioc 0 N, s i / (i : ℝ)) Filter.atTop (nhds x)

def PlayerOneWins (A : Set ℝ) : Prop :=
  ∃ σ, LegalStrategy 0 σ ∧ ∀ K, IsPlay K → Follows 0 σ K → ∃ x ∈ A, HasValue K x

def PlayerTwoWins (A : Set ℝ) : Prop :=
  ∃ σ, LegalStrategy 1 σ ∧ ∀ K, IsPlay K → Follows 1 σ K → ¬ ∃ x ∈ A, HasValue K x

/-- The sum of the play `k, k + 1, k + 2, ...`. -/
noncomputable def r (k : ℕ) : ℝ :=
  mass 0 k + (-1) ^ (k + 1) * (Real.log 2 - ∑ i ∈ Finset.Ioc 0 k, (-1) ^ (i + 1) / (i : ℝ))

theorem main :
    (∀ K, IsPlay K → ∀ n, 1 ≤ n → K (n + 1) = K n + 1 → ∀ m, n ≤ m → K (m + 1) = K m + 1) ∧
    (∀ A : Set ℝ, Real.log 2 ∈ A → 1 - Real.log 2 ∈ A → PlayerOneWins A) ∧
    (∀ k, 1 ≤ k → IsPlay (fun n => if n = 0 then 0 else k + n - 1) ∧
      HasValue (fun n => if n = 0 then 0 else k + n - 1) (r k)) ∧
    (∀ A : Set ℝ, (∀ k, 1 ≤ k → r k ∉ A) → PlayerTwoWins A) := by sorry

end OMA.S_mo_426794_c2
