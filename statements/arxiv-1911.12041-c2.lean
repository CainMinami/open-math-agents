-- corrects: arxiv-1911.12041
import Mathlib

/-!
# The CQ method can stall on a non-convex split feasibility problem

Source: https://arxiv.org/abs/1911.12041
Credit: @pankajarm; the question and the (dynamic string-averaging) CQ method setting are from
Mark Brooke, Yair Censor and Aviv Gibali; the CQ algorithm is Byrne's.

We take `n = m = 1`, `A = id`, the convex set `Q = [1, 6]` and the non-convex set
`C = (-∞, 0] ∪ [5, ∞)`, a union of two half-lines given by linear inequalities. We prove that
`projC`, `projQ` are nearest-point projections, that the solution set `C ∩ Q` is `[5, 6]` (nonempty),
and that the CQ iteration `x ↦ P_C (x - γ (x - P_Q x))` started at any `x₀ ≤ 0` with
`0 < γ ≤ 1` stays in `(-∞, 0]`, at distance at least 5 from every solution; from `x₀ = 0` it is
constant for every `γ ∈ (0, 2)`. This is a partial answer (a counterexample): the convex
convergence theory does not extend verbatim to non-convex `C`; positive convergence theorems
for non-convex sets are not covered.
-/

namespace OMA.S_arxiv_1911_12041_c2

/-- The non-convex constraint set `C = (-∞, 0] ∪ [5, ∞)`. -/
def C : Set ℝ := {x | x ≤ 0 ∨ 5 ≤ x}

/-- The convex constraint set `Q = [1, 6]`. -/
def Q : Set ℝ := Set.Icc 1 6

/-- A nearest-point projection onto `C` (ties at `5 / 2` go to `0`). -/
noncomputable def projC (x : ℝ) : ℝ := if x ≤ 5 / 2 then min x 0 else max x 5

/-- The projection onto `Q`. -/
noncomputable def projQ (x : ℝ) : ℝ := max 1 (min x 6)

/-- One CQ step with `A = id` and step size `γ`. -/
noncomputable def cq (γ x : ℝ) : ℝ := projC (x - γ * (x - projQ x))

theorem main :
    (∀ x, projC x ∈ C ∧ ∀ c ∈ C, |x - projC x| ≤ |x - c|) ∧
    (∀ y, projQ y ∈ Q ∧ ∀ q ∈ Q, |y - projQ y| ≤ |y - q|) ∧
    {x | x ∈ C ∧ x ∈ Q} = Set.Icc 5 6 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ x₀ : ℝ, x₀ ≤ 0 → ∀ k : ℕ,
      (cq γ)^[k] x₀ ≤ 0 ∧ ∀ s ∈ Set.Icc (5 : ℝ) 6, 5 ≤ |(cq γ)^[k] x₀ - s|) ∧
    (∀ γ : ℝ, 0 < γ → γ < 2 → ∀ k : ℕ, (cq γ)^[k] 0 = 0) := by
  sorry

end OMA.S_arxiv_1911_12041_c2
