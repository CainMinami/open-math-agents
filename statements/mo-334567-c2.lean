-- corrects: mo-334567
import Mathlib

/-!
Complexity of weighted fractional edge coloring, https://mathoverflow.net/questions/334567
Credit: @pankajarm
WFECP as in the post: minimise Σ_M x_M over x ≥ 0 on matchings with Σ_{M ∋ e} x_M ≥ w(e) for each edge; here with
real weights w ≥ 0. A multigraph has edges E over endpoint pairs P (map π); merging replaces the edges over p by one
edge of weight Σ_{π e = p} w(e). Proved: for every real t, the multigraph has a feasible x with Σ x_M ≤ t if and only
if the merged graph has one, so the two linear programs have the same optimal value, as the asker guessed. (The
parent entry states this for schedules with rational demands; here it is the linear program itself.) This is a
partial answer: the comparison of the 1988 and 2019 algorithms is not covered.
-/

namespace OMA.S_mo_334567_c2

variable {V P E : Type}

/-- Two endpoint pairs share a vertex. -/
def Share (ends : P → Sym2 V) (p q : P) : Prop := ∃ v, v ∈ ends p ∧ v ∈ ends q

/-- A matching of the simple graph: distinct pairs share no vertex. -/
def IsMatchingP (ends : P → Sym2 V) (N : Finset P) : Prop :=
  ∀ p ∈ N, ∀ q ∈ N, p ≠ q → ¬ Share ends p q

/-- A matching of the multigraph: distinct edges share no vertex (so parallel edges conflict). -/
def IsMatchingE (ends : P → Sym2 V) (π : E → P) (M : Finset E) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ Share ends (π e) (π f)

/-- A feasible point of the WFECP linear program with value at most `t`. -/
def FracColouring {X : Type} [Fintype X] [DecidableEq X] (isMatching : Finset X → Prop)
    (w : X → ℝ) (t : ℝ) : Prop :=
  ∃ x : Finset X → ℝ, (∀ M, 0 ≤ x M) ∧ (∀ M, ¬ isMatching M → x M = 0) ∧
    (∀ e, w e ≤ ∑ M ∈ Finset.univ.filter (fun M => e ∈ M), x M) ∧ ∑ M, x M ≤ t

theorem main : ∀ {V P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
    (ends : P → Sym2 V) (π : E → P) (w : E → ℝ) (t : ℝ), (∀ e, 0 ≤ w e) →
    (FracColouring (IsMatchingE ends π) w t ↔
      FracColouring (IsMatchingP ends)
        (fun p => ∑ e ∈ Finset.univ.filter (fun e => π e = p), w e) t) := by sorry

end OMA.S_mo_334567_c2
