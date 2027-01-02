-- corrects: mo-457329
import Mathlib

/-!
The space of analytic associative operations, https://mathoverflow.net/questions/457329
Credit: @pankajarm
Partial answer: let `E` be the set of real analytic associative operations on `ℝ` that have an idempotent
(a point `e` with `e ⋆ e = e`). With the metric of the question (the integral of `|x ⋆₁ y - x ⋆₂ y|` over the
closed unit disc), every operation in `E` can be joined inside `E` by a continuous path to one of the three
operations `x + y`, `x`, `y`. So `E` has at most three path components.
Operations without an idempotent are not treated, and local connectedness, which is the question, stays open here.
-/

namespace OMA.S_mo_457329_c2

/-- The closed unit disc in the plane. -/
def disc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The distance of the question. -/
noncomputable def dist1 (f g : ℝ × ℝ → ℝ) : ℝ := ∫ p in disc, |f p - g p|

/-- Real analytic associative operations on `ℝ`. -/
def A : Set (ℝ × ℝ → ℝ) :=
  {f | AnalyticOnNhd ℝ f Set.univ ∧ ∀ x y z : ℝ, f (f (x, y), z) = f (x, f (y, z))}

/-- The operations in `A` that have an idempotent. -/
def E : Set (ℝ × ℝ → ℝ) := {f | f ∈ A ∧ ∃ e : ℝ, f (e, e) = e}

/-- `f` and `g` are joined by a path in `S`, parametrised by `[0, 1]` and continuous for `dist1`. -/
def JoinedBy (S : Set (ℝ × ℝ → ℝ)) (f g : ℝ × ℝ → ℝ) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ → ℝ, γ 0 = f ∧ γ 1 = g ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ S) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun t => dist1 (γ t) (γ s)) (nhdsWithin s (Set.Icc 0 1)) (nhds 0)

theorem main : ∀ f ∈ E,
    JoinedBy E f (fun p => p.1 + p.2) ∨ JoinedBy E f (fun p => p.1) ∨ JoinedBy E f (fun p => p.2) := by sorry

end OMA.S_mo_457329_c2
