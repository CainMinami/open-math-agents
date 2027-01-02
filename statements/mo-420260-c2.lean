-- corrects: mo-420260
import Mathlib

/-!
# Existence of saddle points under a C⁰-perturbation of a continuous function
Source: https://mathoverflow.net/questions/420260, asked by W.J.

Let `f : ℝ → ℝ` be continuous with a strict maximum point `a` and a strict minimum point `b`, let
`g(x, y) = f(x) + f(y)`, and let `h_ε` be continuous functions on `ℝ²` with `h_ε → 0` uniformly as
`ε → 0`. Then `(a, b)` is a saddle point of `g`. The question: for every small `ε`, does `g + h_ε`
have a saddle point `(x_ε, y_ε)` with `x_ε → a` and `y_ε → b`? And if not, can some condition be
added to make this true?
In the comments (answering Iosif Pinelis) the asker fixes the meaning of the words: a strict
maximum point is the unique maximum point in some neighbourhood (so strict *local* extrema), a
saddle point is a critical point that is neither a maximum nor a minimum point, and the asker's
real interest is whether a perturbation still has a critical point near a critical point of `f`.

The earlier statement mo-420260 defined "saddle" through the Fréchet derivative but let `f` and
`h_ε` be merely continuous, so that `(a, b)` need not even be a saddle point of `g`.

How `main` matches the question. We use the asker's definitions from the comments:
`IsStrictMaxPoint`, `IsStrictMinPoint`, `IsSaddlePoint` (a critical point, in the classical sense
`HasFDerivAt F 0 p`, that is neither a local maximum nor a local minimum point). The family is
indexed by `ε > 0`, `ε → 0⁺`, and "for every small `ε` there is `(x_ε, y_ε)` with `(x_ε, y_ε) → (a, b)`"
is `HasConvergingPoints`.
* Conjunct 1 is the negation of the question as asked. In `Setting` every function is `C^∞`, so
  "critical point" has its usual meaning, and `(a, b)` is a saddle point of `g` (this holds
  automatically and is stated for emphasis). Restricting the quantifier to smooth data only makes
  the negation stronger: a counterexample with smooth data is a counterexample for continuous data.
* Conjunct 2 is the negation of the asker's real interest: not even a critical point of `g + h_ε`
  need exist near `(a, b)`. So the negative answer does not rest on a degenerate reading of
  "saddle" (such as a flat piece that is at once a local maximum and a local minimum).
* Conjunct 3 answers "can we add some condition": yes. If `f` is `C²` with `f''(a) < 0 < f''(b)`,
  and besides `h_ε → 0` uniformly the functions `h_ε` are `C²` with `∂²h_ε/∂x² → 0` and
  `∂²h_ε/∂y² → 0` uniformly, then the saddle points exist and converge to `(a, b)`.
  (This is one natural sufficient condition; the question does not ask for a characterization.)
Prior work: the question has no answer on MathOverflow. The definitions are the asker's, from the
comments (exchange with Iosif Pinelis). A remark of P.-D. Thizy and J. Vétois (arXiv:1603.06479,
Appendix A) says in general terms, without an example, that under `C⁰`-convergence critical points
need not converge to a non-degenerate saddle point, while under `C¹`-convergence they do by degree
theory. Conjunct 3 uses Sion's minimax theorem (M. Sion, Pacific J. Math. 8 (1958); in Mathlib as
`Sion.exists_isSaddlePointOn`).
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_420260_c2

open Filter Topology
open scoped ContDiff

/-- `a` is a strict maximum point of `f` in the asker's sense: `a` is the unique maximum point of
`f` in some neighbourhood of `a`. -/
def IsStrictMaxPoint (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ U ∈ 𝓝 a, ∀ x ∈ U, x ≠ a → f x < f a

/-- `b` is a strict minimum point of `f`: `b` is the unique minimum point of `f` in some
neighbourhood of `b`. -/
def IsStrictMinPoint (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ U ∈ 𝓝 b, ∀ x ∈ U, x ≠ b → f b < f x

/-- `p` is a critical point of `F : ℝ² → ℝ`: `F` is differentiable at `p` with derivative `0`. -/
def IsCriticalPoint (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  HasFDerivAt F (0 : ℝ × ℝ →L[ℝ] ℝ) p

/-- `p` is a saddle point of `F` in the asker's sense: a critical point of `F` that is neither a
(local) maximum point nor a (local) minimum point. -/
def IsSaddlePoint (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  IsCriticalPoint F p ∧ ¬ IsLocalMax F p ∧ ¬ IsLocalMin F p

/-- `g(x, y) = f(x) + f(y)`. -/
def g (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f p.1 + f p.2

/-- The perturbed function `g + h_ε`. -/
def perturbed (f : ℝ → ℝ) (h : ℝ → ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ := g f p + h ε p

/-- For every sufficiently small `ε > 0` the function `g + h_ε` has a point `(x_ε, y_ε)` with
property `P`, and these points can be chosen so that `(x_ε, y_ε) → (a, b)` as `ε → 0⁺`. -/
def HasConvergingPoints (P : (ℝ × ℝ → ℝ) → ℝ × ℝ → Prop) (f : ℝ → ℝ) (a b : ℝ)
    (h : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∃ ε₀ > 0, ∃ p : ℝ → ℝ × ℝ,
    (∀ ε, 0 < ε → ε < ε₀ → P (perturbed f h ε) (p ε)) ∧ Tendsto p (𝓝[>] 0) (𝓝 (a, b))

/-- The data of the question, all of class `C^∞`: `a` is a strict maximum point and `b` a strict
minimum point of `f`, `(a, b)` is a saddle point of `g` (automatic, stated for emphasis), and
`h_ε → 0` uniformly on `ℝ²` as `ε → 0⁺`. -/
def Setting (f : ℝ → ℝ) (a b : ℝ) (h : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ IsStrictMaxPoint f a ∧ IsStrictMinPoint f b ∧ IsSaddlePoint (g f) (a, b) ∧
    (∀ ε, 0 < ε → ContDiff ℝ ∞ (h ε)) ∧ TendstoUniformly h (fun _ => 0) (𝓝[>] 0)

/-- The second partial derivative `∂²k/∂x²` at `p`. -/
noncomputable def d2x (k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv^[2] (fun x => k (x, p.2)) p.1

/-- The second partial derivative `∂²k/∂y²` at `p`. -/
noncomputable def d2y (k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv^[2] (fun y => k (p.1, y)) p.2

/-- (1) No: there are smooth `f`, `a`, `b`, `h_ε` as in the question for which `g + h_ε` has no
saddle points converging to `(a, b)`. (2) Not even critical points of `g + h_ε` need converge to
`(a, b)`. (3) Yes, under an added condition: if `f` is `C²` with `f''(a) < 0 < f''(b)`, and the
`h_ε` are `C²` with `h_ε → 0`, `∂²h_ε/∂x² → 0` and `∂²h_ε/∂y² → 0` uniformly on `ℝ²`, then for every
small `ε > 0` the function `g + h_ε` has a saddle point `(x_ε, y_ε)`, and `(x_ε, y_ε) → (a, b)`. -/
theorem main :
    ¬ (∀ (f : ℝ → ℝ) (a b : ℝ) (h : ℝ → ℝ × ℝ → ℝ),
        Setting f a b h → HasConvergingPoints IsSaddlePoint f a b h) ∧
    ¬ (∀ (f : ℝ → ℝ) (a b : ℝ) (h : ℝ → ℝ × ℝ → ℝ),
        Setting f a b h → HasConvergingPoints IsCriticalPoint f a b h) ∧
    (∀ (f : ℝ → ℝ) (a b : ℝ) (h : ℝ → ℝ × ℝ → ℝ),
      ContDiff ℝ 2 f → IsStrictMaxPoint f a → IsStrictMinPoint f b →
      deriv^[2] f a < 0 → 0 < deriv^[2] f b →
      (∀ ε, 0 < ε → ContDiff ℝ 2 (h ε)) →
      TendstoUniformly h (fun _ => 0) (𝓝[>] 0) →
      TendstoUniformly (fun ε => d2x (h ε)) (fun _ => 0) (𝓝[>] 0) →
      TendstoUniformly (fun ε => d2y (h ε)) (fun _ => 0) (𝓝[>] 0) →
      HasConvergingPoints IsSaddlePoint f a b h) := by
  sorry

end OMA.S_mo_420260_c2
