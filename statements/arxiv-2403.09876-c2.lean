-- corrects: arxiv-2403.09876
import Mathlib

/-!
# The shape of a vanishing n-loop curve

Source: https://arxiv.org/abs/2403.09876 (version 1), Section 6.3, (6.3.4): for an n-loop solution
of curve shortening flow that shrinks to the origin at the time T, u(t, ξ a(t)) / |u(t, b(t))| →
ξ^(n-1) as t ↗ T. In words: if the bounding box is rescaled to the square [-1, 1]², the curve
converges to the graphs of y = ±x^(n-1) and the vertical sides.

**What was wrong.** The statement was the easy part of Lemma 6.2 of the source, on the zeros of the
heat polynomials at positive times. Curve shortening flow did not appear.

**What changed.** The conjecture (6.3.4) is stated for solutions of curve shortening flow.

Notes.
* The flow is given by a closed curve u ↦ (X t u, Y t u) with period 1, smooth and immersed for 0 <
  t < T, whose normal velocity is its curvature. For a circle with radius r the equation gives r' =
  -1/r, as it must.
* By Section 5.1 of the source, an n-loop curve is the union of two graphs y = ±f(x) on [-a, a],
  where f(±a) = 0, f is odd if n is even and even if n is odd, f has n - 1 simple zeros in (-a, a),
  and f' → -∞ at a.
* By Section 6.1 of the source only solutions with exactly one critical point of f on each loop are
  considered, so f' has n zeros in (-a, a). b(t) is the largest of them. Here f is positive between
  b and a, so no absolute value is needed.
* "Shrinks to the origin" says that the width and the height of the curve go to 0.
* ξ is in the open interval (-1, 1). At ξ = ±1 the quotient is 0 for all t.
* n ≥ 3. The case n = 2 is the symmetric figure-eight, and the source says that it is a theorem.
* The source proves that such vanishing curves exist for n = 3 and n = 4 (Section 5.3). The
  existence for all n is another conjecture (Section 5.2) and is not claimed here.
-/

namespace OMA.S_arxiv_2403_09876_c2

open Filter Topology
open scoped ContDiff

/-- (X, Y) is a smooth closed immersed solution of curve shortening flow for 0 < t < T. -/
def IsFlow (T : ℝ) (X Y : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X p.1 p.2) (Set.Ioo 0 T ×ˢ Set.univ) ∧
  ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y p.1 p.2) (Set.Ioo 0 T ×ˢ Set.univ) ∧
  ∀ t ∈ Set.Ioo 0 T, ∀ u : ℝ,
    X t (u + 1) = X t u ∧ Y t (u + 1) = Y t u ∧
    0 < deriv (X t) u ^ 2 + deriv (Y t) u ^ 2 ∧
    (deriv (X t) u * deriv (fun s => Y s u) t - deriv (Y t) u * deriv (fun s => X s u) t) *
        (deriv (X t) u ^ 2 + deriv (Y t) u ^ 2) =
      deriv (X t) u * deriv (deriv (Y t)) u - deriv (Y t) u * deriv (deriv (X t)) u

/-- The function f on [-a, a] gives an n-loop curve with one critical point on each loop. -/
def IsLoopProfile (n : ℕ) (a : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < a ∧ ContinuousOn f (Set.Icc (-a) a) ∧ ContDiffOn ℝ 1 f (Set.Ioo (-a) a) ∧
  f a = 0 ∧ f (-a) = 0 ∧ (∀ x ∈ Set.Icc (-a) a, f (-x) = (-1) ^ (n - 1) * f x) ∧
  Tendsto (deriv f) (𝓝[<] a) atBot ∧
  Set.ncard {x : ℝ | x ∈ Set.Ioo (-a) a ∧ f x = 0} = n - 1 ∧
  (∀ x ∈ Set.Ioo (-a) a, f x = 0 → deriv f x ≠ 0) ∧
  Set.ncard {x : ℝ | x ∈ Set.Ioo (-a) a ∧ deriv f x = 0} = n

/-- After the rescaling, a vanishing n-loop curve converges to the graphs of ±x^(n-1). -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ T : ℝ, 0 < T →
    ∀ (X Y f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ), IsFlow T X Y →
    (∀ t ∈ Set.Ioo 0 T, IsLoopProfile n (a t) (f t) ∧
      Set.range (fun u => (X t u, Y t u)) =
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (-(a t)) (a t) ∧ (p.2 = f t p.1 ∨ p.2 = -(f t p.1))} ∧
      IsGreatest {x : ℝ | x ∈ Set.Ioo (-(a t)) (a t) ∧ deriv (f t) x = 0} (b t)) →
    Tendsto a (𝓝[<] T) (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x ∈ Set.Icc (-(a t)) (a t), |f t x| < ε) →
    ∀ ξ ∈ Set.Ioo (-1 : ℝ) 1,
      Tendsto (fun t => f t (ξ * a t) / f t (b t)) (𝓝[<] T) (𝓝 (ξ ^ (n - 1))) := by
  sorry

end OMA.S_arxiv_2403_09876_c2
