-- corrects: mo-326864
import Mathlib

/-!
# Existence of a fixed point for this operator
Source: https://mathoverflow.net/questions/326864, asked by Debreu.

The source considers, on a compact set `X`, the operator
`A g (x) = (ξ(x) + (K g (x))^(1/θ))^θ`, where `g` is in `L¹(X)`, or in `C¹(X)` if that is easier,
`K` is a linear operator and `ξ` is positive with values in a compact set. The asker takes as known
that `A` has a fixed point when `ξ` is a constant and `r(K)^(1/θ) < 1`, with `r` the spectral
radius. The question is how to extend this to a function `ξ`. In particular: `ξ` lies between two
constants `C` and `C'`, the operators `A₀` and `A₁` belonging to these constants have fixed points;
does it follow that `A` has a fixed point?

The earlier statement mo-326864 did not require `K` to be positive, so that `K g` could be negative
for `g ≥ 0` and the power `(K g)^(1/θ)` was not a real number.

The answer given by `main`: yes in `L¹(X)`, for every positive `K`, and no in `C¹(X)`.

* Part 1, `L¹`. `X` is any compact space with a finite Borel measure, `K` any positive bounded
  linear operator on `L¹(X)`, `ξ` any measurable function with values in a compact subset of
  `(0, ∞)`.
  (a) is the question just quoted, for every real `θ ≠ 0`: if `A₀` and `A₁` have fixed points, then
  so has `A`.
  (b) is the strongest form of the extension from constants to functions: a fixed point for one
  single constant `C > 0`, no matter which, is already enough, and it is also necessary. So for
  every `K` and `θ` for which the fact known to the asker holds, it holds for all `ξ` as well.
  (c) For `θ > 0` the spectral condition `r(K)^(1/θ) < 1` by itself gives a fixed point for every
  `ξ`; nothing has to be known about constants. For `θ < 0` this needs more about `K`, even when `ξ`
  is constant. For example, if `K f = 2 f` on a part `B` of `X` and `K f = 0` on the rest, both
  of positive measure, then `r(K)^(1/θ) = 2^(1/θ) < 1`, but `K g = 0` outside `B`, where
  `(K g)^(1/θ)` has no meaning. Hence for `θ < 0` the known fact about constants is used as a
  hypothesis, as in (a) and (b).
* Part 2, `C¹`. The same extension fails in `C¹(X)`, already for `X = [0,1]`, `θ = 2` and a smooth
  `ξ`, although `K` is positive and bounded on `C¹([0,1])`, `r(K)^(1/θ) < 1` holds with the
  spectral radius taken on `C¹([0,1])`, `A` maps positive `C¹` functions to positive `C¹` functions,
  and the operator belonging to each constant `C > 0` has a fixed point in `C¹([0,1])`.

Conventions. As in the displayed formulas of the source, `K(g(x))^(1/θ)` is the power of the number
`(K g)(x)`. A fixed point is required to make the formula meaningful in real numbers:
`K g (x) ≥ 0`, and `K g (x) ≠ 0` if `θ < 0`. Since `ξ > 0`, the equation then forces `g > 0`. In
`L¹` this is asked for almost every `x`, in `C¹` for every `x`. "Positive" for `K` means that
`f ≥ 0` implies `K f ≥ 0`; the source does not say it, but its formula and its inequalities between
`A₀`, `A` and `A₁` need it. Positive linear operators on `L¹` are automatically bounded, so the
boundedness of `K` is no restriction. The spectral radius is given by Gelfand's formula.

Prior work. For constant `ξ`: J. Borovička and J. Stachurski, Necessary and sufficient conditions
for existence and uniqueness of recursive utilities, https://arxiv.org/abs/1710.06526.
For a function `ξ`: F. O'Neil, Existence and uniqueness of recursive utility models in L_p,
https://arxiv.org/abs/2005.07067. Equation (3.2.6) there is the operator of the source, with a
continuous function `ξ` whose values lie in a compact set and with an integral operator `K` whose
kernel comes from a continuous, eventually positive transition density. For such `K` and compact
`X`, Theorem 3.2.2 covers `L^p(X)` for every `p ≥ 1`, so also `L¹(X)`: `A` has a fixed point if and
only if `r(K)^(1/θ) < 1`, and the fixed point is then unique and globally attracting. Theorem 3.4.1
covers `L^p(X)` on possibly unbounded state spaces `X`, when `K` is of the same kind, bounded and
eventually compact: a fixed point exists if and only if `r(K)^(1/θ) < 1`. So for these `K` the
extension from constants to functions `ξ` in `L^p` was known.
Also for a function `ξ`: J. Stachurski, O. Wilms and J. Zhang, Unique solutions to power-transformed
affine systems, https://arxiv.org/abs/2212.00275, Theorem 3.1 and Corollary 3.2 (continuous
functions on a compact space, `K` irreducible and eventually compact): a strictly positive fixed
point exists if and only if `r(K)^(1/θ) < 1`, and it is then unique.
What the statement below adds: it is for every positive `K` on `L¹(X)`, without irreducibility,
compactness or a kernel; (a) and (b) pass from constants to functions without any spectral
condition; and it treats `C¹`. It does not claim uniqueness.
Statement and proof: @mjkang-estrella with Claude Opus 5.6.
-/

open MeasureTheory Filter Set

namespace OMA.S_mo_326864_c2

/-- The fixed point equation at one point `x`, with `c = ξ x`, `k = K g x` and `y = g x`:
`k^(1/θ)` is a genuine real power (`k ≥ 0`, and `k ≠ 0` if `θ < 0`), and `y = (c + k^(1/θ))^θ`. -/
def FixedEq (θ c k y : ℝ) : Prop :=
  0 ≤ k ∧ (θ < 0 → k ≠ 0) ∧ y = (c + k ^ (1 / θ)) ^ θ

/-- The spectral radius of a bounded operator, by Gelfand's formula `r(K) = lim ‖Kⁿ‖^(1/n)`.
(The limit always exists; it is written as a `limsup`.) -/
noncomputable def specRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : E →L[ℝ] E) : ℝ :=
  limsup (fun n : ℕ => ‖K ^ n‖ ^ (1 / (n : ℝ))) atTop

/-- `g ∈ L¹(X, μ)` is a fixed point of `A g = (ξ + (K g)^(1/θ))^θ`: the equation holds at almost
every point. -/
def IsFixedL1 {X : Type} [MeasurableSpace X] {μ : Measure X}
    (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) (θ : ℝ) (ξ : X → ℝ) (g : Lp ℝ 1 μ) : Prop :=
  ∀ᵐ x ∂μ, FixedEq θ (ξ x) (K g x) (g x)

/-- The functions in `C¹([0,1])`, each given together with its derivative: the pairs `(f, f')` of
continuous functions on `[0,1]` such that `f'` is the derivative of `f` (one-sided at `0` and at
`1`). The pair is determined by `f`. (`IccExtend` extends `f` to the real line by constants; only its
values on `[0,1]` matter for the derivative within `[0,1]`.) -/
def C1Pairs : Submodule ℝ (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) where
  carrier := {p | ∀ x : Icc (0 : ℝ) 1,
    HasDerivWithinAt (IccExtend (zero_le_one' ℝ) p.1) (p.2 x) (Icc 0 1) x}
  add_mem' := fun hp hq x => (hp x).add (hq x)
  zero_mem' := fun x => hasDerivWithinAt_const (x : ℝ) (Icc 0 1) (0 : ℝ)
  smul_mem' := fun r _ hp x => (hp x).const_mul r

/-- The space `C¹([0,1])`. -/
def C1 : Type := C1Pairs

/-- The norm of `C¹([0,1])` is `max (sup |f|) (sup |f'|)`, the norm induced from the product of two
copies of the space of continuous functions with the supremum norm. -/
noncomputable instance : NormedAddCommGroup C1 := inferInstanceAs (NormedAddCommGroup C1Pairs)

/-- The real vector space structure of `C¹([0,1])` is the pointwise one. -/
noncomputable instance : NormedSpace ℝ C1 := inferInstanceAs (NormedSpace ℝ C1Pairs)

/-- An element of `C¹([0,1])` is used as the function `f` on `[0,1]`. -/
instance : CoeFun C1 fun _ => Icc (0 : ℝ) 1 → ℝ := ⟨fun f => f.1.1⟩

/-- `g ∈ C¹([0,1])` is a fixed point of `A g = (ξ + (K g)^(1/θ))^θ`: the equation holds at every
point. -/
def IsFixedC1 (K : C1 →L[ℝ] C1) (θ : ℝ) (ξ : Icc (0 : ℝ) 1 → ℝ) (g : C1) : Prop :=
  ∀ x, FixedEq θ (ξ x) (K g x) (g x)

/-- Let `A g = (ξ + (K g)^(1/θ))^θ`.

Part 1. Let `X` be a compact space with a finite Borel measure, `K` a positive bounded linear
operator on `L¹(X)` and `ξ` a measurable function with values in a compact subset of `(0, ∞)`. Then:
(a) for `θ ≠ 0` and constants `0 < C ≤ ξ ≤ C'`, if the operators with `ξ` replaced by `C` and by
`C'` have fixed points in `L¹(X)`, then `A` has a fixed point in `L¹(X)`;
(b) for `θ ≠ 0` and any constant `C > 0`, the operator with `ξ` replaced by `C` has a fixed point in
`L¹(X)` if and only if `A` has one;
(c) for `θ > 0`, if `r(K)^(1/θ) < 1` then `A` has a fixed point in `L¹(X)`.

Part 2. The extension from constants to functions fails in `C¹`: there are a positive bounded linear
operator `K` on `C¹([0,1])`, a `θ > 0` and a positive `ξ` in `C¹([0,1])` such that
`r(K)^(1/θ) < 1`, `A` maps positive `C¹` functions to positive `C¹` functions, and for every constant
`C > 0` the operator with `ξ` replaced by `C` has a fixed point in `C¹([0,1])`, but `A` has none. -/
theorem main :
    (∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) [IsFiniteMeasure μ] (K : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ),
        (∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ K f) →
        ∀ ξ : X → ℝ, Measurable ξ → (∃ S : Set ℝ, IsCompact S ∧ S ⊆ Ioi 0 ∧ ∀ x, ξ x ∈ S) →
          (∀ θ : ℝ, θ ≠ 0 → ∀ C C' : ℝ, 0 < C → (∀ x, C ≤ ξ x ∧ ξ x ≤ C') →
            (∃ g₀, IsFixedL1 K θ (fun _ => C) g₀) → (∃ g₁, IsFixedL1 K θ (fun _ => C') g₁) →
              ∃ g, IsFixedL1 K θ ξ g) ∧
          (∀ θ : ℝ, θ ≠ 0 → ∀ C : ℝ, 0 < C →
            ((∃ g₀, IsFixedL1 K θ (fun _ => C) g₀) ↔ ∃ g, IsFixedL1 K θ ξ g)) ∧
          (∀ θ : ℝ, 0 < θ → specRadius K ^ (1 / θ) < 1 → ∃ g, IsFixedL1 K θ ξ g)) ∧
    (∃ (K : C1 →L[ℝ] C1) (θ : ℝ) (ξ : C1),
        (∀ f : C1, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ K f x) ∧
        0 < θ ∧ specRadius K ^ (1 / θ) < 1 ∧
        (∀ x, 0 < ξ x) ∧
        (∀ g : C1, (∀ x, 0 < g x) →
          ∃ h : C1, (∀ x, 0 < h x) ∧ ∀ x, FixedEq θ (ξ x) (K g x) (h x)) ∧
        (∀ C : ℝ, 0 < C → ∃ g, IsFixedC1 K θ (fun _ => C) g) ∧
        ¬ ∃ g, IsFixedC1 K θ ξ g) := by
  sorry

end OMA.S_mo_326864_c2
