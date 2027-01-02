-- corrects: mo-207209
import Mathlib

/-!
# Perturb a given smooth function to a Morse function relative to fixed level sets, which are already fine

Source: https://mathoverflow.net/questions/207209 (asked by Francis on 2015-05-21, last edited
2017-04-13; one answer, by Anton Petrunin).
Credit: @pankajarm

## The question, word for word

(Left out here is only its first line, which links an unanswered copy on math.stackexchange.)

> Let $M$ be a manifold (not necessarily compact) , for the sake of clearness embedded in $\mathbb{R^n}$ and $f\colon M\rightarrow \mathbb{R}$ a smooth function.
>
> The theorem of Sard gives us that $$f+\langle\ \cdot\ ,a\rangle \colon M\rightarrow \mathbb{R}, \ x\mapsto f(x)+a_1x_1+...+a_nx_n$$ is a Morse function for almost all $a\in\mathbb{R}^n$.
>
> Now suppose I have a finite set of regular values $c_1,...,c_n$ of $f$, so $f^{-1}(c_1),...,f^{-1}(c_n)$ do not contain critical points. Can I deform $f$ slightly to $\tilde f$, such that it becomes a Morse function, but the level sets of $c_1,..,c_n$ remain unchanged, i.e. $f^{-1}(c_i)=\tilde f^{-1}(c_i)$?
>
> This is somehow a relative version of the density of Morse functions in the space of smooth functions.

## What is stated

The answer is yes. Let `M` be a Hausdorff, second countable smooth manifold of dimension `k`,
without boundary and not assumed compact, with a smooth map `ι : M → ℝ^n` whose differential is
injective at every point. Let `f` be smooth and let `s` be a finite set of regular values of `f`.
Then there is a map `F : ℝ → M → ℝ`, smooth jointly in `(t, x)`, with `F 0 = f`, such that

1. `F 1` is a Morse function;
2. `F t ⁻¹' {c} = f ⁻¹' {c}` for every `c` in `s` and every `t` in `[0, 1]`;
3. there is one open set `U` containing all the level sets `f ⁻¹' {c}`, `c` in `s`, on which
   `F t = f` for every `t`. So the values in `s` are also regular values of every `F t` with `t`
   in `[0, 1]`;
4. `F t` is as close to `f` as prescribed, for every `t` in `[0, 1]`, in the sense explained next.

### The meaning of deforming slightly

*Deform* means the smooth homotopy `F` from `f` to `F 1`; the level sets are kept all along it.
*Slightly* means that both of the following can be prescribed in advance.

- A continuous function `ε : M → ℝ` with positive values, and then `|F t x - f x| ≤ ε x` for all
  `x`. On a noncompact manifold `ε` may tend to zero at infinity as fast as one likes.
- A basic neighbourhood of `f` in the strong (Whitney) smooth topology, as `IsWhitneyClose` says:
  a locally finite family of compact sets `K i`, each inside the domain of a chart `φ i` of the
  maximal atlas, bounds `δ i > 0` and orders `r i`. Then, in the chart `φ i`, all derivatives of
  `F t - f` of orders `0, ..., r i` have norm at most `δ i` on `K i`. The orders `r i` may be
  unbounded, so this includes the strong `C^r` topology for every finite `r`, and (with one compact
  set) uniform closeness of any finite number of derivatives on compact sets.

### Other conventions

- `IsRegularValue f c` says that no point of `f ⁻¹' {c}` is a critical point, as in the question.
  A value that is not taken is regular. A critical point is a point where the differential is zero.
- `IsMorse g` says that `g` is smooth and that at every critical point the second derivative of `g`,
  read in a chart, is a nondegenerate bilinear form. This is demanded in every chart of the maximal
  atlas around the point. No properness and no distinct critical values are asked, as in the question.
- The asker takes `M` embedded in `ℝ^n`. An embedded submanifold with its inclusion `ι` satisfies the
  hypotheses, and only the injectivity of the differentials is used. The dimensions `k` and `n` are
  arbitrary, and `M` may have countably many components, all of the same dimension `k`.
- The finite set of regular values is a `Finset`; the asker's `c_1, ..., c_n` reuses the letter `n`,
  and here the number of values has nothing to do with the dimension of the ambient space.

### What is not covered

Manifolds with boundary, manifolds whose components have different dimensions, and the asker's
background remark on `f + ⟨·, a⟩` are not stated. It is not claimed that `F t` is Morse for `t`
strictly between `0` and `1`.

## How it is settled

The idea is that of Anton Petrunin's answer: add `⟨(h, h ι), a⟩` for a generic vector `a`, where
`h ≥ 0` is smooth, vanishes near the level sets, and has only regular points of `f` among its zeros.
The answer is a short sketch. It does not say how small `h` has to be for the level sets to stay the
same away from the zeros of `h`, and it does not prove the genericity. In the Lean proof
`h = η θ ∏ (f - c)^2`, where `θ` is zero near the level sets and one near the critical points of `f`,
and `η > 0` is a smooth function, built with a partition of unity, small enough for the closeness
and for `F t - c` to be `f - c` times a positive factor.

Mathlib has Sard's theorem only for maps between spaces of the same dimension
(`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`). This is enough: near a point
where `(h, h ι)` is an immersion, the pairs of a parameter `a` and a critical point of the function
for `a` are parametrized by an open set of the space of parameters, and at a degenerate critical point
the resulting map into the space of parameters has a singular differential.

## Earlier work

- Francis asked the question on 2015-05-21. Anton Petrunin gave the answer yes, with the
  perturbation above, the same day (answer 207213, edited 2015-05-22). The answer to the question
  is Petrunin's; only the Lean proof, with the details named above, is claimed as new here. It was
  written with Claude.
- The parent `statements/mo-207209.lean` (submitted by Genbox) has no manifold, no critical point, no Morse function and no
  perturbation. For `f, g : ℝ → ℝ` and one value `c` it states that `c + (f - c) exp g` takes the
  value `c` exactly where `f` does, and that its derivative is not zero at a point where `f = c` and
  the derivative of `f` is not zero.
- The defect was reported in review issue 189897 and confirmed there by jswiergo (2026-12-04) and
  jeremyfo (2026-12-11). Both restate Petrunin's perturbation in their comments.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_207209_c2

/-- `c` is a regular value of `f`, that is, no point of the level set `f ⁻¹' {c}` is a critical
point of `f`. -/
def IsRegularValue {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] (f : M → ℝ) (c : ℝ) : Prop :=
  ∀ x : M, f x = c → mfderiv (𝓡 k) 𝓘(ℝ, ℝ) f x ≠ 0

/-- `f` is a Morse function. It is smooth and, at every critical point `x`, in every chart `φ` of
the maximal atlas around `x`, the second derivative of `f` is nondegenerate: only the vector `v = 0`
is orthogonal to all vectors `w`. -/
def IsMorse {k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] (f : M → ℝ) : Prop :=
  ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ f ∧
    ∀ x : M, mfderiv (𝓡 k) 𝓘(ℝ, ℝ) f x = 0 →
      ∀ φ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M, x ∈ φ.source →
        ∀ v : EuclideanSpace ℝ (Fin k),
          (∀ w : EuclideanSpace ℝ (Fin k),
            fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ x) v w = 0) → v = 0

/-- `g` lies in the basic neighbourhood of `f` in the strong (Whitney) smooth topology given by the
compact sets `K i`, the charts `φ i`, the bounds `δ i` and the orders `r i`. In the chart `φ i`, all
derivatives of `g - f` up to order `r i` have norm at most `δ i` at the points of `K i`. -/
def IsWhitneyClose {k : ℕ} {M : Type} [TopologicalSpace M]
    (K : ℕ → Set M) (φ : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k)))
    (δ : ℕ → ℝ) (r : ℕ → ℕ) (f g : M → ℝ) : Prop :=
  ∀ i : ℕ, ∀ x ∈ K i, ∀ j ≤ r i,
    ‖iteratedFDeriv ℝ j ((fun y => g y - f y) ∘ (φ i).symm) (φ i x)‖ ≤ δ i

theorem main :
    ∀ (k n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [IsManifold (𝓡 k) ∞ M]
      (ι : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι →
      (∀ x : M, Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x)) →
      ∀ f : M → ℝ, ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ f →
      ∀ s : Finset ℝ, (∀ c ∈ s, IsRegularValue (k := k) f c) →
      ∀ ε : M → ℝ, Continuous ε → (∀ x, 0 < ε x) →
      ∀ (K : ℕ → Set M) (φ : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k)))
        (δ : ℕ → ℝ) (r : ℕ → ℕ),
        (∀ i, IsCompact (K i)) → LocallyFinite K →
        (∀ i, φ i ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) → (∀ i, K i ⊆ (φ i).source) →
        (∀ i, 0 < δ i) →
      ∃ F : ℝ → M → ℝ,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2) ∧
        F 0 = f ∧
        IsMorse (k := k) (F 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ s, F t ⁻¹' {c} = f ⁻¹' {c}) ∧
        (∃ U : Set M, IsOpen U ∧ (∀ c ∈ s, f ⁻¹' {c} ⊆ U) ∧ ∀ t : ℝ, ∀ x ∈ U, F t x = f x) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |F t x - f x| ≤ ε x) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, IsWhitneyClose K φ δ r f (F t)) := by
  sorry

end OMA.S_mo_207209_c2
