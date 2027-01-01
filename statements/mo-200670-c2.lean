-- corrects: mo-200670
import Mathlib

/-!
# One sequence of smooth functions, orthogonal and complete in every Sobolev space of [0,1]

Source: https://mathoverflow.net/questions/200670 (asked by user44651 on 2015-03-21; no answer
posted there when we read it on 2026-12-31).
Credit: @pankajarm

## The question, word for word

Title: "Sobolev space for manifold with boundary"

> For an compact manifold $M$ without boundary, we consider the eigenfunctions $(f_1,f_2,\ldots)$ of some elliptic operator (e.g $\Delta$) with eigenvalue $\lambda_{1},\lambda_{2},\ldots$. To define the Sobolev space $L^2_k$ on $M$, we can just define $<f_{i},f_{j}>=0$ for $i\neq j$ and $\langle f_i,f_i \rangle =\lambda_i^k$ and then do completion. In this case, $(f_1,f_2,\ldots)$ are orthogonal in any $L^2_k$ inner product and any function in $L^2_k$ can be approximated by their finite sum.
>
> My question is: For manifold with boundary. Do we have similar constructions? I.e. can we find a set of smooth functions such that (1) They are pependicular under (suitable defined) $L^{2}_{k}$-inner product for all $k\geq 0$. (2) Any function in $L^2_k$ can be approximated (in $L^2_k$ norm) by finite sum of these smooth function.
>
> I am most interested in the easiest case: the manifold is just the closed interval $[0,1]$ so if anyone knows the answer for this special case that would be also great for me.

The text on Left to Solve makes two points explicit. A suitably defined inner product is one that
induces the usual topology of `L²_k(M)`; it may be chosen separately for each `k`, but the
sequence must be the same for all `k`. And `L²_k(M)` is taken up to the boundary, with no boundary
conditions. It also says that the case `[0,1]` alone already answers the main interest.

## What is stated

`main` treats `M = [0,1]` and real valued functions. It has two parts.

1. Yes, for suitable inner products. There is one sequence `u 0, u 1, …` of nonzero classes of
   functions that are smooth on the whole line (so smooth on `[0,1]` up to the ends) such that for
   every `k ≥ 0`
   - every `u i` lies in `L²_k([0,1])`, and some inner product `B` on `L²_k([0,1])`, whose norm is
     equivalent to the standard norm (so it induces the usual topology), makes the `u i` pairwise
     orthogonal;
   - every function in `L²_k([0,1])` is a limit in the standard norm of finite linear combinations
     of the `u i`.
   The sequence is chosen before `k`, so it does not depend on `k`; only `B` does.
2. No, for the standard inner products `∑_{j ≤ k} ∫ f^(j) g^(j)`. No sequence of smooth functions
   is pairwise orthogonal for all of them and complete in every `L²_k([0,1])`. This is an addition
   of ours; it shows that the words "suitable defined" in the question are needed.

Conventions.

- `Sob k` is `L²_k([0,1])`: the classes in `L²([0,1])` with weak derivatives of orders `1` to `k`
  in `L²([0,1])`. Weak derivatives are tested against smooth functions with compact support in the
  open interval, so nothing is imposed at the ends.
- `stdInner k` and `sobNorm k` are the standard inner product and norm. They are written with
  `wD`, the weak derivative, which is unique; its value `0` for functions without one is never
  used for `f` in `Sob k`.
- Equivalence of norms is stated with two positive constants, which may depend on `k`.

Not covered: compact manifolds with boundary other than `[0,1]`, and complex valued functions in
part 2. (For part 1 a real sequence as above also serves complex valued functions, by splitting
into real and imaginary parts; this is a remark and is not formalized.)

## How it is settled

Write `E` for the smooth functions on `[0,1]` with all the standard Sobolev norms, and `S` for the
rapidly decreasing sequences with the norms `(∑ (1+i)^(2k) c_i²)^(1/2)`. The proof gives a linear
bijection of `E` onto `S` that is bounded in both directions at every level `k`. The `u i` are the
functions that correspond to the unit vectors, and `B` is the weighted inner product of the
coordinates.

- `E` is a complemented part of `S`. A function on `[0,1]` is extended past both ends by a
  reflection series `∑_j a_j f(-4^j x)`, bounded for all `k` at once, and then expanded in the
  functions `cos 2πnx + sin 2πnx`. The coefficients `a_j`, for `j` in `ℤ`, are proportional to
  `(-1)^j 2^(-j(j-1)) / (1 + 4^j)`; the moment conditions follow from the symmetry
  `j ↦ 1 + 2m - j`.
- `S` is a complemented part of `E`. Restrict a periodic function to two periods, and return by
  multiplying with a cut-off and folding.
- A decomposition argument with infinitely many copies of `S` inside `S` then gives the bijection.
- Smooth functions are dense in `L²_k([0,1])` (integrate an approximation of the derivative), so
  the coordinates and both bounds extend from `E` to `L²_k([0,1])`.

For part 2, orthogonality at orders `0`, `1`, `2` and completeness make every `f = u i` satisfy
`∫ f' g' = λ ∫ f g` and `∫ f'' g'' = μ ∫ f g` for all smooth `g`. The first gives `f'' = -λ f` and
`f' = 0` at the ends; the second gives `λ f = 0` at the ends; hence `λ = 0` or `f = 0`. So only
constants remain, and these are not complete.

## Earlier work

- The parent `statements/mo-200670.lean` (by @yhay81) states that trigonometric polynomials are
  dense in `H¹(0,1)`, tested on `C¹` functions. That is the claim of a comment, not the question,
  and it is false, since a limit in `H¹(0,1)` of functions with `P(0) = P(1)` has equal values at
  the ends; the site records a disproof by @yhay81 of 2026-12-12. The community review, issue
  259656 (found by jswiergo, confirmed by Cameron-Lyons and CydeWeys), says that refuting the
  comment does not touch the question, which asks for an existence or a construction.
- Comments on the question page, both of 2015-03-22. Fan Zheng: "For the special case, it is just
  $e^{2\pi inx}$." Deane Yang: "It's best to fix boundary conditions such as Dirichlet or Neumann
  boundary conditions." Neither settles the question as asked.
- The tools are standard. Extension by a reflection series is due to R. T. Seeley (Extension of
  C^∞ functions defined in a half space, Proc. Amer. Math. Soc. 15 (1964)), and the decomposition
  argument goes back to A. Pełczyński. That the space of smooth functions on `[0,1]` is isomorphic
  to the space of rapidly decreasing sequences is classical; here the bounds hold at each level
  `k` without loss. We made no literature search for this form of the result and claim as ours only
  the write-up and the Lean proof, which was written with Claude Code.
-/

namespace OMA.S_mo_200670_c2

open MeasureTheory
open scoped ContDiff

/-- The space `L²([0,1])` of (classes of) real square integrable functions, for Lebesgue
measure on `[0,1]`. -/
abbrev L2I : Type := Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- A test function on the open interval: smooth on the line, with compact support inside
`(0,1)`. -/
def IsTest (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo 0 1

/-- `g` is the weak derivative of `f` on `(0,1)`: `∫ φ' f = - ∫ φ g` for every test function `φ`.
The test functions vanish near `0` and `1`, so this puts no condition on `f` at the ends. -/
def IsWeakDeriv (f g : L2I) : Prop :=
  ∀ φ : ℝ → ℝ, IsTest φ →
    ∫ x in Set.Icc (0 : ℝ) 1, deriv φ x * f x = - ∫ x in Set.Icc (0 : ℝ) 1, φ x * g x

/-- The Sobolev space `L²_k([0,1])`, usually written `H^k(0,1)`: the functions in `L²([0,1])`
that have weak derivatives of orders `1, …, k`, all in `L²([0,1])`. There is no boundary
condition. The list `g` is the list of these derivatives. -/
def Sob (k : ℕ) : Submodule ℝ L2I where
  carrier := {f | ∃ g : ℕ → L2I, g 0 = f ∧ ∀ j < k, IsWeakDeriv (g j) (g (j + 1))}
  zero_mem' := by
    refine ⟨fun _ => 0, rfl, fun j _ φ _ => ?_⟩
    have h : ∀ ψ : ℝ → ℝ,
        ∫ x in Set.Icc (0 : ℝ) 1, ψ x * (0 : L2I) x = 0 := fun ψ => by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))] with x hx
        rw [hx]; simp
    rw [h, h, neg_zero]
  add_mem' := by
    rintro a b ⟨g, rfl, hg⟩ ⟨g', rfl, hg'⟩
    refine ⟨fun j => g j + g' j, rfl, fun j hj φ hφ => ?_⟩
    have h : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ a b : L2I,
        ∫ x in Set.Icc (0 : ℝ) 1, ψ x * (a + b : L2I) x =
          (∫ x in Set.Icc (0 : ℝ) 1, ψ x * a x) + ∫ x in Set.Icc (0 : ℝ) 1, ψ x * b x := by
      intro ψ h1 h2 a b
      have m : MemLp ψ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        h1.memLp_of_hasCompactSupport h2
      refine (integral_congr_ae ?_).trans
        (integral_add (m.integrable_mul (Lp.memLp a)) (m.integrable_mul (Lp.memLp b)))
      filter_upwards [Lp.coeFn_add a b] with x hx
      rw [hx, Pi.add_apply, mul_add]
    have hd : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
    rw [h _ hd hφ.2.1.deriv, h _ hφ.1.continuous hφ.2.1, hg j hj φ hφ, hg' j hj φ hφ, neg_add]
  smul_mem' := by
    rintro c a ⟨g, rfl, hg⟩
    refine ⟨fun j => c • g j, rfl, fun j hj φ hφ => ?_⟩
    have h : ∀ (ψ : ℝ → ℝ) (a : L2I), ∫ x in Set.Icc (0 : ℝ) 1, ψ x * (c • a : L2I) x =
        c * ∫ x in Set.Icc (0 : ℝ) 1, ψ x * a x := by
      intro ψ a
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c a] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]; ring
    rw [h, h, hg j hj φ hφ, mul_neg]

/-- The weak derivative of `f` (it is unique), and `0` when `f` has none in `L²([0,1])`. -/
noncomputable def wD (f : L2I) : L2I := by
  classical exact if h : ∃ g, IsWeakDeriv f g then h.choose else 0

/-- The standard inner product of `L²_k([0,1])`: the sum over `j ≤ k` of `∫ f^(j) g^(j)`. -/
noncomputable def stdInner (k : ℕ) (f g : L2I) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), inner ℝ (wD^[j] f) (wD^[j] g)

/-- The standard norm of `L²_k([0,1])`, which defines its usual topology. -/
noncomputable def sobNorm (k : ℕ) (f : L2I) : ℝ := Real.sqrt (stdInner k f f)

/-- The bilinear form `B` is an inner product on `L²_k([0,1])`: symmetric and positive
definite. -/
def IsInner (k : ℕ) (B : Sob k →ₗ[ℝ] Sob k →ₗ[ℝ] ℝ) : Prop :=
  (∀ f g, B f g = B g f) ∧ ∀ f, f ≠ 0 → 0 < B f f

/-- The norm `√(B f f)` is equivalent to the standard norm of `L²_k([0,1])`. For norms this is
the same as inducing the same topology. -/
def InducesUsualTopology (k : ℕ) (B : Sob k →ₗ[ℝ] Sob k →ₗ[ℝ] ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f : Sob k,
    c * sobNorm k f ≤ Real.sqrt (B f f) ∧ Real.sqrt (B f f) ≤ C * sobNorm k f

/-- Every `u i` is (the class on `[0,1]` of) a function that is smooth on the whole line, so it
is smooth on `[0,1]` up to the boundary. -/
def IsSmoothSeq (u : ℕ → L2I) : Prop :=
  ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ u i =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] φ

/-- For every `k`, every function in `L²_k([0,1])` is a limit, in the standard norm of
`L²_k([0,1])`, of finite linear combinations of the `u i`. -/
def IsComplete (u : ℕ → L2I) : Prop :=
  ∀ k : ℕ, ∀ f ∈ Sob k, ∀ ε > 0, ∃ c : ℕ →₀ ℝ, sobNorm k (f - c.sum fun i a => a • u i) < ε

theorem main :
    (∃ u : ℕ → L2I, IsSmoothSeq u ∧ (∀ i, u i ≠ 0) ∧ IsComplete u ∧
      ∀ k : ℕ, ∃ hu : ∀ i, u i ∈ Sob k, ∃ B : Sob k →ₗ[ℝ] Sob k →ₗ[ℝ] ℝ,
        IsInner k B ∧ InducesUsualTopology k B ∧
        ∀ i j, i ≠ j → B ⟨u i, hu i⟩ ⟨u j, hu j⟩ = 0) ∧
    ¬ ∃ u : ℕ → L2I, IsSmoothSeq u ∧ IsComplete u ∧
      ∀ k : ℕ, ∀ i j, i ≠ j → stdInner k (u i) (u j) = 0 := by
  sorry

end OMA.S_mo_200670_c2
