-- corrects: mo-240052
import Mathlib

/-!
# Weighted Dirichlet eigenfunctions need not span a dense subspace of L²

Source: https://mathoverflow.net/questions/240052 (asked by CooLee on 2016-05-30).
Credit: @pankajarm

## The question, word for word

> Assume $\Omega$ is a bounded domain in $\mathbb R^d$ with sufficiently smooth boundary. Let
> $\{\lambda_n,\varphi_n\}_{n=1}^\infty$ be an orthonormal eigensystem of the Laplacian opertor
> $-\Delta$, that is
> $$-\Delta\varphi_n=\lambda_n\varphi_n,\quad \varphi_n\in H^2(\Omega)\cap H_0^1(\Omega),\quad n=1,2,\dots$$
> Setting $c_n(x)=\int_0^T \psi(x,t)\exp(-\lambda_n(T-t))dt$, where
> $\psi\in C(\overline{\Omega}\times [0,T])$ and $\psi>0$ on $\overline \Omega\times[0,T]$,
> I want to ask whether the span of $\{c_n\varphi_n\}$ is dense in $L^2(\Omega)$, that is
> $$\int_\Omega f(x)c_n(x)\varphi_n(x) dx=0,\quad \forall n=1,2,\dots$$
> implies $f\equiv0$ in $\Omega$.

## The answer, and what is stated

The answer is no. `main` gives a counterexample in dimension `d = 1`, on the bounded domain
`Ω = (0, π)`. There are `T > 0`, a function `ψ` that is continuous and strictly positive on
`[0, π] × [0, T]`, and a smooth `f` in `L²(0, π)` that is not almost everywhere zero, such that

1. `∫_Ω f(x) c_λ(x) φ(x) dx = 0` for EVERY Dirichlet eigenpair `(λ, φ)` of `-d²/dx²` on `(0, π)`,
   where `c_λ(x) = ∫_0^T ψ(x,t) exp(-λ(T-t)) dt` is `coeff ψ T λ x`;
2. for EVERY orthonormal Dirichlet eigensystem `(λ_n, φ_n)` the functions `c_n φ_n` are in `L²(0, π)`
   and the linear span of their classes is not dense in `L²(0, π)`;
3. `λ_n = (n+1)²`, `φ_n(x) = √(2/π) sin((n+1)x)`, `n = 0, 1, 2, ...`, is such an orthonormal
   eigensystem, so clause 2 is not empty.

Scope and conventions.

* The question is a claim about all bounded smooth domains in all dimensions, so one domain
  refutes it. The example is one-dimensional. Nothing is stated here for `d ≥ 2`, nor for which
  `ψ` the span is dense.
* An interval has a two-point boundary, which meets every smoothness requirement.
* In dimension one a function of `H²(0, π) ∩ H¹₀(0, π)` with `-φ'' = λ φ` is, after the usual choice
  of representative, twice differentiable inside, with `φ` and `φ'` continuous on `[0, π]`, and
  vanishes at `0` and `π`. `IsDirichletEigenpair` is this classical form. That passage from the
  Sobolev form to the classical one is standard and is not proved in Lean.
* Completeness of an eigensystem is not part of `IsOrthonormalEigensystem`. This makes clause 2
  stronger, since it holds for every orthonormal eigensystem, the complete ones included. That the
  sine system of clause 3 is complete is classical and is not proved here. Clause 1 does not depend
  on it, because it covers all eigenpairs.
* The index `n` starts at `0` instead of `1`. Functions are real valued.

## How it is settled

Let `T = 2` and `f(x) = sin 3x - 2 sin x = sin x (4 cos² x - 3)`. The proof uses an explicit function
`u(x,t) = Σ_j a_j(t) sin(jx)`, `j = 1, 3, 5, 7, 9, 11, 13`, where the `a_j` are polynomials of
degree at most 7 with integer coefficients and `a_j(0) = a_j(2) = 0`. They are chosen so that
`2 (u_t - u_xx) = f(x) ψ(x,t)` with `ψ > 0`. Integration by parts in `x` and `t` against
`exp(-λ(2-t)) φ(x)` then gives zero for every eigenpair, as `u` vanishes on the whole boundary of the
rectangle. Here `ψ` is a polynomial in `cos² x` and `t`,
`ψ = Σ_k t^k (2-t)^(7-k) r_k(4 cos² x - 3)` for `k = 0, ..., 7`, and each `r_k` has an exact
sum-of-squares type certificate of positivity on `[-3, 1]`. The coefficients were found by
linear programming and lattice rounding; the Lean proof checks them exactly and uses no numerics.

## Earlier work

* The parent `statements/mo-240052.lean` (formalization submitted by Genbox) takes `ψ = ψ(t)`
  independent of `x`. Then each `c_n` is a positive constant, and it states that
  multiplying a Hilbert basis by positive constants keeps the property that only `0` is orthogonal to
  all its members. The dependence of `ψ` on `x`, which is the whole question, is absent, and so are
  the domain and the Laplacian. Its docstring says so.
* Review issue 190051 by CydeWeys reports this defect. It was confirmed by jswiergo (2026-12-04),
  sassmama27 (2026-12-08), who also checked on paper that the time-only case holds, and nlhoahiep
  (2026-12-23).
* On the question page Bunyamin Sari remarked that one may "just take non-zero constants", which is
  the time-only case, and pointed to the Boas-Pollard theorem. Robert Israel
  remarked that the condition describes density of the span and not a Schauder basis. The question has
  no answer there.
* PythonProgrammer77's upstream issue 387823 says that it proves density when `ψ` is assumed monotone
  in time. That is a positive result under an extra hypothesis, and it is not used here. We have not
  read that proof.
* We know of no earlier counterexample for the question as asked. The counterexample and the Lean
  proof here were made with Claude.
-/

open MeasureTheory Set

namespace OMA.S_mo_240052_c2

/-- The coefficient `c(x) = ∫_0^T ψ(x,t) exp(-λ (T - t)) dt` of the question. -/
noncomputable def coeff (ψ : ℝ → ℝ → ℝ) (T lam x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ψ x t * Real.exp (-lam * (T - t))

/-- `φ` solves `-φ'' = λ φ` on `(0, π)` with `φ(0) = φ(π) = 0`. Here `dφ` is the derivative of `φ`,
and both are continuous up to the boundary. -/
def IsDirichletEigenpair (lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ φ Real.pi = 0 ∧ ContinuousOn φ (Icc 0 Real.pi) ∧
    ∃ dφ : ℝ → ℝ, ContinuousOn dφ (Icc 0 Real.pi) ∧
      (∀ x ∈ Ioo 0 Real.pi, HasDerivAt φ (dφ x) x) ∧
      (∀ x ∈ Ioo 0 Real.pi, HasDerivAt dφ (-(lam * φ x)) x)

/-- A sequence of Dirichlet eigenpairs on `(0, π)` whose eigenfunctions are orthonormal
in `L²(0, π)`. -/
def IsOrthonormalEigensystem (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, IsDirichletEigenpair (lam n) (φ n)) ∧
    ∀ m n, ∫ x in Ioo 0 Real.pi, φ m x * φ n x = if m = n then 1 else 0

/-- The span of the functions `c_n φ_n` need not be dense in `L²`, for a positive continuous `ψ`. -/
theorem main :
    ∃ T : ℝ, 0 < T ∧ ∃ ψ : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => ψ p.1 p.2) (Icc 0 Real.pi ×ˢ Icc 0 T) ∧
      (∀ x ∈ Icc 0 Real.pi, ∀ t ∈ Icc 0 T, 0 < ψ x t) ∧
      (∃ f : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧
        MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) ∧
        ¬ (f =ᵐ[volume.restrict (Ioo 0 Real.pi)] 0) ∧
        ∀ (lam : ℝ) (φ : ℝ → ℝ), IsDirichletEigenpair lam φ →
          ∫ x in Ioo 0 Real.pi, f x * coeff ψ T lam x * φ x = 0) ∧
      (∀ (lam : ℕ → ℝ) (φ : ℕ → ℝ → ℝ), IsOrthonormalEigensystem lam φ →
        ∃ G : ℕ → Lp ℝ 2 (volume.restrict (Ioo 0 Real.pi)),
          (∀ n, G n =ᵐ[volume.restrict (Ioo 0 Real.pi)] fun x => coeff ψ T (lam n) x * φ n x) ∧
          ¬ Dense (Submodule.span ℝ (range G) :
            Set (Lp ℝ 2 (volume.restrict (Ioo 0 Real.pi))))) ∧
      IsOrthonormalEigensystem (fun n => ((n : ℝ) + 1) ^ 2)
        (fun n x => Real.sqrt (2 / Real.pi) * Real.sin (((n : ℝ) + 1) * x)) := by
  sorry

end OMA.S_mo_240052_c2
