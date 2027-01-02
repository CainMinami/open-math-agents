-- corrects: mo-268468
import Mathlib

/-!
The class of all iterated antiderivatives of rational functions, https://mathoverflow.net/questions/268468
Credit: @Harry-Jing

What the source asks: a function `f` has the property of the question when, for some non-negative integer `n`, the
`n`-th derivative of `f` is a rational function. The question asks for a name for this property and for references
about the class of all such functions.

What this edition states (a partial answer, not the whole question): the complete description of that class which
Qiaochu Yuan gives in the comments under the question, working over the complex numbers: the class has a basis
consisting of the functions `z ^ n`, `1 / (z - r) ^ (n + 1)` and `(z - r) ^ n * log (z - r)`, and no other functions
are necessary. Both halves of the word basis are stated: these functions are linearly independent, and a function
has an `n`-th derivative that is rational, for some `n`, if and only if it is a finite linear combination of them.

What the earlier statement got wrong: it only stated that one example from the comments, `log x / x`, is not in the
class, and said nothing about the class itself.

Not covered: the name of the property and the literature references (these are not mathematical statements), the two
examples `log x / x` and `x / log x` of the comments, and the real-variable form of the description, in which
complex poles also produce arctangents.

Conventions. Logarithms need a domain on which they are single valued, so the functions live on an arbitrary simply
connected open set `U` of the complex plane (for example a disc, a half plane, a slit plane, or the whole plane),
and the points `r` run over the complement of `U`. The functions are holomorphic on `U`, so a rational function is
a quotient `P / Q` of complex polynomials with `Q` without zeros on `U`. The symbol `log (z - r)` stands for any
branch on `U` of the logarithm of `z - r`: the first half of the statement says that such a branch exists for every
`r` outside `U`, and the second half holds for every choice of the branches. Exponents start at `n = 0`.
-/

namespace OMA.S_mo_268468_c2

/-- The property of the question, for a function `g` on the open set `U` of the complex plane: `g` is (the
restriction to `U` of) a function `f` that is complex differentiable on `U` and whose `n`-th derivative, for some
natural number `n`, is a rational function `P / Q` on `U`, the polynomial `Q` having no zero in `U`. -/
def IsIteratedAntiderivative (U : Set ℂ) (g : U → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, (∀ z : U, f z = g z) ∧ DifferentiableOn ℂ f U ∧
    ∃ (n : ℕ) (P Q : Polynomial ℂ), (∀ z ∈ U, Q.eval z ≠ 0) ∧
      ∀ z ∈ U, iteratedDeriv n f z = P.eval z / Q.eval z

/-- `l` is a branch on `U` of the logarithm of `z - r`: a continuous function on `U` with `exp (l z) = z - r`. -/
def IsLogBranch (U : Set ℂ) (r : ℂ) (l : ℂ → ℂ) : Prop :=
  ContinuousOn l U ∧ ∀ z ∈ U, Complex.exp (l z) = z - r

/-- Labels of the basis functions: the powers, the polar parts and the logarithmic functions. The points `r` are
the points outside `U`. -/
inductive Index (U : Set ℂ) : Type
  | pow (n : ℕ) : Index U
  | pole (r : {r : ℂ // r ∉ U}) (n : ℕ) : Index U
  | log (r : {r : ℂ // r ∉ U}) (n : ℕ) : Index U

/-- The basis functions on `U`, for a given choice `L r` of a branch of the logarithm of `z - r` for every `r`
outside `U`: `z ^ n`, `1 / (z - r) ^ (n + 1)` and `(z - r) ^ n * log (z - r)`. -/
noncomputable def basisFun (U : Set ℂ) (L : {r : ℂ // r ∉ U} → ℂ → ℂ) : Index U → (U → ℂ)
  | .pow n => fun z => (z : ℂ) ^ n
  | .pole r n => fun z => 1 / ((z : ℂ) - r) ^ (n + 1)
  | .log r n => fun z => ((z : ℂ) - r) ^ n * L r z

/-- On a simply connected open set `U`, a branch of `log (z - r)` exists for every `r` outside `U`, and for every
choice of such branches the functions `z ^ n`, `1 / (z - r) ^ (n + 1)`, `(z - r) ^ n * log (z - r)` are linearly
independent and their finite linear combinations are exactly the functions on `U` some iterated derivative of which
is a rational function. -/
theorem main : ∀ U : Set ℂ, IsOpen U → IsSimplyConnected U →
    (∀ r : {r : ℂ // r ∉ U}, ∃ l : ℂ → ℂ, IsLogBranch U r l) ∧
    ∀ L : {r : ℂ // r ∉ U} → ℂ → ℂ, (∀ r : {r : ℂ // r ∉ U}, IsLogBranch U r (L r)) →
      LinearIndependent ℂ (basisFun U L) ∧
      ∀ g : U → ℂ, IsIteratedAntiderivative U g ↔
        g ∈ Submodule.span ℂ (Set.range (basisFun U L)) := by sorry

end OMA.S_mo_268468_c2
