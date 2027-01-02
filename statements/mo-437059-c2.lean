-- corrects: mo-437059
import Mathlib

/-!
Summing over roots of a simple Lie algebra and Deligne series, https://mathoverflow.net/questions/437059
Credit: @Harry-Jing

What the source asks (Lelouch, MathOverflow 437059): for a complex simple Lie algebra with the inner product of weights
`(λ, μ)` normalised by the Killing form divided by `2 h^∨`, which Lie algebras admit a real number `N` with
`N (λ, λ)^2 = ∑_α (α, λ)^4` for all weights `λ` (`α` runs over all roots)? The author finds that the Deligne series
`A₁, A₂, G₂, D₄, F₄, E₆, E₇, E₈` works with `N = h^∨ + 6`, and asks whether there are more, or how to prove that these
are the only possibilities.

What this edition states: the question itself, with its answer, for every finite-dimensional complex simple Lie algebra
`L`, every Cartan subalgebra `H` and every base `b` of the root system of `(L, H)`. A real number `N` satisfies the
identity for all weights if and only if the Cartan matrix of `L` is, up to the numbering of the simple roots, the one
of `A₁, A₂, G₂, D₄, F₄, E₆, E₇` or `E₈`, and `N = h^∨ + 6`. So the Deligne series is the complete list. The second half
says that in these cases the number `h^∨` by which the form is normalised is `2, 3, 4, 6, 9, 12, 18, 30`.

Whose result: that the identity holds was found by testing in the question; for the exceptional types it is the known
quartic trace identity of the adjoint representation (S. Okubo, Quartic trace identity for exceptional Lie algebras,
J. Math. Phys. 20 (1979) 586). The thread has no answer. The proof sent with this edition, in both directions, is our
own and does not assume the classification of simple Lie algebras.

What was wrong before: the earlier statement only treated coordinate models of the classical families `A, B, C, D`; the
five exceptional types, and the Lie algebras themselves, did not occur in it. Nothing of the question is left out here.

Conventions.
* `L` is any simple Lie algebra over `ℂ` of finite dimension. The instance `LieAlgebra.IsKilling` in the definitions says
  that the Killing form is nondegenerate; Mathlib derives it for every such `L` (Cartan's criterion).
* `killingDual` is the form on the dual of `H` induced by the Killing form `tr (ad x ad y)`. The dual Coxeter number is
  read off from it as in the question: the Killing form is `2 h^∨` times the form for which the long roots have squared
  length `2`, which means that `1 / h^∨` is the largest value of `killingDual α α` over the roots `α`. These values are
  positive rational numbers, so taking real parts loses nothing.
* `weightPairing` is the pairing of the question, `2 h^∨` times `killingDual`. Long roots have squared length `2`.
* A weight is an element of the weight lattice: a linear form on `H` with integral values on all coroots.
* Cartan matrices are those of Mathlib. There `CartanMatrix.A n` is the `n × n` matrix, of rank `n`.
-/

namespace OMA.S_mo_437059_c2

open LieAlgebra LieAlgebra.IsKilling Module

section

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

/-- The bilinear form on the dual of the Cartan subalgebra `H` induced by the Killing form of `L`: the value at
`(x, y)` is the Killing form of the two elements of `H` that represent `x` and `y`. -/
noncomputable def killingDual (x y : Dual ℂ H) : ℂ :=
  killingForm ℂ L ((cartanEquivDual H).symm x : L) ((cartanEquivDual H).symm y : L)

/-- The dual Coxeter number `h^∨`: its inverse is the largest squared length of a root with respect to the form induced
by the Killing form. Equivalently, the Killing form is `2 h^∨` times the form with long roots of squared length `2`. -/
noncomputable def dualCoxeter : ℝ :=
  (⨆ α : H.root, (killingDual H (rootSystem H |>.root α) (rootSystem H |>.root α)).re)⁻¹

/-- The inner product `(x, y)` of the question: the form on the dual of `H` induced by the Killing form divided by
`2 h^∨`. -/
noncomputable def weightPairing (x y : Dual ℂ H) : ℂ :=
  2 * (dualCoxeter H : ℂ) * killingDual H x y

/-- Elements of the weight lattice: linear forms on `H` that take integral values on all coroots. -/
def IsWeight (x : Dual ℂ H) : Prop :=
  ∀ α : H.root, ∃ z : ℤ, x ((rootSystem H).coroot α) = z

/-- The equation of the question for the number `N`: `N (x, x)^2 = ∑_α (α, x)^4` for all weights `x`, where `α` runs
over all roots. -/
def QuarticIdentity (N : ℝ) : Prop :=
  ∀ x : Dual ℂ H, IsWeight H x →
    (N : ℂ) * weightPairing H x x ^ 2 = ∑ α : H.root, weightPairing H ((rootSystem H).root α) x ^ 4

end

/-- The eight types of the Deligne series named in the question. -/
inductive DeligneType
  | A₁ | A₂ | G₂ | D₄ | F₄ | E₆ | E₇ | E₈

/-- The rank. -/
def DeligneType.rank : DeligneType → ℕ
  | A₁ => 1 | A₂ => 2 | G₂ => 2 | D₄ => 4 | F₄ => 4 | E₆ => 6 | E₇ => 7 | E₈ => 8

/-- The Cartan matrix. -/
def DeligneType.cartan : (t : DeligneType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | A₁ => CartanMatrix.A 1
  | A₂ => CartanMatrix.A 2
  | G₂ => CartanMatrix.G₂
  | D₄ => CartanMatrix.D 4
  | F₄ => CartanMatrix.F₄
  | E₆ => CartanMatrix.E₆
  | E₇ => CartanMatrix.E₇
  | E₈ => CartanMatrix.E₈

/-- The table of dual Coxeter numbers. -/
def DeligneType.coxeter : DeligneType → ℕ
  | A₁ => 2 | A₂ => 3 | G₂ => 4 | D₄ => 6 | F₄ => 9 | E₆ => 12 | E₇ => 18 | E₈ => 30

/-- The root system with base `b` has type `t`: after a numbering of the simple roots its Cartan matrix is that of
`t`. -/
def HasType {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {P : RootPairing ι ℂ M N} [P.IsCrystallographic] (b : P.Base) (t : DeligneType) : Prop :=
  ∃ e : Fin t.rank ≃ b.support, ∀ i j, b.cartanMatrix (e i) (e j) = t.cartan i j

theorem main : ∀ (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (b : (rootSystem H).Base),
    (∀ N : ℝ, QuarticIdentity H N ↔ N = dualCoxeter H + 6 ∧ ∃ t : DeligneType, HasType b t) ∧
    (∀ t : DeligneType, HasType b t → dualCoxeter H = t.coxeter) := by sorry

end OMA.S_mo_437059_c2
