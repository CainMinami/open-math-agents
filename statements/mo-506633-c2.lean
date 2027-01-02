-- corrects: mo-506633
import Mathlib

/-!
Do algebras of finite global dimension with a simple preserving duality have a positive definite Cartan matrix?,
https://mathoverflow.net/questions/506633
Credit: @pankajarm
`main`: let `A` be a finite dimensional `K`-algebra with a complete system of nonzero orthogonal idempotents `e i`
and Cartan matrix `C i j = dim (e i) A (e j)`, and with a simple preserving duality, given by a `K`-linear
anti-automorphism `τ` of `A` fixing every `e i`. Then `C` is symmetric. If `C` is positive definite and invertible
over `ℤ`, then `det C = 1`. Invertibility over `ℤ` is known, and not proved here, when `A` has finite global dimension,
`K` is a splitting field (for example algebraically closed) and the `e i` are primitive and belong to pairwise
non-isomorphic simple modules; that is the setting meant below. For two idempotents (two simple modules)
the converse holds: `C` is positive definite if and only if `det C = 1`.
This is a partial answer, for dualities of this form: it shows that a positive answer forces the Cartan determinant to be `1`, and that for two
simple modules the question is equivalent to `det C = 1`. Finite global dimension enters only through the hypothesis
that `det C` is a unit, and primitivity of the `e i` is not needed for the proof; whether `det C = 1` always holds, and three or more simple modules, are not covered.
-/

namespace OMA.S_mo_506633_c2

/-- The subspace `e A f` of `A`. -/
def corner (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (e f : A) : Submodule K A :=
  LinearMap.range ((LinearMap.mulLeft K e).comp (LinearMap.mulRight K f))

/-- The Cartan matrix `C i j = dim_K (e i) A (e j)`. -/
noncomputable def cartan (K : Type) {A ι : Type} [Field K] [Ring A] [Algebra K A] (e : ι → A) : Matrix ι ι ℤ :=
  fun i j => (Module.finrank K (corner K (e i) (e j)) : ℤ)

/-- Positive definiteness of an integer matrix, as a real matrix. -/
def IsPosDef {ι : Type} [Fintype ι] (C : Matrix ι ι ℤ) : Prop := (C.map (Int.cast : ℤ → ℝ)).PosDef

/-- A `K`-linear anti-automorphism of `A` fixing each idempotent `e i`. The induced duality of the category of finite
dimensional modules fixes the simple module belonging to each `e i`. -/
structure Duality (K : Type) {A ι : Type} [Field K] [Ring A] [Algebra K A] (e : ι → A) where
  τ : A ≃ₗ[K] A
  map_mul : ∀ a b, τ (a * b) = τ b * τ a
  fixes : ∀ i, τ (e i) = e i

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → A),
        CompleteOrthogonalIdempotents e → (∀ i, e i ≠ 0) → Duality K e →
          (cartan K e).IsSymm ∧
          (IsUnit (cartan K e).det → IsPosDef (cartan K e) → (cartan K e).det = 1)) ∧
      (∀ e : Fin 2 → A, CompleteOrthogonalIdempotents e → (∀ i, e i ≠ 0) → Duality K e →
        IsUnit (cartan K e).det → (IsPosDef (cartan K e) ↔ (cartan K e).det = 1)) := by sorry

end OMA.S_mo_506633_c2
