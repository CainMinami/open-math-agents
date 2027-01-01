-- corrects: mo-203065
import Mathlib

/-!
MathOverflow 203065. Use the purely odd additive complex supergroup Ga^(0|1).
Its points over a supercommutative algebra are the odd elements under addition.
We allow the test algebra to be embedded in an ambient algebra A (take A itself
for the usual functor of points). Its underlying space is even ⊕ odd.
The explicit polynomial matrices on 1|1 have even diagonal and odd off-diagonal.
The last clause detects failure of a lift even on a single test algebra.
-/
namespace OMA.S_mo_203065_c2

structure Grading (A : Type) [Ring A] [Algebra ℂ A] where
  even : Submodule ℂ A
  odd : Submodule ℂ A
  separate : ∀ x, x ∈ even → x ∈ odd → x = 0
  unit_mem : (1 : A) ∈ even
  ee : ∀ x ∈ even, ∀ y ∈ even, x * y ∈ even
  eo : ∀ x ∈ even, ∀ y ∈ odd, x * y ∈ odd
  oo : ∀ x ∈ odd, ∀ y ∈ odd, x * y ∈ even
  commEE : ∀ x ∈ even, ∀ y ∈ even, x * y = y * x
  commEO : ∀ x ∈ even, ∀ y ∈ odd, x * y = y * x
  anti : ∀ x ∈ odd, ∀ y ∈ odd, x * y = -(y * x)
  sq : ∀ x ∈ odd, x * x = 0

variable {A : Type} [Ring A] [Algebra ℂ A]

def evenUnit (G : Grading A) (c : A) : Prop :=
  c ∈ G.even ∧ ∃ d ∈ G.even, c * d = 1 ∧ d * c = 1

def R (x : A) : Matrix (Fin 2) (Fin 2) A := !![1, x; x, 1]

def lifts (G : Grading A) : Prop :=
  ∃ s : G.odd → A, (∀ x, evenUnit G (s x)) ∧
    ∀ x y : G.odd, (s x • R x.val) * (s y • R y.val) =
      s (x + y) • R (x + y).val

theorem main :
    (∀ (B : Type) [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (x : A),
      (R x).map f = R (f x)) ∧
    (∀ (G : Grading A), R (0 : A) = 1 ∧
      (∀ x : G.odd, R x.val * R (-x.val) = 1 ∧ R (-x.val) * R x.val = 1) ∧
      ∀ x y : G.odd, evenUnit G (1 + x.val * y.val) ∧
        R x.val * R y.val = (1 + x.val * y.val) • R (x + y).val) ∧
    (∃ G : Grading (Matrix (Fin 4) (Fin 4) ℂ), ¬ lifts G) := by sorry

end OMA.S_mo_203065_c2
