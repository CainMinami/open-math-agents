-- corrects: mo-232293
import Mathlib

/-!
MathOverflow 232293. We answer both existence questions by vanishing, even
without a unit. The exponent in Nil is n+1, so no zeroth power is needed.
NK is the presentation of the Grothendieck group by nilpotent matrices,
identifying stable exchange classes and turning block sum into addition.
-/
namespace OMA.S_mo_232293_c2

def Nil {B : Type} [Mul B] [Zero B] (a : B) : Prop :=
  ∃ n : ℕ, (a * ·)^[n] a = 0

def Chain {B : Type} [Mul B] : B → B → Prop :=
  Relation.EqvGen (fun a b => ∃ x y : B, a = x * y ∧ b = y * x)

variable (A : Type) [NonUnitalCStarAlgebra A]

abbrev Mat (n : ℕ) := CStarMatrix (Fin n) (Fin n) A

structure Rep where
  size : ℕ
  pos : 0 < size
  mat : Mat A size
  nil : Nil mat

variable {A}

def pad (k : ℕ) (a : Rep A) : Mat A k :=
  CStarMatrix.ofMatrix (Matrix.of fun i j =>
    if hi : i.val < a.size then
      if hj : j.val < a.size then a.mat ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0)

def Stable (a b : Rep A) : Prop :=
  ∃ k, a.size ≤ k ∧ b.size ≤ k ∧ Chain (pad k a) (pad k b)

def block (a b : Rep A) : Mat A (a.size + b.size) :=
  CStarMatrix.ofMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm a.mat) 0 0
      (CStarMatrix.ofMatrix.symm b.mat)))

open FreeAbelianGroup

inductive Rel : FreeAbelianGroup (Rep A) → Prop
  | zero (a : Rep A) (h : a.mat = 0) : Rel (of a)
  | stable (a b : Rep A) (h : Stable a b) : Rel (of a - of b)
  | sum (a b : Rep A) (h : Nil (block a b)) :
      Rel (of (⟨_, by have := a.pos; omega, block a b, h⟩ : Rep A) - (of a + of b))

abbrev NK (A : Type) [NonUnitalCStarAlgebra A] :=
  FreeAbelianGroup (Rep A) ⧸ AddSubgroup.closure {r | Rel (A := A) r}

theorem main :
    (∀ (B : Type) [NonUnitalCStarAlgebra B], Subsingleton (NK B)) ∧
    ¬ (∃ (B : Type) (_inst : NonUnitalCommCStarAlgebra B), Nontrivial (NK B)) := by sorry

end OMA.S_mo_232293_c2
