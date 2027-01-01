-- corrects: mo-426245
import Mathlib

/-!
MathOverflow 426245, with the partiality convention of question 425526.
Assignments use the product topology. Each equation depends on finitely many
coordinates. A term must be defined at every node before its value can be used.
-/
namespace OMA.S_mo_426245_c2
noncomputable section

abbrev Pt := ℝ × ℝ
abbrev Env := ℕ → Pt

def dot (p q : Pt) := p.1 * q.1 + p.2 * q.2
def rot (p : Pt) : Pt := (-p.2, p.1)
def area (a b c : Pt) := dot (rot (a - b)) (b - c)

/-- Intersection of the altitude through c with the altitude through a.
Only used on triangles of nonzero signed double area. -/
def orth (a b c : Pt) : Pt :=
  c + (dot (a - c) (b - c) / area a b c) • rot (a - b)

inductive Term where
  | var : ℕ → Term
  | op : Term → Term → Term → Term

open Term

def val (ρ : Env) : Term → Pt
  | var i => ρ i
  | op x y z => orth (val ρ x) (val ρ y) (val ρ z)

def definedAt (ρ : Env) : Term → Prop
  | var _ => True
  | op x y z => definedAt ρ x ∧ definedAt ρ y ∧ definedAt ρ z ∧
      area (val ρ x) (val ρ y) (val ρ z) ≠ 0

def genericEq (e : Term × Term) : Prop :=
  ∃ U : Set Env, IsOpen U ∧ Dense U ∧
    ∀ ρ ∈ U, definedAt ρ e.1 ∧ definedAt ρ e.2 ∧ val ρ e.1 = val ρ e.2

def subst (σ : ℕ → Term) : Term → Term
  | var i => σ i
  | op x y z => op (subst σ x) (subst σ y) (subst σ z)

inductive Deriv (S : Set (Term × Term)) : Term → Term → Prop where
  | ax {x y} : (x,y) ∈ S → Deriv S x y
  | refl (x) : Deriv S x x
  | symm {x y} : Deriv S x y → Deriv S y x
  | trans {x y z} : Deriv S x y → Deriv S y z → Deriv S x z
  | congr {a b c x y z} : Deriv S a x → Deriv S b y → Deriv S c z →
      Deriv S (op a b c) (op x y z)
  | inst (σ : ℕ → Term) {x y} : Deriv S x y → Deriv S (subst σ x) (subst σ y)

def T := Deriv {e | genericEq e}

theorem main : ∃ B : Set (Term × Term), B.Finite ∧
    ∀ x y, T x y ↔ Deriv B x y := by sorry

end
end OMA.S_mo_426245_c2
