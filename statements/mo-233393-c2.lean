-- corrects: mo-233393
import Mathlib

/-!
MathOverflow 233393. Terms use only the distinguished constant and the bracket.
Compare their freely reduced signed words to describe all identities.
The displayed laws, even with absorption and the outer brackets reversed,
do not suffice. Consequence is expressed by validity in every pointed magma
satisfying these laws. This does not address arbitrary finite bases.
-/
namespace OMA.S_mo_233393_c2

inductive Term where
  | var (i : ℕ)
  | unit
  | br (s t : Term)

def eval {A : Type} (e : A) (f : A → A → A) (ρ : ℕ → A) : Term → A
  | .var i => ρ i
  | .unit => e
  | .br s t => f (eval e f ρ s) (eval e f ρ t)

def bracket {G : Type} [Group G] (x y : G) := x⁻¹ * y⁻¹ * x * y

def valid (s t : Term) : Prop :=
  ∀ (G : Type) [Group G] (ρ : ℕ → G), eval 1 bracket ρ s = eval 1 bracket ρ t

def word (s : Term) : List (ℕ × Bool) :=
  (eval 1 bracket (FreeGroup.of : ℕ → FreeGroup ℕ) s).toWord

def laws {A : Type} (e : A) (f : A → A → A) : Prop :=
  (∀ x, f x x = e ∧ f e x = e ∧ f x e = e) ∧
  (∀ x y, f (f x y) (f y x) = e) ∧
  (∀ x y z, let a := f x y
            let u := f a z
            let v := f z (f y x)
            f u v = f u (f a v) ∧ f v u = f (f a v) u)

theorem main :
    (∀ s t, valid s t ↔ word s = word t) ∧
    (∀ (G : Type) [Group G], laws (1 : G) bracket) ∧
    (∃ s t, valid s t ∧ ∃ (A : Type) (e : A) (f : A → A → A) (ρ : ℕ → A),
      laws e f ∧ eval e f ρ s ≠ eval e f ρ t) := by sorry

end OMA.S_mo_233393_c2
