-- corrects: mo-283072
import Mathlib

/-!
# Continuous words from local evolution systems

https://mathoverflow.net/questions/283072

Use systems of states with evolution along a single uninterrupted input.
Evolution respects subdivision. There is no multiplication on the states.
For straight inputs this amounts to an independent nonnegative-time flow
for each velocity in the simplex.

For any state functor U, take endofunctors F with every output obtainable
from one state by a natural operation U → F ⋙ U. Tensor is composition.
The canonical functor to sets takes F to the set of these operations.
The generation condition makes it faithful. Its lax tensor sequences
operations, independently of the particular choice of systems.

The theorem computes the ordinary monoid obtained by applying this functor
to the initial internal monoid. It also witnesses that the tensor unit
is not initial in the underlying category. Both regularities allow corners
at the finitely many subdivision points, as required by concatenation.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Set
open scoped BigOperators NNReal

namespace OMA.S_mo_283072_c2

abbrev Space (X : Type) := X → ℝ

/-- A Moore curve is represented by its constant extension outside its time interval. -/
structure Curve (X : Type) where
  time : ℝ≥0
  path : ℝ → Space X

def Curve.empty (X : Type) : Curve X := ⟨0, 0⟩

noncomputable def Curve.join {X : Type} (p q : Curve X) : Curve X :=
  ⟨p.time + q.time, fun t =>
    if t ≤ (p.time : ℝ) then p.path t else
      p.path p.time + q.path (t - p.time)⟩

def Velocity {X : Type} [Fintype X] (v : Space X) : Prop :=
  (∀ x, 0 ≤ v x) ∧ (∑ x, v x) = 1

/-- Each piece has the stated derivative constraint on its open interior.
In the linear model every closed interval contained in one piece is affine. -/
def RegularWith {X : Type} [Fintype X] (linear : Bool) (p : Curve X)
    (hasVelocity : Space X → ℝ → Prop) : Prop :=
  ∃ cuts : Finset ℝ,
    (∀ t ∈ Set.Ioo 0 (p.time : ℝ), t ∉ cuts →
      ∃ v, Velocity v ∧ hasVelocity v t) ∧
    (linear = true →
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ (p.time : ℝ) →
        (∀ c ∈ cuts, c ∉ Set.Ioo a b) →
        ∃ v : Space X, ∀ t ∈ Set.Icc a b, p.path t = p.path a + (t - a) • v)

def Regular {X : Type} [Fintype X] (linear : Bool) (p : Curve X) : Prop :=
  RegularWith linear p (HasDerivAt p.path)

/-- The source conditions use only values and derivatives on the time interval. -/
def IntervalAdmissible {X : Type} [Fintype X] (linear : Bool) (p : Curve X) : Prop :=
  ContinuousOn p.path (Set.Icc 0 (p.time : ℝ)) ∧ p.path 0 = 0 ∧
    (∀ t ∈ Set.Icc 0 (p.time : ℝ), ∀ x, 0 ≤ p.path t x) ∧
    RegularWith linear p (HasDerivWithinAt p.path · (Set.Icc 0 (p.time : ℝ)))

/-- The paths of the source, parametrized by their durations and extended by
their two endpoint values. The breakpoints are witnesses, not word data. -/
def Admissible {X : Type} [Fintype X] (linear : Bool) (p : Curve X) : Prop :=
  Continuous p.path ∧
    (∀ t ≤ 0, p.path t = 0) ∧
    (∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) ∧
    (∀ t x, 0 ≤ p.path t x) ∧ Regular linear p

abbrev Word (X : Type) [Fintype X] (linear : Bool) :=
  {p : Curve X // Admissible linear p}

/-- One unbroken piece on an interval. Endpoint differentiability is unnecessary. -/
def GoodOn {X : Type} [Fintype X] (linear : Bool) (f : ℝ → Space X) (a b : ℝ) : Prop :=
  (∀ t ∈ Ioo a b, ∃ v, Velocity v ∧ HasDerivAt f v t) ∧
  (linear = true → ∃ v : Space X, ∀ t ∈ Icc a b, f t = f a + (t - a) • v)

/-- The restriction to an interval, with both origins translated to zero. -/
noncomputable def slice {X : Type} (f : ℝ → Space X) (a b : ℝ) (h : a ≤ b) : Curve X :=
  ⟨⟨b - a, sub_nonneg.mpr h⟩, fun t => f (max a (min b (a + t))) - f a⟩

/-- The generators are single pieces, specified by local regularity. -/
def Piece {X : Type} [Fintype X] (linear : Bool) :=
  {p : Curve X // Continuous p.path ∧ (∀ t ≤ 0, p.path t = 0) ∧
    (∀ t ≥ (p.time : ℝ), p.path t = p.path p.time) ∧
    GoodOn linear p.path 0 p.time}

/-- The unit velocity along the coordinate of a letter. -/
noncomputable def axis {X : Type} (x : X) : Space X := by
  classical
  exact fun y => if x = y then 1 else 0

variable (X : Type) [Fintype X] (linear : Bool)

/-- Deterministic systems responding to unbroken inputs. -/
structure Dynamics where
  State : Type
  run : Piece (X := X) linear → State → State
  idle : ∀ p, p.val.time = 0 → ∀ x, run p x = x
  split : ∀ (p l r : Piece (X := X) linear) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ p.val.time),
    l.val = slice p.val.path 0 s hs →
    r.val = slice p.val.path s p.val.time ht →
    ∀ x, run p x = run r (run l x)

instance dynamicsCategory : Category.{0} (Dynamics X linear) where
  Hom A B := {f : A.State → B.State // ∀ p x, f (A.run p x) = B.run p (f x)}
  id _ := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.val ∘ f.val, fun p x => by
    simp only [Function.comp_apply, f.property, g.property]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev states : Dynamics X linear ⥤ Type where
  obj A := A.State
  map f := ↾(f.val)
  map_id _ := rfl
  map_comp _ _ := rfl

local instance {B : Type 1} [Category.{0} B] : MonoidalCategory (B ⥤ B) :=
  endofunctorMonoidalCategory B

section Operations
variable {C : Type 1} [Category.{0} C] (U : C ⥤ Type)

abbrev Op (F : C ⥤ C) := U ⟶ F ⋙ U

def sequenceOp {F G : C ⥤ C} (a : Op U F) (b : Op U G) : Op U (F ⋙ G) :=
  a ≫ Functor.whiskerLeft F b

/-- Every output has a single input and a uniform operation producing it. -/
def unary : ObjectProperty (C ⥤ C) := fun F =>
  ∀ (A : C) (y : U.obj (F.obj A)), ∃ (a : Op U F) (x : U.obj A), a.app A x = y

instance unaryMonoidal : (unary U).IsMonoidal where
  prop_unit A y := ⟨𝟙 U, y, rfl⟩
  prop_tensor F G hF hG A y := by
    obtain ⟨b, z, rfl⟩ := hG (F.obj A) y
    obtain ⟨a, x, rfl⟩ := hF A z
    exact ⟨sequenceOp U a b, x, rfl⟩

abbrev Operators := (unary U).FullSubcategory

abbrev operations : Operators U ⥤ Type 1 where
  obj F := Op U F.obj
  map f := ↾(fun a => a ≫ Functor.whiskerRight f.hom U)
  map_id F := by
    ext a A
    simp
  map_comp f g := by
    ext a A
    simp

end Operations


/-- Recover all geometric words, including their multiplication and their
action on each system when the input is a single piece. -/
theorem main :
    let U := states X linear
    let D := Operators U
    let V := operations U
    let I := Mon.trivial D
    V.Faithful ∧
    (∃ F : D, ∃ f g : 𝟙_ D ⟶ F, f ≠ g) ∧
    (∀ M : Mon D, ∃! f : I ⟶ M, True) ∧
    ∃ L : V.LaxMonoidal, letI := L
      (∀ u, Functor.LaxMonoidal.ε V u = 𝟙 U) ∧
      (∀ (F G : D) (a : Op U F.obj) (b : Op U G.obj),
        Functor.LaxMonoidal.μ V F G (a, b) = sequenceOp U a b) ∧
      ∃ W : Monoid (Word X linear), letI := W
        (∀ p q : Word X linear, (p * q).val = p.val.join q.val) ∧
        ((1 : Word X linear).val = Curve.empty X) ∧
        (let J := V.mapMon.obj I
         ∃ e : Word X linear ≃ J.X,
           e 1 = (MonObj.one (X := J.X)) PUnit.unit ∧
           (∀ p q, e (p * q) = (MonObj.mul (X := J.X)) (e p, e q)) ∧
           (∀ p : Piece (X := X) linear, ∃ h : Admissible linear p.val,
             ∀ (A : Dynamics X linear) (x : A.State),
               (e ⟨p.val, h⟩ : Op U (𝟭 _)).app A x = A.run p x)) ∧
        (∃ j : FreeMonoid X →* Word X linear,
          Function.Injective j ∧ ∀ x : X,
            (j (FreeMonoid.of x)).val.time = 1 ∧
            ∀ t ∈ Icc (0 : ℝ) 1, (j (FreeMonoid.of x)).val.path t = t • axis x) ∧
        (∀ p q : Word X linear, p = q ↔
          p.val.time = q.val.time ∧
            ∀ t ∈ Icc 0 (p.val.time : ℝ), p.val.path t = q.val.path t) ∧
        (∀ p, IntervalAdmissible linear p →
          ∃ q : Word X linear, q.val.time = p.time ∧
            ∀ t ∈ Icc 0 (p.time : ℝ), q.val.path t = p.path t) ∧
        (∀ p : Word X linear, IntervalAdmissible linear p.val) := by
  sorry

end OMA.S_mo_283072_c2
