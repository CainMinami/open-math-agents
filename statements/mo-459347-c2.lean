-- corrects: mo-459347
import Mathlib

/-!
MathOverflow 459347. We ask for the full totalization interpretation.
For injections the proposed action is extension by zero. At collisions
we allow *any* continuous extension to a cosimplicial diagram, since
the displayed formula supplies no rule for combining labels.
-/
namespace OMA.S_mo_459347_c2

abbrev Simplex (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))
abbrev Arrow (n m : ℕ) := Fin (n+1) →o Fin (m+1)

def samePoint {X : Type} {n : ℕ} (a b : Simplex n × (Fin (n+1) → X)) : Prop :=
  a.1 = b.1 ∧ ∀ i, 0 < a.1.val i → a.2 i = b.2 i

/-- The unreduced join with its quotient topology. -/
abbrev JoinSpace (X : Type) (n : ℕ) := Quot (samePoint (X := X) (n := n))

def point {X : Type} {n : ℕ} (t : Simplex n) (x : Fin (n+1) → X) : JoinSpace X n :=
  Quot.mk samePoint (t, x)

/-- Graph of the affine map of standard simplices. -/
def pushes {n m : ℕ} (f : Arrow n m) (t : Simplex n) (u : Simplex m) : Prop :=
  ∀ j, u.val j = ∑ i, if f i = j then t.val i else 0

structure Diagram (X : Type) [TopologicalSpace X] where
  act : ∀ {n m : ℕ}, Arrow n m → C(JoinSpace X n, JoinSpace X m)
  unit : ∀ {n : ℕ} (z : JoinSpace X n), act (OrderHom.id) z = z
  comp : ∀ {n m k : ℕ} (f : Arrow n m) (g : Arrow m k) (z : JoinSpace X n),
    act g (act f z) = act (g.comp f) z
  faces : ∀ {n m : ℕ} (f : Arrow n m), Function.Injective f →
    ∀ (t : Simplex n) (u : Simplex m) (x : Fin (n+1) → X) (y : Fin (m+1) → X),
    pushes f t u → (∀ i, y (f i) = x i) → act f (point t x) = point u y

/-- Natural transformations from the standard simplices, with the
subspace topology from the product of compact-open mapping spaces. -/
abbrev Tot {X : Type} [TopologicalSpace X] (D : Diagram X) :=
  {a : ∀ n, C(Simplex n, JoinSpace X n) //
    ∀ {n m : ℕ} (f : Arrow n m) (t : Simplex n) (u : Simplex m),
      pushes f t u → D.act f (a n t) = a m u}

theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (b : X), ∃ D : Diagram X, Nonempty (ContinuousMap.HomotopyEquiv (Tot D) (Path b b)) := by sorry

end OMA.S_mo_459347_c2
