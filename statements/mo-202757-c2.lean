-- corrects: mo-202757
import Mathlib

/-!
# Classification of pairs of idempotents over an arbitrary field

MathOverflow 202757. We give complete invariants for simultaneous similarity
of all finite-dimensional pairs, in particular of the indecomposables.
A pair acts on a vector space without a chosen basis.

For a singular difference D = P - Q, record the dimension of the space and
the numbers of isolated common (1,1) and (0,0) summands. The latter are the
dimensions of the common eigenspaces modulo their intersections with im D.
Continue on im D. If D is invertible, try the same step with Q replaced by
1 - Q. Each step strictly decreases dimension. When both differences are
invertible the only remaining datum is the ordinary similarity class of the
single operator PQP (equivalently its rational canonical form).

Thus the comparison uses only integers and one ordinary similarity problem.
The bound includes a final comparison on the zero space.
-/

namespace OMA.S_mo_202757_c2

open LinearMap Module
noncomputable section

structure Pair (K : Type) [Field K] where
  V : Type
  [add : AddCommGroup V]
  [modK : Module K V]
  [fd : FiniteDimensional K V]
  p : Module.End K V
  q : Module.End K V
  hp : ∀ x, p (p x) = p x
  hq : ∀ x, q (q x) = q x

variable {K : Type} [Field K]

instance (X : Pair K) : AddCommGroup X.V := X.add
instance (X : Pair K) : Module K X.V := X.modK
instance (X : Pair K) : FiniteDimensional K X.V := X.fd

def Pair.diff (X : Pair K) := X.p - X.q

def Pair.flip (X : Pair K) : Pair K where
  V := X.V
  p := X.p
  q := 1 - X.q
  hp := X.hp
  hq x := by simp [X.hq]

def Pair.cut (X : Pair K) : Pair K where
  V := range X.diff
  p := X.p.restrict (p := range X.diff) (q := range X.diff) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x - X.q x, by simp [Pair.diff, X.hp, X.hq]⟩)
  q := X.q.restrict (p := range X.diff) (q := range X.diff) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x - X.p x, by simp [Pair.diff, X.hp, X.hq]⟩)
  hp x := Subtype.ext (X.hp x)
  hq x := Subtype.ext (X.hq x)

def isolated {V : Type} [AddCommGroup V] [Module K V] (d r : Module.End K V) : ℕ :=
  let S := ker d ⊓ ker (1 - r)
  finrank K S - finrank K (S ⊓ range d : Submodule K V)

def layer (X Y : Pair K) : Prop :=
  ¬ Function.Injective X.diff ∧ ¬ Function.Injective Y.diff ∧
  finrank K X.V = finrank K Y.V ∧
  isolated X.diff X.p = isolated Y.diff Y.p ∧
  isolated X.diff (1 - X.p) = isolated Y.diff (1 - Y.p)

def regular (X : Pair K) : Prop :=
  Function.Injective X.diff ∧ Function.Injective X.flip.diff

def compareData : ℕ → Pair K → Pair K → Prop
  | 0, _, _ => False
  | n + 1, X, Y =>
    (regular X ∧ regular Y ∧ ∃ e : X.V ≃ₗ[K] Y.V,
      ∀ x, e (X.p (X.q (X.p x))) = Y.p (Y.q (Y.p (e x)))) ∨
    (layer X Y ∧ compareData n X.cut Y.cut) ∨
    (Function.Injective X.diff ∧ Function.Injective Y.diff ∧
      layer X.flip Y.flip ∧ compareData n X.flip.cut Y.flip.cut)

def simultaneous (X Y : Pair K) : Prop :=
  ∃ e : X.V ≃ₗ[K] Y.V, (∀ x, e (X.p x) = Y.p (e x)) ∧
    (∀ x, e (X.q x) = Y.q (e x))

theorem main : ∀ (K : Type) [Field K] (X Y : Pair K),
    simultaneous X Y ↔ compareData (finrank K X.V + 1) X Y := by
  sorry

end
end OMA.S_mo_202757_c2
