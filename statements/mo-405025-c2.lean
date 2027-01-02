-- corrects: mo-405025
import Mathlib

/-!
MathOverflow 405025. Guirardel–Levitt, JSJ decompositions of groups,
§§1.2, 1.4, 2 and 5.2. We distinguish a deformation space from an individual
simplicial splitting. We retain subdivisions and use Forester's reducedness.

We answer the existence question by classifying a whole class without QH
vertices. Every quotient of every vertex group here is abelian, precluding
even the surjection in condition (2) of Definition 5.13, since a compact
hyperbolic 2-orbifold group is nonabelian. No condition on the incident
edges is needed for this obstruction.
-/
namespace OMA.S_mo_405025_c2

variable {G : Type} [AddGroup G]

def Family (A : Set (AddSubgroup G)) : Prop :=
  A.Nonempty ∧ (∀ H ∈ A, ∀ K : AddSubgroup G, K ≤ H → K ∈ A) ∧
    ∀ H ∈ A, ∀ g : G, H.map (AddAut.addConj g).toAddMonoidHom ∈ A

/-- The integral geodesic vertex metric of a simplicial tree. Edges are
distance-one pairs. The step condition gives geodesics by induction, and
the four-point inequality is the tree condition. We record explicitly the
unique first step and the change of distance along an edge. -/
structure Tree (G : Type) [AddGroup G] where
  V : Type
  inhabited : Nonempty V
  d : V → V → ℤ
  nn : ∀ x y, 0 ≤ d x y
  sep : ∀ x y, d x y = 0 ↔ x = y
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  four : ∀ w x y z, d w x + d y z ≤ max (d w y + d x z) (d w z + d x y)
  step : ∀ x y, x ≠ y → ∃! z, d x z = 1 ∧ d z y = d x y - 1
  change : ∀ x y z, d x y = 1 → d y z = d x z - 1 ∨ d y z = d x z + 1
  act : G → V → V
  zero : ∀ x, act 0 x = x
  add : ∀ g h x, act (g + h) x = act g (act h x)
  isom : ∀ g x y, d (act g x) (act g y) = d x y
  noInv : ∀ g x y, d x y = 1 → act g x = y → act g y ≠ x
  minimal : ∀ C : Set V, C.Nonempty → (∀ g x, x ∈ C → act g x ∈ C) →
    (∀ x y z, x ∈ C → y ∈ C → d x z + d z y = d x y → z ∈ C) → ∀ x, x ∈ C

def stab (T : Tree G) (x : T.V) : AddSubgroup G where
  carrier := {g | T.act g x = x}
  zero_mem' := T.zero x
  add_mem' := by
    intro a b ha hb
    change T.act a x = x at ha
    change T.act b x = x at hb
    show T.act (a + b) x = x
    rw [T.add, hb, ha]
  neg_mem' := by
    intro a ha
    change T.act a x = x at ha
    show T.act (-a) x = x
    calc
      _ = T.act (-a) (T.act a x) := by rw [ha]
      _ = x := by rw [← T.add, neg_add_cancel, T.zero]

def Ell (T : Tree G) (H : AddSubgroup G) : Prop := ∃ x, H ≤ stab T x

def Over (A : Set (AddSubgroup G)) (T : Tree G) : Prop :=
  ∀ x y, T.d x y = 1 → stab T x ⊓ stab T y ∈ A

def UE (A : Set (AddSubgroup G)) (T : Tree G) : Prop :=
  ∀ x y, T.d x y = 1 → ∀ S : Tree G, Over A S → Ell S (stab T x ⊓ stab T y)

/-- Domination by inclusion of elliptic subgroups, as in §1.4. -/
def JSJ (A : Set (AddSubgroup G)) (T : Tree G) : Prop :=
  Over A T ∧ UE A T ∧ ∀ S : Tree G, Over A S → UE A S →
    ∀ H : AddSubgroup G, Ell T H → Ell S H

/-- Deformation space over the universally elliptic members of A. -/
def Space (A : Set (AddSubgroup G)) (T : Tree G) : Set (Tree G) :=
  {S | Over A S ∧ UE A S ∧ ∀ H : AddSubgroup G, Ell S H ↔ Ell T H}

def OneKernel (A : Set (AddSubgroup G)) : Prop :=
  ∃! H : AddSubgroup G, H ∈ A ∧ ∃ χ : G →+ ℤ, Function.Surjective χ ∧ χ.ker = H

def Reduced (T : Tree G) : Prop :=
  ∀ x y, T.d x y = 1 → stab T x ≤ stab T y → ∃ g, T.act g x = y

def Iso (T S : Tree G) : Prop :=
  ∃ f : T.V ≃ S.V, (∀ x y, S.d (f x) (f y) = T.d x y) ∧
    ∀ g x, f (T.act g x) = S.act g (f x)

def Line (T : Tree G) (χ : G →+ ℤ) (n : ℤ) : Prop :=
  ∃ f : T.V ≃ ℤ, (∀ x y, T.d x y = |f x - f y|) ∧
    ∀ g x, f (T.act g x) = f x + n * χ g

def AbelianImages (T : Tree G) : Prop :=
  ∀ x : T.V, ∀ (Q : Type) [AddGroup Q] (p : stab T x →+ Q),
    Function.Surjective p → ∀ a b : Q, a + b = b + a

def PointCase (A : Set (AddSubgroup G)) : Prop :=
  ∀ T : Tree G, JSJ A T ↔ Subsingleton T.V

def LineCase (A : Set (AddSubgroup G)) : Prop :=
  ∃ χ : G →+ ℤ, Function.Surjective χ ∧ χ.ker ∈ A ∧
    (∀ T : Tree G, JSJ A T ↔ ∃! n : ℤ, 0 < n ∧ Line T χ n) ∧
    (∀ n : ℤ, 0 < n → ∃ T : Tree G, JSJ A T ∧ Line T χ n ∧ (Reduced T ↔ n = 1)) ∧
    (∀ T : Tree G, ∀ n : ℤ, 0 < n → Line T χ n → JSJ A T ∧ (Reduced T ↔ n = 1)) ∧
    (∀ T : Tree G, Over A T → (JSJ A T ↔ Nontrivial T.V))

/-- Classification for finitely generated abelian groups. There is exactly
one reduced JSJ up to equivariant simplicial isomorphism. Even with no QH
vertices, literal uniqueness can hold despite genuine splittings (rank two),
or fail by subdivision of a nontrivial reduced JSJ (rank one). -/
theorem main :
    (∀ (G : Type) [AddGroup G] [AddGroup.FG G] (A : Set (AddSubgroup G)), Family A →
      ∀ T : Tree G, JSJ A T → Space A T = {S | JSJ A S}) ∧
    (∀ (G : Type) [AddCommGroup G] [AddGroup.FG G] (A : Set (AddSubgroup G)), Family A →
      (∀ T : Tree G, Over A T → AbelianImages T) ∧
      (∃ T : Tree G, JSJ A T ∧ Reduced T ∧ ∀ S : Tree G, JSJ A S → Reduced S → Iso T S) ∧
      ((¬ OneKernel A ∧ PointCase A) ∨ (OneKernel A ∧ LineCase A))) ∧
    (∀ A : Set (AddSubgroup ℤ), Family A → LineCase A ∧
      (∀ T : Tree ℤ, Over A T → Nontrivial T.V → ∀ x, stab T x = ⊥) ∧
      ∃ T S : Tree ℤ, JSJ A T ∧ JSJ A S ∧ ¬ Iso T S) ∧
    (Family (Set.univ : Set (AddSubgroup (ℤ × ℤ))) ∧
      ∀ A : Set (AddSubgroup (ℤ × ℤ)), Family A →
        (AddMonoidHom.fst ℤ ℤ).ker ∈ A → (AddMonoidHom.snd ℤ ℤ).ker ∈ A →
        PointCase A ∧ ∃ T S : Tree (ℤ × ℤ), Over A T ∧ Over A S ∧
        Nontrivial T.V ∧ Nontrivial S.V ∧ Reduced T ∧ Reduced S ∧
        ∃ H, Ell T H ∧ ¬ Ell S H) := by sorry

end OMA.S_mo_405025_c2
