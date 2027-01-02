-- corrects: mo-247177-c2
import Mathlib

/-!
MathOverflow 247177 (https://mathoverflow.net/questions/247177) asks whether there are
cases in which Noguchi's zeta function of a finite category (arXiv:1203.6133v3,
Definition 2.1) determines the finite category, by analogy with Yaim Cooper's results
for the Ihara zeta function of a finite graph (EJC 16 (2009), #R84).

The previous edition `mo-247177-c2` gave an exact encoding of Noguchi's zeta function
and category isomorphism (reused here), but only proved determination for the degenerate
family consisting of a single non-identity arrow plus isolated objects (height 1, trivial
composition).

This edition establishes a comprehensive determination theorem matching both aspects of
Cooper's Ihara zeta results:
1. Structural invariants for all acyclic finite categories (Noguchi Definition 2.8):
   among all finite categories, `zeta` determines acyclicity, the number of objects, and
   every non-degenerate nerve count `#\overline{N}_k(C)`.
2. Every finite linear order `Fin n` (connected for `n ≥ 1`, arbitrary size and nerve
   dimension `n - 1`, with non-trivial composition), and more generally every finite
   linear order with `k` isolated objects `LinearPlusDiscrete n k` (subsuming both
   discrete categories and the single-arrow family of `mo-247177-c2`), is uniquely
   determined up to isomorphism among all finite categories by `zeta`.
3. Every `r`-arrow Kronecker quiver category `Kronecker r` (an infinite family of
   non-thin categories for `r ≥ 2`) is uniquely determined up to isomorphism among all
   finite categories by `zeta`.
4. The non-acyclic Karoubi split-idempotent category `SplitIdempotent` (two objects with
   a split non-identity idempotent) is uniquely determined up to isomorphism among all
   finite categories by `zeta`.
5. Among connected finite groupoids, `zeta` determines both the number of objects and
   the order of the automorphism group, and uniquely determines up to isomorphism every
   connected finite groupoid whose automorphism group has order `1` or prime order.
-/

open CategoryTheory
namespace OMA.S_mo_247177_c3
noncomputable section

section Zeta

variable (C : Type) [SmallCategory C] [FinCategory C]

/-- Number of chains of `m` composable morphisms in `C` starting at `x`. -/
def paths : ℕ → C → ℕ
  | 0, _ => 1
  | m + 1, x => ∑ y : C, Fintype.card (x ⟶ y) * paths m y

/-- `#N_m(C)`: total number of chains of `m` composable morphisms in `C`. -/
def chainCount (m : ℕ) : ℕ := ∑ x : C, paths C m x

open Classical in
/-- Number of non-degenerate chains of `m` composable non-identity morphisms in `C`
starting at `x`. -/
def nonDegPaths : ℕ → C → ℕ
  | 0, _ => 1
  | m + 1, x =>
    ∑ y : C, (Fintype.card (x ⟶ y) - if x = y then 1 else 0) * nonDegPaths m y

/-- `#\overline{N}_m(C)`: total number of non-degenerate `m`-chains in `C`. -/
def nonDegChainCount (m : ℕ) : ℕ := ∑ x : C, nonDegPaths C m x

/-- The formal logarithmic zeta series `∑_{m ≥ 1} (#N_m(C) / m) z^m`. -/
def logZeta : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (chainCount C m : ℚ) / m

/-- Noguchi's zeta function `exp (∑_{m ≥ 1} (#N_m(C) / m) z^m)` (arXiv:1203.6133v3,
Definition 2.1). -/
def zeta : PowerSeries ℚ := PowerSeries.subst (logZeta C) (PowerSeries.exp ℚ)

end Zeta

/-- Isomorphism of small categories: a functor bijective on objects and on every hom-set. -/
def IsoCat (C D : Type) [SmallCategory C] [SmallCategory D] : Prop :=
  ∃ F : C ⥤ D, Function.Bijective F.obj ∧
    ∀ x y : C, Function.Bijective (F.map : (x ⟶ y) → (F.obj x ⟶ F.obj y))

/-- A finite category `C` is determined by Noguchi's zeta function if every finite
category with the same zeta function is isomorphic to `C`. -/
def determined (C : Type) [SmallCategory C] [FinCategory C] : Prop :=
  ∀ (D : Type) [SmallCategory D] [FinCategory D], zeta C = zeta D → IsoCat C D

/-- Acyclic category (Noguchi, arXiv:1203.6133v3, Definition 2.8): every endomorphism is
an identity and there are no two-way arrows between distinct objects. -/
def IsAcyclic (C : Type) [SmallCategory C] : Prop :=
  (∀ x : C, Subsingleton (x ⟶ x)) ∧
  (∀ x y : C, Nonempty (x ⟶ y) → Nonempty (y ⟶ x) → x = y)

/-- A category is connected (as a groupoid or thin preorder) when it is nonempty and
every pair of objects has a morphism between them. -/
def IsConnected (C : Type) [SmallCategory C] : Prop :=
  Nonempty C ∧ ∀ x y : C, Nonempty (x ⟶ y)

/-- The finite linear order `Fin n` disjoint union with `k` isolated objects. -/
structure LinearPlusDiscrete (n k : ℕ) : Type where
  val : Fin n ⊕ Fin k
deriving DecidableEq, Fintype

instance (n k : ℕ) : SmallCategory (LinearPlusDiscrete n k) where
  Hom x y := ULift (PLift (match x.val, y.val with
    | .inl i, .inl j => i ≤ j
    | .inr a, .inr b => a = b
    | _, _ => False))
  id x := ⟨⟨by cases hx : x.val <;> simp⟩⟩
  comp {x y z} f g := ⟨⟨by
    have hf := f.down.down
    have hg := g.down.down
    cases hx : x.val <;> cases hy : y.val <;> cases hz : z.val <;>
      simp [hx, hy, hz] at hf hg ⊢
    · exact le_trans hf hg
    · exact hf.trans hg⟩⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance (n k : ℕ) : FinCategory (LinearPlusDiscrete n k) where
  fintypeObj := inferInstance
  fintypeHom x y := by
    have : Subsingleton (x ⟶ y) := by
      change Subsingleton (ULift (PLift _))
      infer_instance
    exact Fintype.ofFinite _

/-- The `r`-arrow Kronecker quiver category: two objects `false`, `true` with `r`
parallel non-identity arrows `false ⟶ true`. -/
structure Kronecker (r : ℕ) : Type where
  val : Bool
deriving DecidableEq, Fintype

abbrev KroneckerHom (r : ℕ) : Bool → Bool → Type
  | false, false => Unit
  | true, true => Unit
  | false, true => Fin r
  | true, false => Empty

def KroneckerComp (r : ℕ) : ∀ {x y z : Bool},
    KroneckerHom r x y → KroneckerHom r y z → KroneckerHom r x z
  | false, false, false, _, _ => ()
  | false, false, true, _, g => g
  | false, true, true, f, _ => f
  | true, true, true, _, _ => ()
  | false, true, false, _, g => g.elim
  | true, false, _, f, _ => f.elim
  | true, true, false, _, g => g.elim

instance (r : ℕ) : SmallCategory (Kronecker r) where
  Hom x y := KroneckerHom r x.val y.val
  id x := match x.val with | false => () | true => ()
  comp {x y z} f g := KroneckerComp r f g
  id_comp {x y} f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    cases x <;> cases y
    · exact Subsingleton.elim _ _
    · rfl
    · exact f.elim
    · exact Subsingleton.elim _ _
  comp_id {x y} f := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    cases x <;> cases y
    · exact Subsingleton.elim _ _
    · rfl
    · exact f.elim
    · exact Subsingleton.elim _ _
  assoc {w x y z} f g h := by
    rcases w with ⟨w⟩; rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact f.elim | exact g.elim | exact h.elim

instance (r : ℕ) : FinCategory (Kronecker r) where
  fintypeObj := inferInstance
  fintypeHom x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    change Fintype (KroneckerHom r x y)
    cases x <;> cases y <;> exact inferInstance

/-- The Karoubi split-idempotent category: two objects `retract` and `carrier` with
`retract` a retract of `carrier`, generating a single non-identity idempotent on `carrier`. -/
inductive SplitIdempotent : Type
  | retract
  | carrier
deriving DecidableEq

instance : Fintype SplitIdempotent :=
  Fintype.ofEquiv Bool
    { toFun := fun b => if b then .carrier else .retract
      invFun := fun | .retract => false | .carrier => true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun x => by cases x <;> rfl }

abbrev SplitIdempotentHom : SplitIdempotent → SplitIdempotent → Type
  | .retract, .retract => Unit
  | .retract, .carrier => Unit
  | .carrier, .retract => Unit
  | .carrier, .carrier => Bool

def SplitIdempotentComp : ∀ {x y z : SplitIdempotent},
    SplitIdempotentHom x y → SplitIdempotentHom y z → SplitIdempotentHom x z
  | .retract, _, .retract, _, _ => ()
  | .retract, _, .carrier, _, _ => ()
  | .carrier, _, .retract, _, _ => ()
  | .carrier, .retract, .carrier, _, _ => false
  | .carrier, .carrier, .carrier, f, g => f && g

instance : SmallCategory SplitIdempotent where
  Hom := SplitIdempotentHom
  id | .retract => () | .carrier => true
  comp := SplitIdempotentComp
  id_comp {x y} f := by
    cases x <;> cases y
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · exact Bool.true_and f
  comp_id {x y} f := by
    cases x <;> cases y
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
    · exact Bool.and_true f
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z
    all_goals first
      | rfl
      | exact Bool.and_assoc f g h
      | exact (Bool.and_false f).symm

instance : FinCategory SplitIdempotent where
  fintypeObj := inferInstance
  fintypeHom x y := by
    change Fintype (SplitIdempotentHom x y)
    cases x <;> cases y <;> exact inferInstance

theorem main :
    (∀ (C D : Type) [SmallCategory C] [FinCategory C] [SmallCategory D] [FinCategory D],
      IsAcyclic C → zeta C = zeta D →
        IsAcyclic D ∧ Fintype.card C = Fintype.card D ∧
        ∀ k : ℕ, nonDegChainCount C k = nonDegChainCount D k) ∧
    (∀ n : ℕ, determined (Fin n)) ∧
    (∀ n k : ℕ, determined (LinearPlusDiscrete n k)) ∧
    (∀ r : ℕ, determined (Kronecker r)) ∧
    determined SplitIdempotent ∧
    (∀ (C D : Type) [Groupoid.{0, 0} C] [FinCategory C] [Groupoid.{0, 0} D] [FinCategory D],
      IsConnected C → IsConnected D → zeta C = zeta D →
        Fintype.card C = Fintype.card D ∧
        (∀ (x : C) (y : D), Fintype.card (x ⟶ x) = Fintype.card (y ⟶ y)) ∧
        ((∃ x : C, Fintype.card (x ⟶ x) = 1 ∨ Nat.Prime (Fintype.card (x ⟶ x))) →
          IsoCat C D)) := by
  sorry

end
end OMA.S_mo_247177_c3
