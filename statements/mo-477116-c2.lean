-- corrects: mo-477116
import Mathlib

/-!
Is an O-monoidal functor a relative right Kan extension along C? https://mathoverflow.net/questions/477116
Credit: @pankajarm
Answer for ordinary categories: no in general. Take O = Fin_* (the commutative operad) and C = D = BM, the one-object
symmetric monoidal category of a commutative monoid M. Its category of operators `Ops M` has objects <n>; a map <n> -> <m>
is a pointed map u with one label in M for each output, labels being multiplied along the fibres of u. Proved: the
projection q : Ops M -> Fin_* has all strongly coCartesian lifts, and the identity functor of `Ops M` is a q-right Kan
extension of its restriction to the underlying category (the fibre over <1>) if and only if M is trivial.
"q-right Kan extension" is used here through its universal property: every transformation G|C -> F|C over Fin_*, for G a
functor over Fin_*, extends uniquely to G -> F over Fin_*. (It follows from the pointwise definition by q-limits; HTT 4.3.2
states that definition for full subcategories, which the fibre over <1> is not.)
Scope: a 1-categorical counterexample; infinity-categories and nerves are not formalized, and the variant of the claim
restricted to inert maps is not covered.
-/

open CategoryTheory

namespace OMA.S_mo_477116_c2

/-- The pointed finite set `⟨n⟩ = {*, 1, ..., n}`. -/
structure FinStar where
  n : ℕ

/-- Pointed maps `⟨n⟩ → ⟨m⟩`; the value `none` is the base point. -/
instance : Category FinStar where
  Hom X Y := Fin X.n → Option (Fin Y.n)
  id X := fun i => some i
  comp f g := fun i => (f i).bind g
  id_comp f := by funext i; rfl
  comp_id f := by
    funext i
    change (f i).bind (fun i => some i) = f i
    cases f i <;> rfl
  assoc f g h := by funext i; exact Option.bind_assoc (f i) g h

/-- Objects `⟨n⟩` of the category of operators of `BM`. -/
structure Ops (M : Type) where
  n : ℕ

/-- A map is a pointed map together with a label for each output. -/
instance (M : Type) [CommMonoid M] : Category (Ops M) where
  Hom X Y := (Fin X.n → Option (Fin Y.n)) × (Fin Y.n → M)
  id X := (fun i => some i, fun _ => 1)
  comp f g := (fun i => (f.1 i).bind g.1, fun k => g.2 k * ∏ j, if g.1 j = some k then f.2 j else 1)
  id_comp f := by
    refine Prod.ext (funext fun i => rfl) (funext fun k => ?_)
    simp
  comp_id f := by
    refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
    · change (f.1 i).bind (fun i => some i) = f.1 i
      cases f.1 i <;> rfl
    · simp
  assoc f g h := by
    refine Prod.ext (funext fun i => Option.bind_assoc (f.1 i) g.1 h.1) (funext fun k => ?_)
    have key : (∏ j, if h.1 j = some k then ∏ i, (if g.1 i = some j then f.2 i else 1) else 1) =
        ∏ i, if (g.1 i).bind h.1 = some k then f.2 i else 1 := by
      have e : ∀ j, (if h.1 j = some k then ∏ i, (if g.1 i = some j then f.2 i else 1) else 1) =
          ∏ i, if g.1 i = some j ∧ h.1 j = some k then f.2 i else 1 := by
        intro j
        by_cases hj : h.1 j = some k <;> simp [hj]
      rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hi : g.1 i with
      | none => simp
      | some j₀ =>
        rw [Finset.prod_eq_single j₀]
        · simp
        · intro j _ hj
          rw [if_neg]
          rintro ⟨h1, -⟩
          exact hj (Option.some.inj h1).symm
        · simp
    have e : ∀ j, (if h.1 j = some k then
          g.2 j * ∏ i, (if g.1 i = some j then f.2 i else 1) else 1) =
        (if h.1 j = some k then g.2 j else 1) *
          (if h.1 j = some k then ∏ i, (if g.1 i = some j then f.2 i else 1) else 1) := by
      intro j
      by_cases hj : h.1 j = some k <;> simp [hj]
    change h.2 k * (∏ j, if h.1 j = some k then
        g.2 j * ∏ i, (if g.1 i = some j then f.2 i else 1) else 1) =
      (h.2 k * ∏ j, if h.1 j = some k then g.2 j else 1) *
        ∏ i, if (g.1 i).bind h.1 = some k then f.2 i else 1
    rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_mul_distrib, key, mul_assoc]

/-- The projection `BM^⊗ → Fin_*`. -/
def q (M : Type) [CommMonoid M] : Ops M ⥤ FinStar where
  obj X := ⟨X.n⟩
  map f := f.1

/-- The universal property of a right Kan extension of `F ∘ ι` along `ι` relative to `q`. -/
def IsRelativeRightKan {C₀ C D O : Type} [Category.{0} C₀] [Category.{0} C] [Category.{0} D]
    [Category.{0} O] (q : D ⥤ O) (ι : C₀ ⥤ C) (F : C ⥤ D) : Prop :=
  ∀ (G : C ⥤ D) (hG : G ⋙ q = F ⋙ q) (β : ι ⋙ G ⟶ ι ⋙ F),
    (∀ X, q.map (β.app X) = eqToHom (Functor.congr_obj hG (ι.obj X))) →
    ∃! γ : G ⟶ F, (∀ X, q.map (γ.app X) = eqToHom (Functor.congr_obj hG X)) ∧
      Functor.whiskerLeft ι γ = β

theorem main : ∀ (M : Type) [CommMonoid M],
    (∀ (X : Ops M) (S : FinStar) (f : (q M).obj X ⟶ S),
      ∃ (Y : Ops M) (φ : X ⟶ Y), (q M).IsStronglyCocartesian f φ) ∧
    (IsRelativeRightKan (q M) (Functor.Fiber.fiberInclusion : (q M).Fiber ⟨1⟩ ⥤ Ops M) (𝟭 (Ops M)) ↔
      Subsingleton M) := by sorry

end OMA.S_mo_477116_c2
