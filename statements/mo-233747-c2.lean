-- corrects: mo-233747
import Mathlib

/-!
Factorization systems on a tensor product of presentable categories: properness is preserved
https://mathoverflow.net/questions/233747
Credit: @pankajarm
Defect of the parent: it only proves that `(E × U, M × V)` is a factorization system on the product category `A × B`,
which the question takes as known; the tensor product and its classes `(L, R)` do not occur.
Proved here: let `T : A × B → C` be a functor with right adjoints `G b`, `K a` in each variable, as `⊗ : A × B → A ⊗ B`
has for presentable categories. For orthogonal factorization systems `(E, M)` on `A` and `(U, V)` on `B`, let
`Σ = {T(e, u)}`, `R = Σ^⊥` and `L = ^⊥R`, as in the question. Then
(1) `m ∈ R` iff `G b m ∈ M` for all `b` and `K a m ∈ V` for all `a`;
(2) if `E` and `U` consist of epimorphisms and `C` has equalizers, so does `L`;
(3) if `M` or `V` consists of monomorphisms and the objects `T(a, b)` separate morphisms of `C` (true for `A ⊗ B`),
then `R` consists of monomorphisms. So if both systems are proper, `(L, R)` is proper.
This is a partial answer: it settles the first property in the asker's list. Generation by small classes, reflective,
semi-exact, simple and normal systems are not covered; nor is the existence of `(L, R)`-factorizations (the small object
argument), and `L` is taken as `^⊥R`, not as the saturation of `Σ`.
-/

namespace OMA.S_mo_233747_c2

open CategoryTheory Limits

/-- Unique (strong) orthogonality `e ⊥ m`. -/
def Orth {C : Type 1} [Category.{0} C] {X Y Z W : C} (e : X ⟶ Y) (m : Z ⟶ W) : Prop :=
  ∀ (u : X ⟶ Z) (v : Y ⟶ W), e ≫ v = u ≫ m → ∃! d : Y ⟶ Z, e ≫ d = u ∧ d ≫ m = v

/-- The right orthogonal class `S^⊥`. -/
def rightOrth {C : Type 1} [Category.{0} C] (S : MorphismProperty C) : MorphismProperty C :=
  fun _ _ m => ∀ ⦃X Y : C⦄ (e : X ⟶ Y), S e → Orth e m

/-- The left orthogonal class `^⊥S`. -/
def leftOrth {C : Type 1} [Category.{0} C] (S : MorphismProperty C) : MorphismProperty C :=
  fun _ _ e => ∀ ⦃Z W : C⦄ (m : Z ⟶ W), S m → Orth e m

/-- Orthogonal factorization systems. -/
def IsOFS {C : Type 1} [Category.{0} C] (L R : MorphismProperty C) : Prop :=
  L = leftOrth R ∧ R = rightOrth L ∧
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ (Z : C) (e : X ⟶ Z) (m : Z ⟶ Y), L e ∧ R m ∧ e ≫ m = f

/-- The class `Σ = E ⊗ U` of all `T(e, u) : T(a, b) ⟶ T(a', b')` with `e ∈ E` and `u ∈ U`. -/
inductive tensorClass {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    (T : A ⥤ B ⥤ C) (E : MorphismProperty A) (U : MorphismProperty B) : MorphismProperty C
  | mk {a a' : A} {b b' : B} (e : a ⟶ a') (u : b ⟶ b') (he : E e) (hu : U u) :
      tensorClass T E U ((T.map e).app b ≫ (T.obj a').map u)

theorem main : ∀ (A B C : Type 1) [Category.{0} A] [Category.{0} B] [Category.{0} C]
    (T : A ⥤ B ⥤ C) (G : B → C ⥤ A) (K : A → C ⥤ B)
    (_ : ∀ b, T.flip.obj b ⊣ G b) (_ : ∀ a, T.obj a ⊣ K a)
    (E M : MorphismProperty A) (U V : MorphismProperty B), IsOFS E M → IsOFS U V →
    (∀ ⦃X Y : C⦄ (m : X ⟶ Y), rightOrth (tensorClass T E U) m ↔
      (∀ b, M ((G b).map m)) ∧ ∀ a, V ((K a).map m)) ∧
    (HasEqualizers C →
      (∀ ⦃X Y : A⦄ (e : X ⟶ Y), E e → Epi e) → (∀ ⦃X Y : B⦄ (u : X ⟶ Y), U u → Epi u) →
      ∀ ⦃X Y : C⦄ (l : X ⟶ Y), leftOrth (rightOrth (tensorClass T E U)) l → Epi l) ∧
    ((∀ ⦃X Y : C⦄ (f g : X ⟶ Y), (∀ a b (h : (T.obj a).obj b ⟶ X), h ≫ f = h ≫ g) → f = g) →
      ((∀ ⦃X Y : A⦄ (m : X ⟶ Y), M m → Mono m) ∨ (∀ ⦃X Y : B⦄ (v : X ⟶ Y), V v → Mono v)) →
      ∀ ⦃X Y : C⦄ (m : X ⟶ Y), rightOrth (tensorClass T E U) m → Mono m) := by
  sorry

end OMA.S_mo_233747_c2
