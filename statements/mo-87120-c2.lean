-- corrects: mo-87120
import Mathlib

/-!
# When do coproducts commute with filtered projective limits?

Source https://mathoverflow.net/questions/87120

设局部小范畴有二元余积和小余滤极限。要使所有比较态射都是同构，只须
固定一个余积项，让另一个遍历以任意集合的有限子集按反向包含排序为指标
的逆系统。把此判据应用于相反范畴，也给出原帖补问的积与滤过余极限判据。

对任意单排序等式理论，允许任意多个有限元运算，包括常量。证明先建立
模型范畴具有上述余积和极限，再给出无需计算余积的两条充要条件。
一是两个混合项若在各阶段的所有共同目标模型中取值相同，则在整体上也相同。
二是每族逐阶段相容的混合项都可以由同一个有限项和相容的参数表示。
-/

namespace OMA.S_mo_87120_c2

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C : Type 1} [Category.{0} C] [HasBinaryCoproducts C]
  {J : Type} [SmallCategory J]

def sums (X Y : J ⥤ C) : J ⥤ C where
  obj i := X.obj i ⨿ Y.obj i
  map f := coprod.map (X.map f) (Y.map f)
  map_id := by intros; simp
  map_comp := by intros; simp

def sumCone {X Y : J ⥤ C} (s : Cone X) (t : Cone Y) : Cone (sums X Y) where
  pt := s.pt ⨿ t.pt
  π :=
    { app := fun i => coprod.map (s.π.app i) (t.π.app i)
      naturality := by intros; simp [sums] }

/-- 给定两个极限锥，由对应投影的余积诱导到逐点余积的极限的比较态射。 -/
def Commutes (D : Type 1) [Category.{0} D] [HasBinaryCoproducts D]
    [HasCofilteredLimits D] : Prop :=
  ∀ (I : Type) [SmallCategory I] [IsCofiltered I] (X Y : I ⥤ D)
    (s : Cone X) (t : Cone Y), IsLimit s → IsLimit t →
      IsIso (limit.lift (sums X Y) (sumCone s t))

def FixedTests (D : Type 1) [Category.{0} D] [HasBinaryCoproducts D] : Prop :=
  ∀ (A : D) (α : Type) (X : (Finset α)ᵒᵖ ⥤ D),
    PreservesLimit X (coprod.functor.obj A)

inductive Term (σ : ℕ → Type) (V : Type) where
  | var (v : V)
  | app {n : ℕ} (o : σ n) (args : Fin n → Term σ V)

def eval {σ : ℕ → Type} {V B : Type} (op : ∀ n, σ n → (Fin n → B) → B)
    (ρ : V → B) : Term σ V → B
  | .var v => ρ v
  | .app (n := n) o ts => op n o (fun i => eval op ρ (ts i))

structure Theory where
  sig : ℕ → Type
  laws : Set (Term sig ℕ × Term sig ℕ)

structure Alg (T : Theory) where
  carrier : Type
  op : ∀ n, T.sig n → (Fin n → carrier) → carrier
  sound : ∀ e ∈ T.laws, ∀ ρ : ℕ → carrier, eval op ρ e.1 = eval op ρ e.2

variable {T : Theory}

structure Hom (A B : Alg T) where
  fn : A.carrier → B.carrier
  map_op : ∀ n o x, fn (A.op n o x) = B.op n o (fun i => fn (x i))

instance algCategory : Category.{0} (Alg T) where
  Hom := Hom
  id A := ⟨id, by intros; rfl⟩
  comp f g := ⟨fun x => g.fn (f.fn x), by
    intro n o x
    rw [f.map_op, g.map_op]⟩

abbrev run {A B : Alg T} (f : A ⟶ B) := Hom.fn f

/-- 锥顶的元素恰好逐一表示相容参数族。 -/
def Realizes {X : J ⥤ Alg T} (s : Cone X) : Prop :=
  ∀ x : ∀ i, (X.obj i).carrier,
    (∀ ⦃i j⦄ (f : i ⟶ j), run (X.map f) (x i) = x j) →
    ∃! a : s.pt.carrier, ∀ i, run (s.π.app i) a = x i

abbrev Mixed (A B : Alg T) := Term T.sig (A.carrier ⊕ B.carrier)

def value {A B D : Alg T} (u : A ⟶ D) (v : B ⟶ D) (p : Mixed A B) : D.carrier :=
  eval D.op (Sum.elim (run u) (run v)) p

/-- 等式在所有共同目标模型中成立。 -/
def Agree {A B : Alg T} (p q : Mixed A B) : Prop :=
  ∀ (D : Alg T) (u : A ⟶ D) (v : B ⟶ D), value u v p = value u v q

def AtStage {A B B' : Alg T} (f : B ⟶ B') (p : Mixed A B) (q : Mixed A B') : Prop :=
  ∀ (D : Alg T) (u : A ⟶ D) (v : B' ⟶ D), value u (f ≫ v) p = value u v q

def TermTests (S : Theory) : Prop :=
  ∀ (A : Alg S) (α : Type) (X : (Finset α)ᵒᵖ ⥤ Alg S) (s : Cone X), Realizes s →
    (∀ p q : Mixed A s.pt,
      (∀ i (D : Alg S) (u : A ⟶ D) (v : X.obj i ⟶ D),
        value u (s.π.app i ≫ v) p = value u (s.π.app i ≫ v) q) → Agree p q) ∧
    (∀ t : ∀ i, Mixed A (X.obj i),
      (∀ ⦃i j⦄ (f : i ⟶ j), AtStage (X.map f) (t i) (t j)) →
      ∃ p : Mixed A s.pt, ∀ i, AtStage (s.π.app i) p (t i))

theorem main :
    (∀ (D : Type 1) [Category.{0} D] [HasBinaryCoproducts D] [HasCofilteredLimits D],
      Commutes D ↔ FixedTests D) ∧
    (∀ S : Theory, HasBinaryCoproducts (Alg S) ∧ HasCofilteredLimits (Alg S) ∧
      ∀ [HasBinaryCoproducts (Alg S)] [HasCofilteredLimits (Alg S)],
        Commutes (Alg S) ↔ TermTests S) := by sorry

end

end OMA.S_mo_87120_c2
