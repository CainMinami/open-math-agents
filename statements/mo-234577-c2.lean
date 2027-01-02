-- corrects: mo-234577
import Mathlib

/-!
# MO 234577 · 两种 Tate 全复形的导出范畴解释

采用原题的等变 Hom 模型和上链指标。P 是完全投射分解，取对偶侧的
W 为 P 的逐项群环对偶并反转指标，使用 Hom 的符号约定。对有限生成投射项，
Hom(Pⁱ, Mʲ) 正是 W⁻ⁱ ⊗_{R[G]} Mʲ。结论直接对任意逐项投射的 P 成立，
所以也适用于任意有限群的标准完全自由分解，不需假设 M 有界。

令 Y = M[n]。直和全复形的 n 次上同调由有限支撑链映射 P → Y
模有限支撑同伦给出。它是普通导出范畴中
Hom(P_{≤k}, Y_{≥-k}) 的滤过余极限，两处都用暴力截断。
下文用代表元及等价关系刻画这个余极限，过渡映射由截断的投影和包含诱导。
因此要保留 Y 的截断系统及其结构映射。

直积全复形就是 HomComplex。它的上同调由 Becker 反导出范畴中的
Hom(P, Y) 表示。这里把同伦范畴按所有逐项投射复形的右正交作 Verdier 商。
-/

namespace OMA.S_mo_234577_c2

open CategoryTheory Limits CochainComplex
noncomputable section

variable {C : Type 1} [Category.{0} C] [Abelian C]

abbrev Ch (C : Type 1) [Category.{0} C] [Abelian C] := CochainComplex C ℤ
abbrev K (C : Type 1) [Category.{0} C] [Abelian C] := HomotopyCategory C (.up ℤ)
abbrev q (C : Type 1) [Category.{0} C] [Abelian C] := HomotopyCategory.quotient C (.up ℤ)

def projTests (C : Type 1) [Category.{0} C] [Abelian C] : ObjectProperty (K C) :=
  fun X => ∃ P : Ch C, (∀ i, Projective (P.X i)) ∧ (q C).obj P = X

abbrev contraW (C : Type 1) [Category.{0} C] [Abelian C] :=
  ((projTests C).shiftClosure ℤ).rightOrthogonal.trW

abbrev contraQ (C : Type 1) [Category.{0} C] [Abelian C] := (contraW C).Q

/-- 从直积全复形的上同调到反导出范畴中的态射的典范映射。 -/
def productComparison (P M : Ch C) (n : ℤ) :=
  fun x : (HomComplex P M).homology n =>
    (contraQ C).map (HomComplex.CohomologyClass.toHom
      (HomComplex.homologyAddEquiv P M n x))

variable {P Y : Ch C}

def sumCycle (f : P ⟶ Y) : Prop :=
  ∃ k : ℕ, ∀ i : ℤ, i < -(k : ℤ) ∨ k < i → f.f i = 0

def sumHomotopic (f g : P ⟶ Y) : Prop :=
  ∃ (h : Homotopy f g) (k : ℕ), ∀ i j : ℤ, (k : ℤ) < i ∨ j < -(k : ℤ) → h.hom i j = 0

/-- 暴力截断 P ↠ A = P_{≤k} 和 B = Y_{≥-k} ↪ Y，附逐次分裂。 -/
structure Window (P Y : Ch C) (k : ℕ) where
  A : Ch C
  B : Ch C
  π : P ⟶ A
  ι : B ⟶ Y
  s : ∀ i, A.X i ⟶ P.X i
  r : ∀ i, Y.X i ⟶ B.X i
  sπ : ∀ i, s i ≫ π.f i = 𝟙 _
  ιr : ∀ i, ι.f i ≫ r i = 𝟙 _
  πs : ∀ i, i ≤ (k : ℤ) → π.f i ≫ s i = 𝟙 _
  rι : ∀ i, -(k : ℤ) ≤ i → r i ≫ ι.f i = 𝟙 _
  above : ∀ i, (k : ℤ) < i → IsZero (A.X i)
  below : ∀ i, i < -(k : ℤ) → IsZero (B.X i)

variable {k l : ℕ}

def Window.extend (U : Window P Y k) (f : U.A ⟶ U.B) : P ⟶ Y :=
  U.π ≫ f ≫ U.ι

structure Transition (U : Window P Y k) (V : Window P Y l) where
  left : V.A ⟶ U.A
  right : U.B ⟶ V.B
  proj : V.π ≫ left = U.π
  incl : right ≫ V.ι = U.ι

abbrev D (C : Type 1) [Category.{0} C] [Abelian C] :=
  letI := HasDerivedCategory.standard C
  q C ⋙ DerivedCategory.Qh

def Transition.push {U : Window P Y k} {V : Window P Y l} (t : Transition U V)
    (x : (D C).obj U.A ⟶ (D C).obj U.B) : (D C).obj V.A ⟶ (D C).obj V.B :=
  (D C).map t.left ≫ x ≫ (D C).map t.right

/-- 直和公式的代表元表述。每个阶段的导出态射都有代表，所有有限支撑
闭元都会出现，等价关系恰为在更大的共同阶段中导出态射相等。 -/
def sumFormula (P Y : Ch C) : Prop :=
  (∀ k, Nonempty (Window P Y k)) ∧
  ∀ U : ∀ k, Window P Y k,
    (∀ k, Function.Surjective ((D C).map : ((U k).A ⟶ (U k).B) → _)) ∧
    (∀ k l, k ≤ l → Nonempty (Transition (U k) (U l))) ∧
    (∀ f : P ⟶ Y, sumCycle f ↔ ∃ k g, (U k).extend g = f) ∧
    (∀ k l (f : (U k).A ⟶ (U k).B) (g : (U l).A ⟶ (U l).B),
      sumHomotopic ((U k).extend f) ((U l).extend g) ↔
        ∃ m, k ≤ m ∧ l ≤ m ∧
          ∃ (u : Transition (U k) (U m)) (v : Transition (U l) (U m)),
            u.push ((D C).map f) = v.push ((D C).map g))

open HomComplex

/-- Hom 全复形上的前后复合。 -/
def act {A B : Ch C} (a : P ⟶ A) (b : B ⟶ Y) :
    HomComplex A B ⟶ HomComplex P Y where
  f n := AddCommGrpCat.ofHom {
    toFun := fun x : Cochain A B n =>
      ((Cochain.ofHom a).comp x (zero_add n)).comp (Cochain.ofHom b) (add_zero n)
    map_zero' := by simp
    map_add' := by intros; simp }
  comm' := by
    intro i j _
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact (δ_comp_ofHom _ b j).trans
      (congrArg (fun z : Cochain P B j => z.comp (Cochain.ofHom b) (add_zero j))
        (δ_ofHom_comp a (show Cochain A B i from x) j))

/-- 直和全复形的逐次有限支撑条件。 -/
def finiteCochain {n : ℤ} (x : Cochain P Y n) : Prop :=
  ∃ k : ℕ, ∀ (i j : ℤ) (h : i + n = j),
    (k : ℤ) < i ∨ j < -(k : ℤ) → x.v i j h = 0

/-- 直和全复形是普通 RHom 模型的滤过并。链映射逐次单射，
和过渡映射相容，像的并恰是有限支撑部分。 -/
def sumComplexFormula (P Y : Ch C) : Prop :=
  (∀ k, Nonempty (Window P Y k)) ∧
  ∀ T : ∀ k, Window P Y k,
    (∀ k l, k ≤ l → Nonempty (Transition (T k) (T l))) ∧
    (∀ k, (T k).A.IsKProjective) ∧
    (∀ k n, Function.Injective ((act (T k).π (T k).ι).f n)) ∧
    (∀ k l, k ≤ l → ∀ u : Transition (T k) (T l),
      act u.left u.right ≫ act (T l).π (T l).ι = act (T k).π (T k).ι) ∧
    (∀ n (x : Cochain P Y n), finiteCochain x ↔
      ∃ k, x ∈ Set.range ((act (T k).π (T k).ι).f n))

/-- 从复形出发，直接逆转映射锥属于上述右正交子范畴的映射。 -/
abbrev L (C : Type 1) [Category.{0} C] [Abelian C] :=
  ((contraW C).inverseImage (q C)).Q

/-- 直积全复形作为 D(Ab) 值函子下降至反导出范畴。 -/
def productDescent (P : Ch C) : Prop :=
  letI := HasDerivedCategory.standard AddCommGrpCat.{0}
  ∃ (F : ((contraW C).inverseImage (q C)).Localization ⥤ DerivedCategory AddCommGrpCat)
    (e : ∀ Y, F.obj ((L C).obj Y) ≅ DerivedCategory.Q.obj (HomComplex P Y)),
    ∀ (Y Z : Ch C) (f : Y ⟶ Z),
      F.map ((L C).map f) ≫ (e Z).hom =
        (e Y).hom ≫ DerivedCategory.Q.map (act (𝟙 P) f)

theorem main :
    ∀ (R G : Type) [CommRing R] [Group G] [Finite G]
      (P M : Ch (Rep.{0} R G)), (∀ i, Projective (P.X i)) →
      sumComplexFormula P M ∧ productDescent P ∧
      ∀ n : ℤ, sumFormula P (M⟦n⟧) ∧ Function.Bijective (productComparison P M n) := by
  sorry

end
end OMA.S_mo_234577_c2
