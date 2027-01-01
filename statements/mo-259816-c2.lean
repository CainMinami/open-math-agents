-- corrects: mo-259816
import Mathlib

/-!
MathOverflow 259816, https://mathoverflow.net/questions/259816

这里采用 Ivanov 与 Zaikovskii 在 "Mod-2 (co)homology of an abelian group"
的 (0.3) 和命题 5.1 中提出的精确定义。哪些次数 n 允许用向量空间对上的某个函子
作用于 (A/2A, A[2])，从而自然同构地恢复 Hₙ(A, 𝔽₂)？
主定理也验证 bar 边界属于循环，并构造同调上保持恒等与复合的诱导映射。
n ≥ 2 时的否定结论仍容许原题所说的弱描述，例如分次商仅依赖这对空间的自然滤过。

A 遍历任意小阿贝尔群。用满足 2x = 0 的阿贝尔群与加性同态表示 𝔽₂ 向量空间及线性映射。
-/

namespace OMA.S_mo_259816_c2

noncomputable section

abbrev F := ZMod 2

structure Space where
  V : Type
  group : AddCommGroup V
  twice : ∀ x : V, x + x = 0

instance Space.instGroup (S : Space) : AddCommGroup S.V := S.group

/-- 向量空间对上的任意函子。它对态射的依赖无须满足加性。 -/
structure PairFunctor where
  obj : Space → Space → Space
  map : ∀ {U V W X : Space}, (U.V →+ W.V) → (V.V →+ X.V) → ((obj U V).V →+ (obj W X).V)
  ident : ∀ U V, @map U V U V (.id _) (.id _) = .id _
  comp : ∀ {U V W X Y Z : Space}
    (g : W.V →+ Y.V) (k : X.V →+ Z.V) (f : U.V →+ W.V) (h : V.V →+ X.V),
    @map U V Y Z (g.comp f) (k.comp h) = (@map W X Y Z g k).comp (@map U V W X f h)

variable (A : Type) [AddCommGroup A]

def doubles : AddSubgroup A where
  carrier := {a | ∃ b : A, b + b = a}
  zero_mem' := ⟨0, zero_add _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by abel⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, by abel⟩

def torsion : AddSubgroup A where
  carrier := {a | a + a = 0}
  zero_mem' := zero_add _
  add_mem' := by
    intro x y (hx : x + x = 0) (hy : y + y = 0)
    change x + y + (x + y) = 0
    rw [add_add_add_comm, hx, hy, zero_add]
  neg_mem' := by
    intro x (hx : x + x = 0)
    change -x + -x = 0
    rw [← neg_add, hx, neg_zero]

abbrev red : Space where
  V := A ⧸ doubles A
  group := inferInstance
  twice := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H a =>
      rw [← QuotientAddGroup.mk_add]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩

abbrev tor : Space where
  V := ↥(torsion A)
  group := inferInstance
  twice x := Subtype.ext x.property

abbrev q : A →+ (red A).V := QuotientAddGroup.mk' (doubles A)

variable {A} {B : Type} [AddCommGroup B]

def redMap (f : A →+ B) : (red A).V →+ (red B).V :=
  QuotientAddGroup.map _ _ f (by
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, (map_add f _ _).symm⟩)

def torMap (f : A →+ B) : (tor A).V →+ (tor B).V :=
  (f.comp (torsion A).subtype).codRestrict (torsion B) (by
    intro a
    change f a.val + f a.val = 0
    rw [← map_add, show a.val + a.val = 0 from a.property, map_zero])

/-! 采用平凡系数的非齐次、未正规化 bar 复形。以全体有限字为基，链群按字长分次。
递归式在特征 2 下给出标准边界。展开时两份 [a|w] 相消，留下删去首项、合并各相邻项和删去末项。 -/

abbrev C (A : Type) := List A →₀ F

def word {X : Type} (l : List X) : C X := Finsupp.single l 1

def extend {X M : Type} [AddCommGroup M] [Module F M] (g : List X → M) : C X →ₗ[F] M :=
  Finsupp.linearCombination F g

def pre (a : A) : C A →ₗ[F] C A := extend fun l => word (a :: l)

def faces : List A → C A
  | [] => 0
  | [_] => 0
  | a :: b :: l => word ((a + b) :: l) + word (a :: l) + word (b :: l) +
      pre a (faces (b :: l))

def d (A : Type) [AddCommGroup A] : C A →ₗ[F] C A := extend faces

def push (f : A →+ B) : C A →ₗ[F] C B := extend fun l => word (l.map f)

def degree (A : Type) (n : ℕ) : Submodule F (C A) :=
  Submodule.span F {z | ∃ l : List A, l.length = n ∧ z = word l}

def cycles (A : Type) [AddCommGroup A] (n : ℕ) : Submodule F (C A) :=
  degree A n ⊓ LinearMap.ker (d A)

def boundaries (A : Type) [AddCommGroup A] (n : ℕ) : Submodule F (cycles A n) :=
  ((degree A (n+1)).map (d A)).comap (cycles A n).subtype

abbrev H (A : Type) [AddCommGroup A] (n : ℕ) := (cycles A n) ⧸ boundaries A n

abbrev PairFunctor.atGroup (P : PairFunctor) (A : Type) [AddCommGroup A] :=
  P.obj (red A) (tor A)

def PairFunctor.onHom (P : PairFunctor) (f : A →+ B) :
    (P.atGroup A).V →+ (P.atGroup B).V :=
  @PairFunctor.map P (red A) (tor A) (red B) (tor B) (redMap f) (torMap f)

/-- 由逐项应用群同态得到的同调函子。在代表元上指定映射，因而在商上唯一确定它。 -/
structure BarAction (n : ℕ) where
  map : ∀ {U V : Type} [AddCommGroup U] [AddCommGroup V], (U →+ V) → (H U n →ₗ[F] H V n)
  onClass : ∀ {U V : Type} [AddCommGroup U] [AddCommGroup V] (f : U →+ V) (z : cycles U n),
    ∃ w : cycles V n, w.val = push f z.val ∧
      map f ((boundaries U n).mkQ z) = (boundaries V n).mkQ w
  ident : ∀ (U : Type) [AddCommGroup U] (x : H U n), map (.id U) x = x
  comp : ∀ {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (g : V →+ W) (f : U →+ V) (x : H U n), map (g.comp f) x = map g (map f x)

/-- 在 bar 代表元上表述自然性。同构必须将每个同态诱导的推前对应到该对线性映射的像。 -/
def Factors (n : ℕ) : Prop :=
  ∃ (P : PairFunctor) (e : ∀ (A : Type) [AddCommGroup A], H A n ≃+ (P.atGroup A).V),
    ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (z : cycles A n),
      ∃ w : cycles B n, w.val = push f z.val ∧
        e B ((boundaries B n).mkQ w) = P.onHom f (e A ((boundaries A n).mkQ z))

theorem main : ∀ n : ℕ,
    (∀ (A : Type) [AddCommGroup A], (degree A (n+1)).map (d A) ≤ cycles A n) ∧
    Nonempty (BarAction n) ∧ (Factors n ↔ n ≤ 1) := by sorry

end

end OMA.S_mo_259816_c2
