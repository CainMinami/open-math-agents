-- corrects: mo-338139
import Mathlib

/-!
# 自由外代数 DGA 为什么能计算其他上同调

https://mathoverflow.net/questions/338139

原帖询问一般机制。这里给出适用于任意交换基环、任意覆盖的 Čech–de Rham 比较定理。
要求给定的导子确实延拓成平方零微分，并采用 Koszul 符号。当一次模由导子的像生成时，
还证明外代数满足原帖要求的微分分次泛性质。上同调比较本身无需这一生成假设。
比较的关键条件是局部 Poincaré 引理和各次形式的增广 Čech
复形正合（例如可用单位分解证明后者）。分别沿双复形两个方向消去正次数，
就得到全局 DGA 的上同调与覆盖的常系数 Čech 上同调之间的加法同构。
这里比较的是给定覆盖的上同调，未取覆盖的直极限。
-/

namespace OMA.S_mo_338139_c2

noncomputable section

/-- 余链复形的上同调群。零次没有入边界。 -/
def boundaries {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    (d : ∀ n, X n →+ X (n+1)) : ∀ n, AddSubgroup (d n).ker
  | 0 => ⊥
  | n+1 => (d n).range.comap (d (n+1)).ker.subtype

def H {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    (d : ∀ n, X n →+ X (n+1)) (n : ℕ) : Type :=
  (d n).ker ⧸ boundaries d n

instance {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    (d : ∀ n, X n →+ X (n+1)) (n : ℕ) : AddCommGroup (H d n) := by
  unfold H
  infer_instance

/-- 一块区域上的外代数及延拓指定导子的平方零微分。 -/
structure Forms (R : Type) [CommRing R] where
  A : Type
  M : Type
  [ringA : CommRing A]
  [alg : Algebra R A]
  [groupM : AddCommGroup M]
  [modR : Module R M]
  [modA : Module A M]
  [tower : IsScalarTower R A M]
  der : Derivation R A M
  D : ExteriorAlgebra A M →+ ExteriorAlgebra A M
  extends_der : ∀ a, D (algebraMap A _ a) = ExteriorAlgebra.ι A (der a)
  square : ∀ x, D (D x) = 0
  degree : ∀ n (x : ⋀[A]^n M), D x.val ∈ ⋀[A]^(n+1) M
  leibniz : ∀ p q (x : ⋀[A]^p M) (y : ⋀[A]^q M),
    D (x.val * y.val) = D x.val * y.val + ((-1 : ℤ)^p) • (x.val * D y.val)

variable {R X I : Type} [CommRing R]

instance (F : Forms R) : CommRing F.A := F.ringA
instance (F : Forms R) : Algebra R F.A := F.alg
instance (F : Forms R) : AddCommGroup F.M := F.groupM
instance (F : Forms R) : Module R F.M := F.modR
instance (F : Forms R) : Module F.A F.M := F.modA
instance (F : Forms R) : IsScalarTower R F.A F.M := F.tower

abbrev Forms.E (F : Forms R) (n : ℕ) := ↥(⋀[F.A]^n F.M)

def Forms.d (F : Forms R) (n : ℕ) : F.E n →+ F.E (n+1) where
  toFun x := ⟨F.D x.val, F.degree n x⟩
  map_zero' := Subtype.ext (map_zero F.D)
  map_add' x y := Subtype.ext (map_add F.D x.val y.val)

/-- 在指定导子上自由的泛性质。目标 B 可为任意严格分次交换 DGA，
由零次的基环映射赋予 A-代数结构。只列出证明所需的目标公理，
因而也适用于某些更一般的目标。 -/
def Forms.FreeOnDerivation (F : Forms R) : Prop :=
  ∀ (B : Type) [Ring B] [Algebra F.A B] (b : ℕ → Submodule F.A B) (δ : B →+ B),
    (∀ a, algebraMap F.A B a ∈ b 0) →
    (∀ i j x y, x ∈ b i → y ∈ b j → x * y ∈ b (i+j)) →
    (∀ x ∈ b 1, x * x = 0) →
    (∀ x, δ (δ x) = 0) →
    (∀ i j x y, x ∈ b i → y ∈ b j →
      δ (x * y) = δ x * y + ((-1 : ℤ)^i) • (x * δ y)) →
    ∀ g : F.M →ₗ[F.A] B, (∀ m, g m ∈ b 1) →
      (∀ a, g (F.der a) = δ (algebraMap F.A B a)) →
      ∃! f : ExteriorAlgebra F.A F.M →ₐ[F.A] B,
        (∀ m, f (ExteriorAlgebra.ι F.A m) = g m) ∧
        (∀ n (x : F.E n), f x.val ∈ b n) ∧
        (∀ x, f (F.D x) = δ (f x))

/-- 交集上各次形式的限制映射。 -/
structure System (R X : Type) [CommRing R] where
  F : Set X → Forms R
  res : ∀ {U V : Set X}, U ⊆ V → ∀ q, (F V).E q →+ (F U).E q
  res_id : ∀ U q x, res (Set.Subset.refl U) q x = x
  res_comp : ∀ {U V W : Set X} (i : U ⊆ V) (j : V ⊆ W) q x,
    res i q (res j q x) = res (i.trans j) q x
  res_d : ∀ {U V : Set X} (i : U ⊆ V) q x, res i (q+1) ((F V).d q x) = (F U).d q (res i q x)

def meet (U : I → Set X) {n : ℕ} (t : Fin n → I) : Set X :=
  {x | ∀ i, x ∈ U (t i)}

abbrev C (S : System R X) (U : I → Set X) (p q : ℕ) :=
  (t : Fin (p+1) → I) → (S.F (meet U t)).E q

/-- 全部有序交集上的 Čech 微分，允许重复指标。 -/
def delta (S : System R X) (U : I → Set X) (p q : ℕ) : C S U p q →+ C S U (p+1) q where
  toFun f t := ∑ i : Fin (p+2), ((-1 : ℤ)^i.val) •
    S.res (U := meet U t) (V := meet U (t ∘ i.succAbove))
      (fun _ hx j => hx (i.succAbove j)) q (f (t ∘ i.succAbove))
  map_zero' := by funext t; simp
  map_add' := by intros; funext t; simp [smul_add, Finset.sum_add_distrib]

def restrictAll (S : System R X) (U : I → Set X) (q : ℕ) :
    (S.F Set.univ).E q →+ C S U 0 q where
  toFun x t := S.res (Set.subset_univ (meet U t)) q x
  map_zero' := by funext t; exact map_zero _
  map_add' x y := by funext t; exact map_add _ _ _

/-- 非空交集贡献一份 R，空交集贡献零群。 -/
abbrev K (R : Type) (V : Set X) := PLift V.Nonempty → R

abbrev Nerve (R : Type) (U : I → Set X) (p : ℕ) :=
  (t : Fin (p+1) → I) → K R (meet U t)

def cech (R : Type) [CommRing R] (U : I → Set X) (p : ℕ) :
    Nerve R U p →+ Nerve R U (p+1) where
  toFun f t h := ∑ i : Fin (p+2), ((-1 : ℤ)^i.val) •
    f (t ∘ i.succAbove) ⟨h.down.mono (show meet U t ⊆ meet U (t ∘ i.succAbove) from
      fun _ hx j => hx (i.succAbove j))⟩
  map_zero' := by funext t h; simp
  map_add' := by intros; funext t h; simp [smul_add, Finset.sum_add_distrib]

/-- 常数嵌入，以及局部 Poincaré 引理在覆盖各非空有限交上的形式。 -/
structure LocalResolution (S : System R X) (U : I → Set X) where
  unit : ∀ V : Set X, K R V →+ (S.F V).E 0
  scalar : ∀ (V : Set X) (h : PLift V.Nonempty) (f : K R V),
    (unit V f).val = algebraMap (S.F V).A _ (algebraMap R (S.F V).A (f h))
  natural : ∀ {V W : Set X} (i : V ⊆ W) (f : K R W),
    S.res i 0 (unit W f) = unit V (fun h => f ⟨h.down.mono i⟩)
  inj : ∀ p (t : Fin (p+1) → I), Function.Injective (unit (meet U t))
  closed : ∀ p (t : Fin (p+1) → I) x, (S.F (meet U t)).d 0 x = 0 ↔
    ∃ r, unit (meet U t) r = x
  exact : ∀ p (t : Fin (p+1) → I) q x, (S.F (meet U t)).d (q+1) x = 0 →
    ∃ y, (S.F (meet U t)).d q y = x

/-- 各次形式的粘合与正次 Čech 无环性。 -/
structure CechAcyclic (S : System R X) (U : I → Set X) : Prop where
  inj : ∀ q, Function.Injective (restrictAll S U q)
  glue : ∀ q x, delta S U 0 q x = 0 ↔ ∃ y, restrictAll S U q y = x
  exact : ∀ p q x, delta S U (p+1) q x = 0 ↔ ∃ y, delta S U p q y = x

/-- 导子的像生成一次模时有自由性。局部正合和 Čech 无环性给出上同调比较。 -/
theorem main :
    ∀ (R X I : Type) [CommRing R] (S : System R X) (U : I → Set X),
      (∀ V : Set X, Submodule.span (S.F V).A (Set.range (S.F V).der) = ⊤ →
        (S.F V).FreeOnDerivation) ∧
      ((⋃ i, U i) = Set.univ → LocalResolution S U → CechAcyclic S U →
        ∀ n : ℕ, Nonempty (H (S.F Set.univ).d n ≃+ H (cech R U) n)) := by sorry

end

end OMA.S_mo_338139_c2
