-- corrects: mo-354166
import Mathlib

/-!
# 有限群分类空间的自由环旋转同伦商（MathOverflow 354166）

全程使用单纯集。圆取单纯群 Bℤ，BG 取单对象群胚的 nerve。
Map(Bℤ,BG) 的 n-单形是 Δ[n] × Bℤ → BG，即函子 [n] × **B**ℤ → **B**G。
以下直接写函子的箭头值，按行进顺序相乘。旋转是在源的整数箭头上做平移。

EBℤ 取标准的归一化 1-余链模型，Bℤ 通过加 1-余循环自由作用，商映射为 δ。
候选同伦拉回采用余链路径对象。令 A = ⟨g⟩，即 ℤ/(ord g)，用 G 中的幂表示，
模映射为 m ↦ g^m。B²A 的路径对象用 (u,a) 表示，u 是 2-余循环，a 是
A 值 1-余链，端点为 u 和 u·δa。故从扩张类 ω 到 g^z 的路径方程为
ω·δa = g^z。这里 z 是 B²ℤ 的单形。路径对象中额外的余链因子可缩，
端点映射是逐次满射的单纯阿贝尔群同态，因而是 Kan 纤维化。
所有单纯算子都沿单调映射限制。

结论是实际的单纯 Borel 商与候选模型乘一个可缩因子在 B²ℤ 上自然同构。
这个因子是共轭类上任意两点间恰有一个箭头的群胚的 nerve。
-/

namespace OMA.S_mo_354166_c2

abbrev V (n : ℕ) := Fin (n + 1)
abbrev Edge (A : Type) (n : ℕ) := ∀ i j : V n, i ≤ j → A

variable {n m : ℕ} {G : Type} [Group G] {g : G}

structure Cochains {A : Type} (b : A) (n : ℕ) where
  val : Edge A n
  diag : ∀ i, val i i le_rfl = b

def Cochains.res {A : Type} {b : A} (x : Cochains b n) (f : V m →o V n) :
    Cochains b m :=
  ⟨fun i j h => x.val (f i) (f j) (f.monotone h), fun i => x.diag (f i)⟩

abbrev ES (n : ℕ) := Cochains (0 : ℤ) n

/-- Bℤ 的 n-单形。 -/
structure CircleN (n : ℕ) where
  r : Edge ℤ n
  add : ∀ i j k (h : i ≤ j) (l : j ≤ k), r i j h + r j k l = r i k (h.trans l)

def CircleN.res (x : CircleN n) (f : V m →o V n) : CircleN m :=
  ⟨fun i j h => x.r (f i) (f j) (f.monotone h),
    fun i j k h l => x.add (f i) (f j) (f k) (f.monotone h) (f.monotone l)⟩

structure BaseN (n : ℕ) where
  z : ∀ i j k : V n, i ≤ j → j ≤ k → ℤ
  left : ∀ i j h, z i i j le_rfl h = 0
  right : ∀ i j h, z i j j h le_rfl = 0
  closed : ∀ i j k t (h : i ≤ j) (l : j ≤ k) (p : k ≤ t),
    z i j k h l + z i k t (h.trans l) p =
      z j k t l p + z i j t h (l.trans p)

def BaseN.res (x : BaseN n) (f : V m →o V n) : BaseN m where
  z i j k h l := x.z (f i) (f j) (f k) (f.monotone h) (f.monotone l)
  left i j h := x.left (f i) (f j) (f.monotone h)
  right i j h := x.right (f i) (f j) (f.monotone h)
  closed i j k t h l p := x.closed (f i) (f j) (f k) (f t) (f.monotone h) (f.monotone l) (f.monotone p)

def delta (e : ES n) : BaseN n where
  z i j k h l := e.val i j h + e.val j k l - e.val i k (h.trans l)
  left i j h := by simp [e.diag]
  right i j h := by simp [e.diag]
  closed i j k t h l p := by abel

def ClassOf (g : G) := {x : G // ∃ u : G, u * x * u⁻¹ = g}

/-- 自由环映射空间的 [g] 分支。i → j 上的整数 a 表示 Bℤ 方向的箭头。 -/
structure FreeLoop (g : G) (n : ℕ) where
  F : ∀ i j : V n, i ≤ j → ℤ → G
  unit : ∀ i, F i i le_rfl 0 = 1
  comp : ∀ i j k (h : i ≤ j) (l : j ≤ k) (a b : ℤ),
    F i j h a * F j k l b = F i k (h.trans l) (a + b)
  component : ∀ i, ∃ u : G, u * F i i le_rfl 1 * u⁻¹ = g

def FreeLoop.res (x : FreeLoop g n) (f : V m →o V n) : FreeLoop g m where
  F i j h := x.F (f i) (f j) (f.monotone h)
  unit i := x.unit (f i)
  comp i j k h l := x.comp (f i) (f j) (f k) (f.monotone h) (f.monotone l)
  component i := x.component (f i)

abbrev Total (g : G) (n : ℕ) := FreeLoop g n × ES n

/-- 平衡积的轨道关系。第一坐标预合成旋转，第二坐标做相反的平移。 -/
def Rotation (x y : Total g n) : Prop :=
  ∃ r : CircleN n, (∀ i j h a, y.1.F i j h a = x.1.F i j h (a + r.r i j h)) ∧
    ∀ i j h, y.2.val i j h + r.r i j h = x.2.val i j h

def Borel (g : G) (n : ℕ) := Quot (@Rotation n G _ g)

def restrictBorel (f : V m →o V n) : Borel g n → Borel g m :=
  Quot.lift (fun x : Total g n => Quot.mk Rotation (x.1.res f, x.2.res f))
    (by
      rintro x y ⟨r, h, l⟩
      exact Quot.sound ⟨r.res f, fun i j p => h _ _ (f.monotone p),
        fun i j p => l _ _ (f.monotone p)⟩)

/-- 选择每个 ⟨g⟩ 左乘轨道的代表，在中心化子上即商群 Q 的归一化截面。 -/
structure SectionN (g : G) where
  rep : G → G
  one : rep 1 = 1
  same : ∀ (t : ℤ) x, rep (g ^ t * x) = rep x
  lift : ∀ x, ∃ t : ℤ, x = g ^ t * rep x

/-- BQ 的边用截面像表示。 -/
structure QuotN (s : SectionN g) (n : ℕ) where
  q : Edge G n
  diag : ∀ i, q i i le_rfl = 1
  central : ∀ i j h, Commute g (q i j h)
  chosen : ∀ i j h, s.rep (q i j h) = q i j h
  comp : ∀ i j k (h : i ≤ j) (l : j ≤ k),
    s.rep (q i j h * q j k l) = q i k (h.trans l)

variable {s : SectionN g}

def QuotN.res (x : QuotN s n) (f : V m →o V n) : QuotN s m where
  q i j h := x.q (f i) (f j) (f.monotone h)
  diag i := x.diag (f i)
  central i j h := x.central (f i) (f j) (f.monotone h)
  chosen i j h := x.chosen (f i) (f j) (f.monotone h)
  comp i j k h l := x.comp (f i) (f j) (f k) (f.monotone h) (f.monotone l)

def omegaN (x : QuotN s n) (i j k : V n) (h : i ≤ j) (l : j ≤ k) :=
  x.q i j h * x.q j k l * (x.q i k (h.trans l))⁻¹

abbrev Face2 (G : Type) (n : ℕ) := ∀ i j k : V n, i ≤ j → j ≤ k → G

/-- 以 ⟨g⟩ 为系数的归一化 2-余循环。 -/
structure Closed2 (g : G) (u : Face2 G n) : Prop where
  cyclic : ∀ i j k h l, ∃ t : ℤ, u i j k h l = g ^ t
  left : ∀ i j h, u i i j le_rfl h = 1
  right : ∀ i j h, u i j j h le_rfl = 1
  cocycle : ∀ i j k t (h : i ≤ j) (l : j ≤ k) (p : k ≤ t),
    u i j k h l * u i k t (h.trans l) p =
      u j k t l p * u i j t h (l.trans p)

def reduceN (g : G) (z : BaseN n) : Face2 G n :=
  fun i j k h l => g ^ (z.z i j k h l)

def PathEndpoints (g : G) : Prop :=
  ∀ n (u v : Face2 G n), Closed2 g u → Closed2 g v →
    ∃ a : Cochains (1 : G) n, (∀ i j h, ∃ t : ℤ, a.val i j h = g ^ t) ∧
      ∀ i j k (h : i ≤ j) (l : j ≤ k),
        a.val i j h * a.val j k l * u i j k h l = v i j k h l * a.val i k (h.trans l)

/-- BQ → B²⟨g⟩ ← B²ℤ 的余链路径同伦拉回。 -/
structure Model (s : SectionN g) (n : ℕ) where
  base : BaseN n
  bq : QuotN s n
  a : Cochains (1 : G) n
  cyclic : ∀ i j h, ∃ t : ℤ, a.val i j h = g ^ t
  path : ∀ i j k (h : i ≤ j) (l : j ≤ k),
    a.val i j h * a.val j k l * omegaN bq i j k h l =
      g ^ (base.z i j k h l) * a.val i k (h.trans l)

def Model.res (x : Model s n) (f : V m →o V n) : Model s m :=
  ⟨x.base.res f, x.bq.res f, x.a.res f, fun i j h => x.cyclic (f i) (f j) (f.monotone h),
    fun i j k h l => x.path (f i) (f j) (f k) (f.monotone h) (f.monotone l)⟩

def ContractibleEdges {A : Type} (b : A) : Prop :=
  ∃ H : ∀ n, (V n →o Fin 2) → Cochains b n → Cochains b n,
    (∀ n x, H n (OrderHom.const _ 0) x = x) ∧
    (∀ n x i j h, (H n (OrderHom.const _ 1) x).val i j h = b) ∧
    ∀ n m (f : V m →o V n) t x, (H n t x).res f = H m (t.comp f) (x.res f)

def ContractibleVertices (g : G) : Prop :=
  ∃ H : ∀ n, (V n →o Fin 2) → (V n → ClassOf g) → (V n → ClassOf g),
    (∀ n x, H n (OrderHom.const _ 0) x = x) ∧
    (∀ n x i, (H n (OrderHom.const _ 1) x i).val = g) ∧
    ∀ n m (f : V m →o V n) t x, H n t x ∘ f = H m (t.comp f) (x ∘ f)

def Comparison (s : SectionN g) : Prop :=
  ∃ e : ∀ n, Borel g n ≃ (Model s n × (V n → ClassOf g)),
    (∀ n m (f : V m →o V n) x, e m (restrictBorel f x) =
      (((e n x).1).res f, (e n x).2 ∘ f)) ∧
    ∀ n (x : Total g n), (e n (Quot.mk Rotation x)).1.base = delta x.2

theorem main :
    (∀ (A : Type) (b : A), ContractibleEdges b) ∧
    (∀ n, Function.Surjective (@delta n)) ∧
    (∀ n (x y : ES n), delta x = delta y ↔
      ∃! r : CircleN n, ∀ i j h, y.val i j h + r.r i j h = x.val i j h) ∧
    ∀ (G : Type) [Group G] [Finite G] (g : G),
      Nonempty (SectionN g) ∧ ContractibleVertices g ∧ PathEndpoints g ∧
      (∀ n (z : BaseN n), Closed2 g (reduceN g z)) ∧
      ∀ s : SectionN g, (∀ n (q : QuotN s n), Closed2 g (omegaN q)) ∧ Comparison s := by sorry

end OMA.S_mo_354166_c2
