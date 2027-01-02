-- corrects: mo-488075
import Mathlib

namespace OMA.S_mo_488075_c2

noncomputable section

/-- 等变上同调的多项式表示中非常数单项式的指数向量。 -/
abbrev Mon (r : ℕ) := {m : Fin r → ℕ // m ≠ 0}

variable {r : ℕ}

def times (a b : Mon r) : Mon r :=
  ⟨a.val + b.val, by
    intro h
    apply a.property
    funext i
    have e : a.val i + b.val i = 0 := congrFun h i
    exact (Nat.add_eq_zero_iff.mp e).1⟩

def weight (d : Fin r → ℕ) (a : Mon r) : ℕ :=
  ∑ i, 2 * d i * a.val i

inductive Tail (r : ℕ) where
  | nil
  | cut (a : Mon r) (t : Tail r)
  | inner (a : Mon r) (t : Tail r)

abbrev Word (r : ℕ) := Mon r × Tail r

def front (s : Mon r → Tail r → Tail r) (a : Mon r) (x : Word r) : Word r :=
  (a, s x.1 x.2)

def merge (a : Mon r) (x : Word r) : Word r := (times a x.1, x.2)

variable (K : Type) [Field K]

abbrev Chains (r : ℕ) := Word r →₀ K
abbrev Polys (r : ℕ) := Mon r →₀ K

def term {X : Type} (x : X) : X →₀ K := Finsupp.single x 1

def liftBasis {X Y : Type} (f : X → Y) : (X →₀ K) →ₗ[K] (Y →₀ K) :=
  Finsupp.linearCombination K (fun x => term K (f x))

def boundary : Mon r → Tail r → Chains K r
  | _, .nil => 0
  | a, .cut b t => liftBasis K (front Tail.cut a) (boundary b t)
  | a, .inner b t => term K (a, Tail.cut b t) - term K (times a b, t) -
      liftBasis K (front Tail.inner a) (boundary b t)

def D : Chains K r →ₗ[K] Chains K r :=
  Finsupp.linearCombination K (fun x => boundary K x.1 x.2)

def deg : Tail r → ℕ
  | .nil => 0
  | .cut _ t => deg t
  | .inner _ t => deg t + 1

def tailWeight (d : Fin r → ℕ) : Tail r → ℕ
  | .nil => 0
  | .cut a t | .inner a t => weight d a + tailWeight d t

def wt (d : Fin r → ℕ) (x : Word r) := weight d x.1 + tailWeight d x.2

def appendTail (y : Word r) : Tail r → Tail r
  | .nil => .cut y.1 y.2
  | .cut b t => .cut b (appendTail y t)
  | .inner b t => .inner b (appendTail y t)

def concat (x y : Word r) : Word r := (x.1, appendTail y x.2)

/-- 将基上的乘法双线性延拓。 -/
def product {X : Type} (f : X → X → X) :
    (X →₀ K) →ₗ[K] (X →₀ K) →ₗ[K] (X →₀ K) :=
  Finsupp.linearCombination K (fun a => liftBasis K (f a))

/-- bar–cobar 余单位将含长度大于一的块的字映为零。 -/
def evalWord : Mon r → Tail r → Polys K r
  | a, .nil => term K a
  | a, .cut b t => evalWord (times a b) t
  | _, .inner _ _ => 0

def counit : Chains K r →ₗ[K] Polys K r :=
  Finsupp.linearCombination K (fun x => evalWord K x.1 x.2)

def incl : Polys K r →ₗ[K] Chains K r :=
  liftBasis K (fun a => (a, Tail.nil))

/-- 用基向量的像的支集表示内部权不变且同调次数平移 n。 -/
def shift (d : Fin r → ℕ) (n : ℤ) (f : Chains K r →ₗ[K] Chains K r) : Prop :=
  ∀ x, ∀ y ∈ (f (term K x)).support, wt d y = wt d x ∧ (deg y.2 : ℤ) = deg x.2 + n

/-!
约化 bar 上链代数。Bar 为一个非空块，首字母单列。上链按块长分次，
用全部函数表示各次的直积。δ 合并相邻字母，cup 按所有非平凡切分卷积。
-/
abbrev Bar (r : ℕ) := Mon r × List (Mon r)
abbrev Cochain (r : ℕ) := Bar r → K

variable {K}

def pre (a : Mon r) (f : Cochain K r) : Cochain K r :=
  fun x => f (a, x.1 :: x.2)

def deltaAux : Cochain K r → Mon r → List (Mon r) → K
  | _, _, [] => 0
  | f, a, b :: t => - f (times a b, t) - deltaAux (pre a f) b t

def delta (f : Cochain K r) : Cochain K r := fun x => deltaAux f x.1 x.2

def cupAux : Cochain K r → Cochain K r → Mon r → List (Mon r) → K
  | _, _, _, [] => 0
  | f, g, a, b :: t => f (a, []) * g (b, t) + cupAux (pre a f) g b t

def cup (f g : Cochain K r) : Cochain K r := fun x => cupAux f g x.1 x.2

def parity (f : Cochain K r) : Cochain K r :=
  fun x => (-1 : K) ^ (x.2.length + 1) * f x

def inside : List (Mon r) → Tail r
  | [] => .nil
  | b :: t => .inner b (inside t)

def generator (x : Bar r) : Word r := (x.1, inside x.2)

/-- 在单块上与上链配对，其余块数取零。 -/
def oneBlock : Cochain K r → Mon r → Tail r → K
  | f, a, .nil => f (a, [])
  | _, _, .cut _ _ => 0
  | f, a, .inner b t => oneBlock (pre a f) b t

/-- 在两个块上配对，含第一块退悬次数给出的符号。 -/
def twoBlocks : Cochain K r → Cochain K r → Mon r → Tail r → K
  | _, _, _, .nil => 0
  | f, g, a, .cut b t => f (a, []) * oneBlock g b t
  | f, g, a, .inner b t => - twoBlocks (pre a f) g b t

def pairOne (f : Cochain K r) : Chains K r →ₗ[K] K :=
  Finsupp.linearCombination K (fun x => oneBlock f x.1 x.2)

def pairTwo (f g : Cochain K r) : Chains K r →ₗ[K] K :=
  Finsupp.linearCombination K (fun x => twoBlocks f g x.1 x.2)

variable (K)

/-- 对偶上链代数的运算以及它们与 cobar 微分之间的转置关系。 -/
def BarDuality (r : ℕ) : Prop :=
  (∀ f : Cochain K r, delta (delta f) = 0) ∧
  (∀ f g h : Cochain K r, cup (cup f g) h = cup f (cup g h)) ∧
  (∀ f g : Cochain K r, delta (cup f g) = cup (delta f) g + cup (parity f) (delta g)) ∧
  (∀ (f g : Cochain K r) (x : Bar r),
    pairOne f (D K (term K (generator x))) = delta f x ∧
    pairTwo f g (D K (term K (generator x))) = cup f g x)

def barWt (d : Fin r → ℕ) (x : Bar r) := wt d (generator x)

def concentrated (d : Fin r → ℕ) (p w : ℕ) (f : Cochain K r) : Prop :=
  ∀ x, f x ≠ 0 → x.2.length + 1 = p ∧ barWt d x = w

/-- 逐权有限的 bar 模型，微分和杯积在对偶上保持相应的二重分次。 -/
def GradedDual (d : Fin r → ℕ) : Prop :=
  (∀ n, Set.Finite {x : Bar r | barWt d x ≤ n}) ∧
  (∀ p w f, concentrated K d p w f → concentrated K d (p + 1) w (delta f)) ∧
  (∀ p w q v f g, concentrated K d p w f → concentrated K d q v g →
    concentrated K d (p + q) (w + v) (cup f g))

/-!
# MathOverflow 488075 — 以 bar–cobar 对偶恢复加权多项式代数

采用原题给出的多项式表示，K 可取 ℚ̄_ℓ，变量 i 的权为 2dᵢ。对任意域和任意
正整数列证明，因而无需对 Weyl 群的次数加互异性或相等性假设。

使用增广代数的约化记号。Polys 是 A 的增广理想，乘法为指数相加。补回标量
直和项时，余单位和截面在标量上都是恒等，微分和同伦在标量上都是零。

对偶对象取约化 bar 余代数 BA。它的分次对偶是计算 Ext_A(K,K) 的 bar 上链代数。
Word 是 ΩBA 的非空基字。inner 表示同一 bar 块内的相邻字母，cut 表示两个块
的张量积。每块经一次退悬，故同调次数 deg 等于 inner 的个数。D 在每个 inner
处分别做去拼接与多项式乘法，两者相减，符号由左侧 inner 个数决定。所有变量
的内部次数为偶数，不引入额外符号。

结论是乘法相容的余单位 ΩBA → A 为拟同构，并给出保权的链同伦逆。
这是 Loday–Vallette, Algebraic Operads, Corollary 2.3.2 的代数一侧。
-/
theorem main :
    ∀ (K : Type) [Field K] (r : ℕ) (d : Fin r → ℕ), (∀ i, 0 < d i) →
    BarDuality K r ∧ GradedDual K d ∧
    (∀ x y z : Word r, concat (concat x y) z = concat x (concat y z)) ∧
    (∀ x y : Word r, wt d (concat x y) = wt d x + wt d y ∧
      deg (concat x y).2 = deg x.2 + deg y.2) ∧
    (∀ x : Chains K r, D K (D K x) = 0) ∧
    shift K d (-1) (D K) ∧
    (∀ x y : Word r, D K (term K (concat x y)) =
      product K concat (D K (term K x)) (term K y) +
      ((-1 : K) ^ deg x.2) • product K concat (term K x) (D K (term K y))) ∧
    (∀ x y : Chains K r, counit K (product K concat x y) =
      product K times (counit K x) (counit K y)) ∧
    (∀ x : Word r, ∀ a ∈ (counit K (term K x)).support, weight d a = wt d x ∧ deg x.2 = 0) ∧
    (∀ x : Chains K r, counit K (D K x) = 0) ∧
    (∀ p : Polys K r, D K (incl K p) = 0 ∧ counit K (incl K p) = p) ∧
    ∃ H : Chains K r →ₗ[K] Chains K r, shift K d 1 H ∧
      ∀ x, D K (H x) + H (D K x) = x - incl K (counit K x) := by sorry

end
end OMA.S_mo_488075_c2
