-- corrects: mo-230576
import Mathlib

namespace OMA.S_mo_230576_c2

open Order

/-!
# Locale 映射的相对局部紧性

原题 https://mathoverflow.net/questions/230576 和 Simon Henry 的回答 230663。
下文使用原题的第一个定义，即 Sh(Y) 内部的局部紧性。具体采用开集站点上的
Kripke–Joyal 语义，参见 S. Niefield, *Exponentiable morphisms: posets,
spaces, locales, and Grothendieck toposes*, §5，尤其是 Theorem 5.3 之前的说明。

M 和 L 分别是 Y 和 X 的开集 frame，f 是逆像。内部 frame 在 U 上的截面是
x ≤ f U，限制到 V ≤ U 是 x ⊓ f V。I V 是理想在 V 上的截面集合。
内部联取用逐段运算，内部并须取所有更小开集上的局部截面之并。
这保留了开映射特例中的单个全局理想无法记录的信息。
-/

variable {M L P : Type} [Frame M] [Frame L] [Frame P]

/-- U 上的内部理想。只读取 V ≤ U 的分量。最后一条是子层的局部成员条件。 -/
structure IdealOver (f : FrameHom M L) (U : M) (I : M → Set L) : Prop where
  bound : ∀ {V x}, V ≤ U → x ∈ I V → x ≤ f V
  zero : ∀ {V}, V ≤ U → ⊥ ∈ I V
  lower : ∀ {V x y}, V ≤ U → x ≤ y → y ∈ I V → x ∈ I V
  join : ∀ {V x y}, V ≤ U → x ∈ I V → y ∈ I V → x ⊔ y ∈ I V
  restrict : ∀ {V W x}, V ≤ U → W ≤ V → x ∈ I V → x ⊓ f W ∈ I W
  glue : ∀ {V x} (S : Set M), V ≤ U → x ≤ f V → sSup S = V →
    (∀ W ∈ S, x ⊓ f W ∈ I W) → x ∈ I V

/-- 在 V 上对一族局部截面取并。 -/
def sectionJoin (V : M) (C : M → Set L) : L :=
  sSup {x | ∃ T, T ≤ V ∧ x ∈ C T}

/-- W 强制 a 远小于 b 的限制。全称量词和蕴含要在每个 V ≤ W 上检验。 -/
def WayBelowAt (f : FrameHom M L) (W : M) (a b : L) : Prop :=
  ∀ V, V ≤ W → ∀ I : M → Set L, IdealOver f V I →
    b ⊓ f V ≤ sectionJoin V I → a ⊓ f V ∈ I V

/-- Sh(Y) 强制每个开集都是远小于它的开集之并，逐个 U 和截面 b 表述。 -/
def IsRelLocallyCompact (f : FrameHom M L) : Prop :=
  ∀ U b, b ≤ f U →
    b = sSup {a | a ≤ b ∧ ∃ W, W ≤ U ∧ a ≤ f W ∧ WayBelowAt f W a b}

/-!
外部覆盖判据。C T 给出定义域为 T 的一批开集，不要求限制、粘合或理想性质。
好的小块 R 上能选有限多个定义域包含 R 的成员覆盖 a 在 R 上的限制。
-/

def patches (f : FrameHom M L) (V : M) (C : M → Set L) (a : L) : Set M :=
  {R | R ≤ V ∧ ∃ F : Set L, F.Finite ∧
    (∀ x ∈ F, ∃ T, R ≤ T ∧ T ≤ V ∧ x ∈ C T) ∧ a ⊓ f R ≤ sSup F}

def CoverTest (f : FrameHom M L) (W : M) (a b : L) : Prop :=
  ∀ V, V ≤ W → ∀ C : M → Set L, (∀ T, T ≤ V → ∀ x ∈ C T, x ≤ f T) →
    b ⊓ f V ≤ sectionJoin V C → V ≤ sSup (patches f V C a)

/-- 有限 frame 的检验只涉及序、二元格运算和严格下集之并。 -/
def FiniteTest (f : FrameHom M L) : Prop :=
  ∀ a : L, SupIrred a → ∃ W, a ≤ f W ∧
    ∀ V, V ≤ W → SupIrred V → ∀ c : L,
      a ⊓ f V ≤ c ⊔ f (sSup (Set.Iio V)) → a ⊓ f V ≤ c

/-- 与像不交的最大开集，即像的闭包的开补。 -/
def exterior (f : FrameHom M L) : M := sSup {u | f u = ⊥}

/-- 对包含映射，在开邻域 u 内闭。限制到 u 后，逆像的核仅由杀掉开补产生。 -/
def LocallyClosed (f : FrameHom M L) : Prop :=
  ∃ u, f u = ⊤ ∧ ∀ x y, f x ≤ f y → u ⊓ x ≤ y ⊔ exterior f

/-- P 是两个 L 的 frame 余积，l、r 是投影的逆像，d 是对角线的逆像。 -/
structure LocaleSquare (l r : FrameHom L P) (d : FrameHom P L) : Prop where
  left : ∀ x, d (l x) = x
  right : ∀ x, d (r x) = x
  universal : ∀ {B : Type} [Frame B] (g h : FrameHom L B),
    ∃! k : FrameHom P B, (∀ x, k (l x) = g x) ∧ (∀ x, k (r x) = h x)

/-- u 的对角线在 u × u 内闭。c 是这个正方形内的开补，
在它的补上比较开集等价于比较对角逆像。 -/
def HausdorffOpen (l r : FrameHom L P) (d : FrameHom P L) (u : L) : Prop :=
  ∃ c, c ≤ l u ⊓ r u ∧ d c = ⊥ ∧
    ∀ x y, x ≤ l u ⊓ r u → y ≤ l u ⊓ r u → d x ≤ d y → x ≤ y ⊔ c

def LocallyHausdorff (l r : FrameHom L P) (d : FrameHom P L) : Prop :=
  sSup {u | HausdorffOpen l r d u} = ⊤

/-- 一般覆盖判据、有限判据、子 locale 判据，以及一般和有限对角线。
有限 frame 表示离散 locale 当且仅当每个元素都有补。 -/
theorem main :
    (∀ {M L : Type} [Frame M] [Frame L] (f : FrameHom M L),
      IsRelLocallyCompact f ↔
        ∀ b : L, b = sSup {a | a ≤ b ∧ ∃ W, a ≤ f W ∧ CoverTest f W a b}) ∧
    (∀ {M L : Type} [Frame M] [Frame L] [Finite M] [Finite L] (f : FrameHom M L),
      IsRelLocallyCompact f ↔ FiniteTest f) ∧
    (∀ {M L : Type} [Frame M] [Frame L] (f : FrameHom M L), Function.Surjective f →
      (IsRelLocallyCompact f ↔ LocallyClosed f)) ∧
    (∀ {L P : Type} [Frame L] [Frame P] (l r : FrameHom L P) (d : FrameHom P L),
      LocaleSquare l r d →
        (IsRelLocallyCompact d ↔ LocallyHausdorff l r d) ∧
        (Finite L → (IsRelLocallyCompact d ↔ ∀ a : L, a ⊔ aᶜ = ⊤))) := by sorry

end OMA.S_mo_230576_c2
