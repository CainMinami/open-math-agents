-- corrects: mo-77855
import Mathlib

/-!
# MathOverflow 77855 — Axiom of class collection

给出原题最后一问的肯定例子，采用带类的 IZF 的 Kripke 语义。
附加原则是双重否定相等的等价类为集合，以及以分离化的全集类为指标的选择。
一般推导只用 Separation、Collection 和这两条原则。另要求构造一个
满足全部这些条件且有不可判定原子命题的模型。这里不主张裸 IZF 可证。

各世界的对象是集合，转移可以合并对象。类和关系是任意持久谓词。
在某世界以上才定义的类可以在其上锥之外取空。等号在每个世界就是相等。
以下直接展开 Kripke 强迫条件，尤其蕴含、全称量词须考察所有后继世界。
-/
namespace OMA.S_mo_77855_c2

structure Model (W : Type) [Preorder W] where
  D : W → Type 1
  up : ∀ {w v : W}, w ≤ v → D w → D v
  ident : ∀ {w} (x : D w), up le_rfl x = x
  comp : ∀ {w v u} (h : w ≤ v) (k : v ≤ u) (x : D w),
    up k (up h x) = up (h.trans k) x
  mem : ∀ {w}, D w → D w → Prop
  mono : ∀ {w v} (h : w ≤ v) {x y : D w}, mem x y → mem (up h x) (up h y)

variable {W : Type} [Preorder W] (M : Model W)

def Persistent (P : ∀ w, M.D w → Prop) : Prop :=
  ∀ {w v} (h : w ≤ v) {x}, P w x → P v (M.up h x)

def RelationUp (R : ∀ w, M.D w → M.D w → Prop) : Prop :=
  ∀ {w v} (h : w ≤ v) {x y}, R w x y → R v (M.up h x) (M.up h y)

/-- 世界 w 强迫两个集合双重否定相等。 -/
def Near {w} (x y : M.D w) : Prop :=
  ∀ v (h : w ≤ v), ∃ (u : W) (k : v ≤ u), M.up (h.trans k) x = M.up (h.trans k) y

def Separation : Prop :=
  ∀ P, Persistent M P → ∀ w (a : M.D w), ∃ s : M.D w,
    ∀ v (h : w ≤ v) (x : M.D v), M.mem x (M.up h s) ↔ M.mem x (M.up h a) ∧ P v x

/-- 对部分关系表述普通集合 Collection，相当于先分离其定义域。 -/
def Collection : Prop :=
  ∀ R, RelationUp M R → ∀ w (a : M.D w), ∃ s : M.D w,
    ∀ v (h : w ≤ v) (x : M.D v), M.mem x (M.up h a) →
      (∃ y, R v x y) → ∃ y, M.mem y (M.up h s) ∧ R v x y

def SubsetAt {w} (x y : M.D w) : Prop :=
  ∀ v (h : w ≤ v) (z : M.D v), M.mem z (M.up h x) → M.mem z (M.up h y)

/-- 用自然数列给出空集、后继和由它们组成的无穷集，各条件在所有后继保持。 -/
def InfinityAt (w : W) : Prop :=
  ∃ (a : ℕ → M.D w) (s : M.D w), ∀ v (h : w ≤ v) (z : M.D v),
    (¬ M.mem z (M.up h (a 0))) ∧
    (∀ n, M.mem z (M.up h (a (n+1))) ↔ z = M.up h (a n) ∨ M.mem z (M.up h (a n))) ∧
    (M.mem z (M.up h s) ↔ ∃ n, M.up h (a n) = z)

structure IZF : Prop where
  ext : ∀ w (x y : M.D w), SubsetAt M x y → SubsetAt M y x → x = y
  empty : ∀ w, ∃ a : M.D w, ∀ v (h : w ≤ v) (z : M.D v), ¬ M.mem z (M.up h a)
  pair : ∀ w (x y : M.D w), ∃ a : M.D w, ∀ v (h : w ≤ v) (z : M.D v),
    M.mem z (M.up h a) ↔ z = M.up h x ∨ z = M.up h y
  union : ∀ w (x : M.D w), ∃ a : M.D w, ∀ v (h : w ≤ v) (z : M.D v),
    M.mem z (M.up h a) ↔ ∃ y, M.mem y (M.up h x) ∧ M.mem z y
  power : ∀ w (x : M.D w), ∃ a : M.D w, ∀ v (h : w ≤ v) (z : M.D v),
    M.mem z (M.up h a) ↔ SubsetAt M z (M.up h x)
  infinity : ∀ w, InfinityAt M w
  sep : Separation M
  coll : Collection M
  induction : ∀ P, Persistent M P → ∀ w,
    (∀ v, w ≤ v → ∀ x : M.D v,
      (∀ u (h : v ≤ u) (z : M.D u), M.mem z (M.up h x) → P u z) → P v x) →
    ∀ x : M.D w, P w x

def SmallEquivalenceClasses : Prop :=
  ∀ w (b : M.D w), ∃ s : M.D w, ∀ v (h : w ≤ v) (x : M.D v),
    M.mem x (M.up h s) ↔ Near M x (M.up h b)

/-- 仅对全集类模双重否定相等的商作选择。关系必须在指标上尊重该商，
选择函数须通过该商分解，且与世界转移交换。 -/
def SeparatedChoice : Prop :=
  ∀ R, RelationUp M R →
    (∀ w (x x' y : M.D w), Near M x x' → R w x y → R w x' y) →
    (∀ w (x : M.D w), ∃ y, R w x y) →
    ∃ f : ∀ w, M.D w → M.D w,
      (∀ w x, R w x (f w x)) ∧
      (∀ w (x y : M.D w), Near M x y → f w x = f w y) ∧
      (∀ w v (h : w ≤ v) x, M.up h (f w x) = f v (M.up h x))

/-- F 是类满射的图，定义域 A 和陪域 B 分别为其两个投影，故满射性内置。
取子类 C ⊆ A，分解映射为包含及 F 的限制。每条纤维必须恰由模型中的
一个集合表示，包括该集合在所有未来世界的成员。 -/
def ClassCollection : Prop :=
  ∀ F, RelationUp M F →
    (∀ w (a b c : M.D w), F w a b → F w a c → b = c) →
    ∃ C, Persistent M C ∧
      (∀ w a, C w a → ∃ b, F w a b) ∧
      (∀ w b, (∃ a, F w a b) → ∃ a, C w a ∧ F w a b) ∧
      (∀ w (b : M.D w), ∃ s : M.D w, ∀ v (h : w ≤ v) (a : M.D v),
        M.mem a (M.up h s) ↔ C v a ∧ F v a (M.up h b))

def UndecidedMembership : Prop :=
  ∃ (w v : W) (h : w ≤ v) (x y : M.D w), ¬ M.mem x y ∧ M.mem (M.up h x) (M.up h y)

theorem main :
    (∀ (I : Type) [Preorder I] (N : Model I),
      Separation N → Collection N → SmallEquivalenceClasses N → SeparatedChoice N → ClassCollection N) ∧
    (∃ N : Model Bool, IZF N ∧ SmallEquivalenceClasses N ∧ SeparatedChoice N ∧
      UndecidedMembership N ∧ ClassCollection N) := by sorry

end OMA.S_mo_77855_c2
