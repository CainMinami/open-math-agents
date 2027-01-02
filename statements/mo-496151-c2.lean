-- corrects: mo-496151
import Mathlib

/-!
# 有限层非直谓公理与 Cantor 对角线
原题 https://mathoverflow.net/questions/496151

问题是所列的一阶公理是否相容。用模型存在性作答。另在任意模型中刻画
第 1 层，并考察原题的对角类。严格上界使空对象属于第 0 层，因此必须
区分第 1 层与包含空集的完整幂集。原公理未规定第 0 层的大小。

以下所有对象（包括类型、无序对、图和像集）都在同一个论域内。
level 仅为最初五个类型命名。变量用有限下标表示，0 为最新绑定的变量。
-/

namespace OMA.S_mo_496151_c2

structure World where
  D : Type
  mem : D → D → Prop
  tau : D → D
  lt : D → D → Prop
  level : Fin 5 → D

inductive Term (n : ℕ) where
  | var (i : Fin n)
  | typ (t : Term n)

inductive Form : ℕ → Type where
  | eq {n} (t u : Term n) : Form n
  | mem {n} (t u : Term n) : Form n
  | lt {n} (t u : Term n) : Form n
  | neg {n} (p : Form n) : Form n
  | disj {n} (p q : Form n) : Form n
  | ex {n} (p : Form (n+1)) : Form n

variable {n : ℕ}

def Term.plain : Term n → Prop
  | .var _ => True
  | .typ _ => False

def Form.plain {k : ℕ} : Form k → Prop
  | .eq t u | .mem t u => t.plain ∧ u.plain
  | .lt _ _ => False
  | .neg p | .ex p => p.plain
  | .disj p q => p.plain ∧ q.plain

def Term.val (M : World) (v : Fin n → M.D) : Term n → M.D
  | .var i => v i
  | .typ t => M.tau (t.val M v)

def Form.eval (M : World) (B : M.D → Prop) {k : ℕ} (v : Fin k → M.D) : Form k → Prop
  | .eq t u => t.val M v = u.val M v
  | .mem t u => M.mem (t.val M v) (u.val M v)
  | .lt t u => M.lt (t.val M v) (u.val M v)
  | .neg p => ¬ p.eval M B v
  | .disj p q => p.eval M B v ∨ q.eval M B v
  | .ex p => ∃ x, B x ∧ p.eval M B (Fin.cons x v)

namespace World

variable (M : World)

def le (a b : M.D) := M.lt a b ∨ a = b

def atLevel (i : Fin 5) (x : M.D) := M.tau x = M.level i

def nextType (a b : M.D) :=
  M.lt a b ∧ ∀ z, M.lt a (M.tau z) → M.le b (M.tau z)

def strictLimit (P : M.D → Prop) (a : M.D) :=
  M.tau a = a ∧ (∀ y, P y → M.lt (M.tau y) a) ∧
  ∀ z, (∀ y, P y → M.lt (M.tau y) (M.tau z)) → M.le a (M.tau z)

def represents (x : M.D) (P : M.D → Prop) := ∀ y, M.mem y x ↔ P y

def minimumScheme :=
  ∀ (k : ℕ) (p : Form (k+1)) (v : Fin k → M.D),
    let P := fun y => p.eval M (fun _ => True) (Fin.cons y v)
    (∃ y, P y) → ∃ x, P x ∧ ∀ y, P y → M.le (M.tau x) (M.tau y)

def comprehension :=
  ∀ (k : ℕ) (p : Form (k+1)) (v : Fin k → M.D) (a : M.D),
    let B := fun y => M.lt (M.tau y) a
    let P := fun y => p.eval M B (Fin.cons y v)
    p.plain → (∀ i, B (v i)) → M.strictLimit P a → ∃ x, M.represents x P

def pair (p x y : M.D) := M.represents p (fun z => z = x ∨ z = y)

def edge (f x y : M.D) :=
  M.atLevel 1 x ∧ M.atLevel 0 y ∧ ∃ p, M.mem p f ∧ M.pair p x y

def bij10 (f : M.D) :=
  (∀ p, M.mem p f → ∃ x y, M.atLevel 1 x ∧ M.atLevel 0 y ∧ M.pair p x y) ∧
  (∀ x, M.atLevel 1 x → ∃! y, M.edge f x y) ∧
  (∀ y, M.atLevel 0 y → ∃! x, M.edge f x y)

/-- 关系像自动限制到定义域。二次成像收集各成员的像集。 -/
def imageOf (f x z : M.D) :=
  M.represents z (fun b => ∃ a, M.mem a x ∧ M.edge f a b)

def imaging :=
  ∀ f, M.bij10 f → ∀ x, M.lt (M.tau x) (M.level 4) →
    (∃ z, M.imageOf f x z) ∧
    (∃ z, M.represents z (fun a => ∃ b, M.mem b x ∧ M.edge f a b)) ∧
    (∃ z, M.represents z (fun w => ∃ y, M.mem y x ∧ M.imageOf f y w))

structure Satisfies : Prop where
  ext : ∀ x y : M.D, (∃ z, M.mem z x) → (∀ z, M.mem z x ↔ M.mem z y) → x = y
  idem : ∀ x, M.tau (M.tau x) = M.tau x
  irrefl : ∀ x, ¬ M.lt (M.tau x) (M.tau x)
  trans : ∀ x y z, M.lt (M.tau x) (M.tau y) → M.lt (M.tau y) (M.tau z) →
    M.lt (M.tau x) (M.tau z)
  minimum : M.minimumScheme
  rank : ∀ x, M.strictLimit (fun y => M.mem y x) (M.tau x)
  named : ∀ i, M.tau (M.level i) = M.level i
  bottom : ∀ x, M.le (M.level 0) (M.tau x)
  steps : ∀ i : Fin 4, M.nextType (M.level i.castSucc) (M.level i.succ)
  pred : M.comprehension
  unions : ∀ x, M.lt (M.tau x) (M.level 4) →
    ∃ z, M.represents z (fun a => ∃ b, M.mem b x ∧ M.mem a b)
  bijection : ∃ f, M.bij10 f
  images : M.imaging

def diagonal (f y : M.D) := ∃ x, M.edge f x y ∧ ¬ M.mem y x

/-- 见证模型中所有自然数层都存在，且每一层 Tₙ 本身也由对象表示。 -/
def hierarchy :=
  ∃ t : ℕ → M.D, (∀ i, t (i : Fin 5).val = M.level i) ∧
    (∀ n, M.tau (t n) = t n) ∧ (∀ n, M.nextType (t n) (t (n+1))) ∧
    (∀ x, ∃ n, M.tau x = t n) ∧ (∀ n, ∃ z, M.represents z (fun y => M.tau y = t n))

end World

/-- 原系统有包含全部自然数层的无限模型。任意模型的第一层恰由内部非空底层子集组成。
若底层有两个不同对象，底层必无限，且对任意所述双射，对角类非空但无代表。 -/
theorem main :
    (∃ M : World, Infinite M.D ∧ M.Satisfies ∧ M.hierarchy) ∧
    ∀ M : World, M.Satisfies →
      (∀ x, M.atLevel 1 x ↔ (∃ y, M.mem y x) ∧ (∀ y, M.mem y x → M.atLevel 0 y)) ∧
      ((∃ a b, M.atLevel 0 a ∧ M.atLevel 0 b ∧ a ≠ b) →
        Set.Infinite {a | M.atLevel 0 a} ∧
        ∀ f, M.bij10 f → (∃ y, M.diagonal f y) ∧ ¬ ∃ x, M.represents x (M.diagonal f)) := by sorry

end OMA.S_mo_496151_c2
