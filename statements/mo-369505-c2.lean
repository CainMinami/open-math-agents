-- corrects: mo-369505
import Mathlib

/-!
MathOverflow 369505, Representing iteration of a function in PA
https://mathoverflow.net/questions/369505

由一阶逻辑完备性，用在所有模型中成立来表述可证性。取一致理论各模型
的算术约化，得到非空的 Q 模型类 T。正面结论对任意这样的类都成立，
涵盖 PA 和递归语言中的一致递归扩张。构造只用 f 的可计算性，不依赖
已给的代表公式。所得纯算术公式在每个标准输入上甚至唯一确定输出。

原帖还问能否将给定的 φ 直接代入一个固定公式。这里严格保留原帖的
两个条件，尤其不要求 φ 在模型内单值。固定公式的二元谓词位置必然
满足 LocalOperator 的逐模型外延性。在允许的递归语言中加入一个自由
解释的零元谓词，就能排除所有这样的算子。
-/

namespace OMA.S_mo_369505_c2

/-- Robinson 算术的七条公理。 -/
structure Q where
  D : Type
  z : D
  s : D → D
  add : D → D → D
  mul : D → D → D
  nz : ∀ x, s x ≠ z
  inj : Function.Injective s
  pred : ∀ x, x = z ∨ ∃ y, x = s y
  az : ∀ x, add x z = x
  asuc : ∀ x y, add x (s y) = s (add x y)
  mz : ∀ x, mul x z = z
  msuc : ∀ x y, mul x (s y) = add (mul x y) x

def Q.num (M : Q) : ℕ → M.D
  | 0 => M.z
  | n+1 => M.s (M.num n)

inductive Term (n : ℕ) where
  | var (i : Fin n)
  | zero
  | succ (x : Term n)
  | add (x y : Term n)
  | mul (x y : Term n)

def Term.val {n : ℕ} (M : Q) (v : Fin n → M.D) : Term n → M.D
  | .var i => v i
  | .zero => M.z
  | .succ x => M.s (x.val M v)
  | .add x y => M.add (x.val M v) (y.val M v)
  | .mul x y => M.mul (x.val M v) (y.val M v)

/-- 有 n 个可用变量的一阶公式，A 索引附加的零元谓词。
sub 表示同时代入项，量词绑定变量 0，原有变量的编号递增。 -/
inductive Form (A : Type) : ℕ → Type where
  | eq {n} (x y : Term n) : Form A n
  | atom {n} (a : A) : Form A n
  | conj {n} (p q : Form A n) : Form A n
  | disj {n} (p q : Form A n) : Form A n
  | imp {n} (p q : Form A n) : Form A n
  | ex {n} (p : Form A (n+1)) : Form A n
  | all {n} (p : Form A (n+1)) : Form A n
  | sub {n k} (p : Form A k) (t : Fin k → Term n) : Form A n

def Form.eval {A : Type} (M : Q) (P : A → Prop) :
    {n : ℕ} → Form A n → (Fin n → M.D) → Prop
  | _, .eq x y, v => x.val M v = y.val M v
  | _, .atom a, _ => P a
  | _, .conj p q, v => p.eval M P v ∧ q.eval M P v
  | _, .disj p q, v => p.eval M P v ∨ q.eval M P v
  | _, .imp p q, v => p.eval M P v → q.eval M P v
  | _, .ex p, v => ∃ x, p.eval M P (Fin.cons x v)
  | _, .all p, v => ∀ x, p.eval M P (Fin.cons x v)
  | _, .sub p t, v => p.eval M P (fun i => (t i).val M v)

def Holds {A : Type} (p : Form A 2) (M : Q) (P : A → Prop) (x y : M.D) :=
  p.eval M P ![x,y]

def orbit (f : ℕ → ℕ) (m : ℕ) := f^[m] 0

/-- 原帖条件 (1) 和 (2)。附加的零元谓词可取任意解释。 -/
def Strong {A : Type} (T : Set Q) (p : Form A 2) (f : ℕ → ℕ) : Prop :=
  (∀ M ∈ T, ∀ (P : A → Prop) (x : M.D), ∃ y, Holds p M P x y) ∧
  ∀ m n, f m = n ↔ ∀ M ∈ T, ∀ P : A → Prop, Holds p M P (M.num m) (M.num n)

/-- 固定一阶公式模板必须满足的逐模型外延性。 -/
def LocalOperator (K : Form Unit 2 → Form Unit 2) : Prop :=
  ∀ (p q : Form Unit 2) (M : Q) (P : Unit → Prop),
    (∀ x y, Holds p M P x y ↔ Holds q M P x y) →
    ∀ x y, Holds (K p) M P x y ↔ Holds (K q) M P x y

theorem main :
    (∀ f : ℕ → ℕ, Computable f → ∃ p : Form Empty 2,
      (∀ T : Set Q, T.Nonempty → Strong T p (orbit f)) ∧ ∀ (M : Q) (P : Empty → Prop) (m : ℕ) (y : M.D),
        Holds p M P (M.num m) y ↔ M.num (orbit f m) = y) ∧
    ∀ T : Set Q, T.Nonempty → ¬ ∃ K : Form Unit 2 → Form Unit 2, LocalOperator K ∧
      ∀ (f : ℕ → ℕ) (p : Form Unit 2), Computable f → Strong T p f → Strong T (K p) (orbit f) := by
  sorry

end OMA.S_mo_369505_c2
