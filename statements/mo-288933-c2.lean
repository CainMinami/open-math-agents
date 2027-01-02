-- corrects: mo-288933
import Mathlib

/-!
# PA 独立句与易判定句的比例
原题 https://mathoverflow.net/questions/288933

采用评审提出的有限变量表约定。对每个固定的 k，使用 k 个可复用的变量名，
允许任意量词嵌套与遮蔽。每个变量出现（包括量词后的名字）均占一个符号。
只限制被计数的句子，证明所用的语言和归纳模式不受 k 限制。
按一阶逻辑完备性，用在所有模型中成立表述可证性。PA⁻ 采用离散线序交换环
的非负部分，PA 再加入完整的一阶归纳模式。

奇偶性和多项式模型见原帖的回答。固定长度填充的思路亦见
https://mathoverflow.net/a/450792 。这里只需证明比例不趋于零，
无需假定句子计数有精确的渐近公式。
-/

namespace OMA.S_mo_288933_c2

open Filter Topology

inductive Term
  | var : ℕ → Term
  | zero | one
  | succ : Term → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term

inductive Formula
  | eq : Term → Term → Formula
  | lt : Term → Term → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | iff : Formula → Formula → Formula
  | all : ℕ → Formula → Formula
  | ex : ℕ → Formula → Formula

/-- 前缀记法。0 至 13 表示固定符号，14+i 表示变量 i。 -/
def Term.code : Term → List ℕ
  | .var i => [14 + i]
  | .zero => [0]
  | .one => [1]
  | .succ t => 2 :: t.code
  | .add t u => 3 :: (t.code ++ u.code)
  | .mul t u => 4 :: (t.code ++ u.code)

def Formula.code : Formula → List ℕ
  | .eq t u => 5 :: (t.code ++ u.code)
  | .lt t u => 6 :: (t.code ++ u.code)
  | .neg p => 7 :: p.code
  | .conj p q => 8 :: (p.code ++ q.code)
  | .disj p q => 9 :: (p.code ++ q.code)
  | .imp p q => 10 :: (p.code ++ q.code)
  | .iff p q => 11 :: (p.code ++ q.code)
  | .all i p => 12 :: (14 + i) :: p.code
  | .ex i p => 13 :: (14 + i) :: p.code

def Term.free : Term → Finset ℕ
  | .var i => {i}
  | .zero | .one => ∅
  | .succ t => t.free
  | .add t u | .mul t u => t.free ∪ u.free

def Formula.free : Formula → Finset ℕ
  | .eq t u | .lt t u => t.free ∪ u.free
  | .neg p => p.free
  | .conj p q | .disj p q | .imp p q | .iff p q => p.free ∪ q.free
  | .all i p | .ex i p => p.free.erase i

def S (k n : ℕ) : Set Formula :=
  {p | p.free = ∅ ∧ (∀ a ∈ p.code, a < 14 + k) ∧ p.code.length ≤ n}

variable {R : Type} [CommRing R]

/-- 离散线序交换环的严格正锥。其非负部分给出 PA⁻ 的模型。 -/
def DiscreteCone (P : R → Prop) : Prop :=
  ¬ P 0 ∧ P 1 ∧
  (∀ x, P x ∨ x = 0 ∨ P (-x)) ∧
  (∀ x y, P x → P y → P (x + y)) ∧
  (∀ x y, P x → P y → P (x * y)) ∧
  (∀ x, P x → x = 1 ∨ P (x - 1))

def InDomain (P : R → Prop) (x : R) : Prop := x = 0 ∨ P x

def Term.val (v : ℕ → R) : Term → R
  | .var i => v i
  | .zero => 0
  | .one => 1
  | .succ t => t.val v + 1
  | .add t u => t.val v + u.val v
  | .mul t u => t.val v * u.val v

def Formula.Holds (P : R → Prop) (v : ℕ → R) : Formula → Prop
  | .eq t u => t.val v = u.val v
  | .lt t u => P (u.val v - t.val v)
  | .neg p => ¬ p.Holds P v
  | .conj p q => p.Holds P v ∧ q.Holds P v
  | .disj p q => p.Holds P v ∨ q.Holds P v
  | .imp p q => p.Holds P v → q.Holds P v
  | .iff p q => p.Holds P v ↔ q.Holds P v
  | .all i p => ∀ x, InDomain P x → p.Holds P (Function.update v i x)
  | .ex i p => ∃ x, InDomain P x ∧ p.Holds P (Function.update v i x)

/-- 带任意参数的完整一阶归纳模式。 -/
def InductionScheme (P : R → Prop) : Prop :=
  ∀ (p : Formula) (v : ℕ → R) (i : ℕ), (∀ j, InDomain P (v j)) →
    p.Holds P (Function.update v i 0) →
    (∀ x, InDomain P x → p.Holds P (Function.update v i x) →
      p.Holds P (Function.update v i (x + 1))) →
    ∀ x, InDomain P x → p.Holds P (Function.update v i x)

/-- 对闭句使用模型论后承。false 对应 PA⁻，true 对应 PA。 -/
def Proves (withInduction : Bool) (p : Formula) : Prop :=
  ∀ (A : Type) [CommRing A] (P : A → Prop), DiscreteCone P →
    (withInduction = true → InductionScheme P) → p.Holds P (fun _ => 0)

def Decides (withInduction : Bool) (p : Formula) : Prop :=
  Proves withInduction p ∨ Proves withInduction (.neg p)

def I (k n : ℕ) : Set Formula := {p | p ∈ S k n ∧ ¬ Decides true p}

def E (k n : ℕ) : Set Formula := {p | p ∈ S k n ∧ Decides false p}

/-- 两种比例的分母有限且最终为正。第一个极限成立当且仅当 PA 判定该
变量表下的每个闭句。第二个极限在每个至少有两个变量名的有限表下均不成立。 -/
theorem main : ∀ k : ℕ, 2 ≤ k →
    (∀ n, (S k n).Finite ∧ (3 ≤ n → 0 < (S k n).ncard)) ∧
    (Tendsto (fun n => ((I k n).ncard : ℝ) / (S k n).ncard) atTop (𝓝 0) ↔
      ∀ m, ∀ p ∈ S k m, Decides true p) ∧
    ¬ Tendsto (fun n => (((I k n).ncard : ℝ) + (E k n).ncard) / (S k n).ncard)
        atTop (𝓝 1) := by sorry

end OMA.S_mo_288933_c2
