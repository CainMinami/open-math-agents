-- corrects: mo-319686
import Mathlib

/-!
# 欧几里得证明所需的算术片段

原题 https://mathoverflow.net/questions/319686 （David Roberts）。
参见 Emil Jeřábek 对 https://mathoverflow.net/questions/75995 的解答。

采用一阶语义，量化于包括非标准模型在内的所有小模型。考察把欧几里得
构造用于任意上界 n 的证明。先取一个被所有不超过 n 的素数整除的正数 m
（素数的积就可以），再取 m + 1 的素因子。

有界归纳加全指数函数 IΔ₀(exp) 足以完成构造并推出素数无界。
单独的 IΔ₀ 甚至不能保证第一步的正公倍数存在。这个下界针对该证明方法，
不对 IΔ₀ 中能否用别的方法证明素数无界作断言。
-/

namespace OMA.S_mo_319686_c2

/-- 算术项。普通算术中把额外的二元符号解释为恒零，因而可以直接消去。 -/
inductive Tm where
  | var (i : ℕ)
  | zero
  | one
  | add (a b : Tm)
  | mul (a b : Tm)
  | exp (a b : Tm)

/-- 有界公式。量词的界在引入新变量之前求值，新的变量编号为 0。 -/
inductive BF where
  | eq (a b : Tm)
  | lt (a b : Tm)
  | neg (p : BF)
  | conj (p q : BF)
  | imp (p q : BF)
  | ex (bound : Tm) (p : BF)
  | all (bound : Tm) (p : BF)

def push {M : Type} (x : M) (v : ℕ → M) : ℕ → M
  | 0 => x
  | i + 1 => v i

variable {M : Type} [CommSemiring M]

def Tm.eval (E : M → M → M) (v : ℕ → M) : Tm → M
  | .var i => v i
  | .zero => 0
  | .one => 1
  | .add a b => a.eval E v + b.eval E v
  | .mul a b => a.eval E v * b.eval E v
  | .exp a b => E (a.eval E v) (b.eval E v)

variable [LinearOrder M]

def BF.holds (E : M → M → M) (v : ℕ → M) : BF → Prop
  | .eq a b => a.eval E v = b.eval E v
  | .lt a b => a.eval E v < b.eval E v
  | .neg p => ¬ p.holds E v
  | .conj p q => p.holds E v ∧ q.holds E v
  | .imp p q => p.holds E v → q.holds E v
  | .ex t p => ∃ x ≤ t.eval E v, p.holds E (push x v)
  | .all t p => ∀ x ≤ t.eval E v, p.holds E (push x v)

/-- 离散有序半环的非负部分，序与加法差相容。 -/
def DiscreteNat (M : Type) [CommSemiring M] [LinearOrder M] : Prop :=
  (∀ x : M, 0 ≤ x) ∧ (∀ x y : M, x < y → x + 1 ≤ y) ∧
  (∀ x y : M, x ≤ y → ∃ z, y = x + z)

/-- 带参数的有界归纳模式，采用等价的最小数原理。 -/
def BoundedInduction (E : M → M → M) : Prop :=
  ∀ (p : BF) (v : ℕ → M), (∃ x, p.holds E (push x v)) →
    ∃ x, p.holds E (push x v) ∧ ∀ y, p.holds E (push y v) → x ≤ y

def IsPrime (p : M) : Prop :=
  1 < p ∧ ∀ d : M, d ∣ p → d = 1 ∨ d = p

def PrimeMultiple (n m : M) : Prop :=
  0 < m ∧ ∀ d ≤ n, IsPrime d → d ∣ m

theorem main :
    (∀ (M : Type) [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M],
      DiscreteNat M → ∀ E : M → M → M,
      (∀ a, E a 0 = 1) → (∀ a b, E a (b + 1) = E a b * a) →
      BoundedInduction E →
      ∀ n : M, ∃ m : M, PrimeMultiple n m ∧ ∃ p : M, IsPrime p ∧ n < p ∧ p ∣ m + 1) ∧
    ¬ (∀ (M : Type) [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M],
      DiscreteNat M → BoundedInduction (fun _ _ : M => 0) →
      ∀ n : M, ∃ m : M, PrimeMultiple n m) := by
  sorry

end OMA.S_mo_319686_c2
