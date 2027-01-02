-- corrects: mo-510553
import Mathlib

/-!
# 二次半代数集的有限交判定
https://mathoverflow.net/questions/510553

每个集合用析取范式表示。原子为 q ≥ 0 或 q > 0，允许取负，因此也能表示
等式和补集。不同长度可用恒真原子或恒假分支补齐。系数为实数，计算模型
允许精确算术、比较和一元实根枚举。算法无需有界性、凸性或一般位置假设。

设 n 为维数，m 为集合数，每个集合有 b 个分支，每个分支有 k 个原子。
选定各集合的分支后，用两个共用坐标 s,t 和 st = 1 把严格约束改为
q ≥ s²。令 L 为 (st - 1)² 与各约束负部平方之和。考虑 ∑ᵢ zᵢ⁶ + 6uL，
其中 u 趋于正无穷。对 L 的每个活动集构造坐标乘法矩阵，取特征多项式
关于 u 的首项系数，枚举其根并回代。最坏情形的枚举成本很高。
-/

namespace OMA.S_mo_510553_c2
noncomputable section
open MvPolynomial

structure Atom (n : ℕ) where
  q : MvPolynomial (Fin n) ℝ
  deg : q.totalDegree ≤ 2
  strict : Bool

variable {n m b k : ℕ}

def Atom.holds (a : Atom n) (x : Fin n → ℝ) : Prop :=
  if a.strict then 0 < eval x a.q else 0 ≤ eval x a.q

instance holdsDec (a : Atom n) (x : Fin n → ℝ) : Decidable (a.holds x) := by
  unfold Atom.holds
  split <;> infer_instance

abbrev Input (n m b k : ℕ) := Fin m → Fin b → Fin k → Atom n

def region (A : Input n m b k) (i : Fin m) : Set (Fin n → ℝ) :=
  {x | ∃ j, ∀ l, (A i j l).holds x}

abbrev V (n : ℕ) := WithBot (WithBot (Fin n))
abbrev Q (n : ℕ) := MvPolynomial (V n) ℝ
abbrev orig (i : Fin n) : V n := some (some i)

def margin (n : ℕ) : V n := none
def reciprocal (n : ℕ) : V n := some none

def liftAtom (a : Atom n) : Q n :=
  rename orig a.q - (if a.strict then X (margin n) ^ 2 else 0)

def link (n : ℕ) : Q n := X (margin n) * X (reciprocal n) - 1

abbrev Idx (m k : ℕ) := Fin m × Fin k
def branch (A : Input n m b k) (d : Fin m → Fin b) (i : Idx m k) : Q n :=
  liftAtom (A i.1 (d i.1) i.2)

def piece (g : Idx m k → Q n) (a : Idx m k → Bool) : Q n :=
  link n ^ 2 + ∑ i, if a i then g i ^ 2 else 0

/- 每个指数取 0 到 4，矩阵阶数为 5^(n+2)，与约束条数无关。
   用临界方程 Xᵢ^5 = -u ∂ᵢp 反复降次。每次替换都严格降低总次数，
   以输入单项式的总次数作为递归深度上界。 -/
abbrev Mon (n : ℕ) := V n → Fin 5

def powers (d : Mon n) : V n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (d i).val)

def unitRow (d : V n →₀ ℕ) (e : Mon n) : Polynomial ℝ :=
  if powers e = d then 1 else 0

def row (p : Q n) : ℕ → (V n →₀ ℕ) → Mon n → Polynomial ℝ
  | 0, d, e => unitRow d e
  | r + 1, d, e =>
    let s := Finset.univ.filter fun i => 5 ≤ d i
    if h : s.Nonempty then
      let i := s.min' h
      let q := monomial (d - Finsupp.single i 5) 1 * pderiv i p
      (-Polynomial.X) * ∑ f ∈ q.support, Polynomial.C (coeff f q) * row p r f e
    else unitRow d e

def multMatrix (p : Q n) (j : V n) : Matrix (Mon n) (Mon n) (Polynomial ℝ) :=
  Matrix.of fun d =>
    let D := powers d + Finsupp.single j 1
    row p D.degree D

def eliminant (p : Q n) (j : V n) : Polynomial ℝ :=
  (Polynomial.Bivariate.swap (multMatrix p j).charpoly).leadingCoeff

def grid (p : Q n) : Finset (Fin n → ℝ) :=
  Fintype.piFinset fun j => (eliminant p (orig j)).roots.toFinset

def candidates (A : Input n m b k) : Finset (Fin n → ℝ) :=
  Finset.univ.biUnion fun d : Fin m → Fin b =>
    Finset.univ.biUnion fun a : Idx m k → Bool => grid (piece (branch A d) a)

def solve (A : Input n m b k) : Finset (Fin n → ℝ) :=
  (candidates A).filter fun x => ∀ i, ∃ j, ∀ l, (A i j l).holds x

theorem main : ∀ (n m b k : ℕ) (A : Input n m b k),
    ((solve A).Nonempty ↔ (⋂ i, region A i).Nonempty) ∧
    (∀ x ∈ solve A, x ∈ ⋂ i, region A i) ∧
    (∀ d a (j : Fin n),
      eliminant (piece (branch A d) a) (orig j) ≠ 0 ∧
      (eliminant (piece (branch A d) a) (orig j)).natDegree ≤ 5 ^ (n + 2)) ∧
    (candidates A).card ≤ b ^ m * 2 ^ (m * k) * (5 ^ (n + 2)) ^ n := by sorry

end
end OMA.S_mo_510553_c2
