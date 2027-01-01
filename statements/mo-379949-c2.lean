-- corrects: mo-379949
import Mathlib

namespace OMA.S_mo_379949_c2
open Matrix
noncomputable section

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
variable {m n k : ℕ}

def IsMoorePenrose (A : Mat m n) (X : Mat n m) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧ (A * X)ᴴ = A * X ∧ (X * A)ᴴ = X * A

/-! 精确复数运算模型。每次加减、乘、取逆、共轭和零测试各计一步。
矩阵乘法从零开始累加。每个中间结果只计算一次。 -/
abbrev Counted (α : Type) := α × ℕ

def bindCost {α β : Type} (a : Counted α) (f : α → Counted β) : Counted β :=
  let b := f a.1
  (b.1, a.2 + b.2)

def prodCost (A : Mat m k) (B : Mat k n) : Counted (Mat m n) :=
  (A * B, 2*m*k*n)

def subCost (A B : Mat m n) : Counted (Mat m n) := (A - B, m*n)
def addCost (A B : Mat m n) : Counted (Mat m n) := (A + B, m*n)
def adjCost (A : Mat m n) : Counted (Mat n m) := (Aᴴ, m*n)

def dual (u : Mat m 1) : Counted (Mat 1 m) :=
  bindCost (adjCost u) fun a =>
  bindCost (prodCost a u) fun d =>
  bindCost (a := (d⁻¹, 1)) fun s =>
  prodCost s a

def basisCol (j : Fin n) : Mat n 1 := Matrix.of fun i _ => if i = j then 1 else 0

/-- 扫描所有列，每个元素做一次零测试，取首个非零列。 -/
def pivot (A : Mat m n) : Option (Fin n) := by
  classical
  let S := Finset.univ.filter fun j => A.col j ≠ 0
  exact if h : S.Nonempty then some (S.min' h) else none

def solve : ℕ → Mat m n → Counted (Mat n m)
  | 0, _ => (0, 0)
  | fuel + 1, A =>
    bindCost (pivot A, m*n) fun p =>
    match p with
    | none => (0, 0)
    | some j =>
      bindCost (prodCost A (basisCol j)) fun u =>
      bindCost (dual u) fun h =>
      bindCost (prodCost h A) fun v =>
      bindCost (prodCost u v) fun D =>
      bindCost (subCost A D) fun B =>
      bindCost (solve fuel B) fun X =>
      bindCost (prodCost v X) fun q =>
      bindCost (subCost h q) fun t =>
      bindCost (prodCost t A) fun w =>
      bindCost (adjCost w) fun a =>
      bindCost (dual a) fun b =>
      bindCost (adjCost b) fun z =>
      bindCost (prodCost z t) fun E =>
      addCost X E

/-- 无需预先给出秩或分解。秩固定时，显式输出的运算量至多为二次。 -/
theorem main : ∀ (m n : ℕ) (A : Mat m n),
    IsMoorePenrose A (solve (n+1) A).1 ∧
    (solve (n+1) A).2 ≤ 32 * (m+1) * (n+1) * (A.rank+1) := by sorry

end
end OMA.S_mo_379949_c2
