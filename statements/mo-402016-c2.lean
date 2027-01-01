-- corrects: mo-402016
import Mathlib

/-! # Calculating non-polynomial spline functions
https://mathoverflow.net/questions/402016

沿用父题的分段函数和节点矩阵。给定端点值与各阶单侧导数，
用精确实数运算及零测试逐行消元，再检查原方程。允许相关的生成函数、
欠定或超定系统。重合节点按闭区间上的 iteratedDerivWithin 解释，
单点区间的正阶导数取零。 -/
namespace OMA.S_mo_402016_c2

abbrev Col (n k : ℕ) := Fin (n+1) × Fin k
abbrev Row {n : ℕ} (r : Fin n → ℕ) := (Fin (n+1) × Bool) ⊕ (Σ i : Fin n, Fin (r i + 1))

def endpoint {n} (i : Fin (n+1)) (b : Bool) : Fin (n+2) := if b then i.succ else i.castSucc

def seg {n} (x : Fin (n+2) → ℝ) (i : Fin (n+1)) := Set.Icc (x i.castSucc) (x i.succ)

noncomputable def piece {n k} (f : Fin (n+1) → Fin k → ℝ → ℝ) (c : Col n k → ℝ) (i : Fin (n+1)) : ℝ → ℝ := ∑ j, fun t => c (i,j) * f i j t

noncomputable def block {n k} (i : Fin (n+1)) (v : Fin k → ℝ) (p : Col n k) : ℝ := if p.1 = i then v p.2 else 0

noncomputable def matrix {n k} (x : Fin (n+2) → ℝ) (f : Fin (n+1) → Fin k → ℝ → ℝ) (r : Fin n → ℕ) : Matrix (Row r) (Col n k) ℝ
  | .inl (i,b) => block i (fun j => f i j (x (endpoint i b)))
  | .inr ⟨i,d⟩ => fun p => block i.castSucc (fun j => iteratedDerivWithin d.val (f i.castSucc j) (seg x i.castSucc) (x i.succ.castSucc)) p - block i.succ (fun j => iteratedDerivWithin d.val (f i.succ j) (seg x i.succ) (x i.succ.castSucc)) p

def rhs {n} (y : Fin (n+2) → ℝ) (r : Fin n → ℕ) : Row r → ℝ
  | .inl (i,b) => y (endpoint i b)
  | .inr _ => 0

def Fits {n k} (x y : Fin (n+2) → ℝ) (f : Fin (n+1) → Fin k → ℝ → ℝ)
    (r : Fin n → ℕ) (c : Col n k → ℝ) : Prop :=
    (∀ i b, piece f c i (x (endpoint i b)) = y (endpoint i b)) ∧
    (∀ (i : Fin n) (d : Fin (r i+1)), iteratedDerivWithin d.val (piece f c i.castSucc) (seg x i.castSucc) (x i.succ.castSucc) = iteratedDerivWithin d.val (piece f c i.succ) (seg x i.succ) (x i.succ.castSucc))

/-- 将余下各行投影到首行的正交补，同步消去右端项中的首行分量。
递归返回后沿首行方向修正系数。零行留给最后的相容性检查。 -/
noncomputable def eliminate {I J : Type} [Fintype J] :
    List I → (I → J → ℝ) → (I → ℝ) → J → ℝ
  | [], _, _ => 0
  | i :: rows, A, b =>
    let D := dotProduct (A i) (A i)
    if D = 0 then eliminate rows A b else
      let m := fun q => dotProduct (A q) (A i) / D
      let u := eliminate rows (fun q => A q - m q • A i) (fun q => b q - m q * b i)
      u + ((b i - dotProduct (A i) u) / D) • A i

noncomputable def solve {n k} (x y : Fin (n+2) → ℝ)
    (f : Fin (n+1) → Fin k → ℝ → ℝ) (r : Fin n → ℕ) : Option (Col n k → ℝ) :=
  let A := matrix x f r
  let b := rhs y r
  let c := eliminate Finset.univ.toList A b
  if A.mulVec c = b then some c else none

theorem main : ∀ {n k : ℕ} (_ : 0 < k) (x y : Fin (n+2) → ℝ) (_ : Monotone x)
    (f : Fin (n+1) → Fin k → ℝ → ℝ) (r : Fin n → ℕ)
    (_ : ∀ (i : Fin n) (d : Fin (r i+1)) (a : Fin (n+1)), a = i.castSucc ∨ a = i.succ → ∀ j, ContDiffWithinAt ℝ (d.val : ℕ) (f a j) (seg x a) (x i.succ.castSucc)),
    match solve x y f r with
    | some c => Fits x y f r c
    | none => ¬ ∃ c, Fits x y f r c := by sorry

end OMA.S_mo_402016_c2
