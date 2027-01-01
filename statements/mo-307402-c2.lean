-- corrects: mo-307402
import Mathlib

/-!
MathOverflow 307402, John Tang. 在实数精确运算模型中用 CGLS 求对称解。
按共享中间结果计算标量乘除法次数，除零按 Lean 实数约定返回零。
状态只保存解、残差和方向。固定步数后残差给出解或不相容证书。
每次 applySym 用两个稠密乘积和一次缩放。每步另有三次内积、三次缩放、
两次标量除法。总乘除次数为 O(n^5)，无需存储 Kronecker 矩阵。
这里允许任意实数 c，不假设 A 与 B 可交换，也不以各自的谱判断可逆性。
-/
namespace OMA.S_mo_307402_c2
open Matrix
noncomputable section
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def dot (X Y : M n) : ℝ := ∑ i, ∑ j, X j i * Y j i

def op (A B : M n) (c : ℝ) (X : M n) : M n :=
  A * X * B + B * X * A + c • X

def target (A B D : M n) (c : ℝ) (X : M n) : Prop :=
  Xᵀ = X ∧ A * X * B + (A * X * B)ᵀ + c • X = D

abbrev State (n : ℕ) := M n × M n × M n

def applySym (A B : M n) (c : ℝ) (X : M n) : M n × ℕ :=
  let T := A * X * B
  (T + Tᵀ + c • X, 2*n^3 + n^2)

def step (A B : M n) (c : ℝ) (s : State n) : State n × ℕ :=
  let (x,r,p) := s
  let (q,u) := applySym A B c p
  let d := dot q q
  let a := dot r q / d
  let y := x + a • p
  let t := r - a • q
  let (g,v) := applySym A B c t
  let (h,w) := applySym A B c g
  let b := dot h q / d
  ((y,t,g - b • p),u+v+w+6*n^2+2)

def run (A B D : M n) (c : ℝ) : ℕ → State n × ℕ
  | 0 =>
    let (p,w) := applySym A B c D
    ((0,D,p),w)
  | k+1 =>
    let (s,w) := run A B D c k
    let (t,v) := step A B c s
    (t,w+v)

theorem main : ∀ (n : ℕ) (A B D : M n) (c : ℝ),
    A.PosDef → B.PosDef → Dᵀ = D →
    let ((x,r,p),cost) := run A B D c (n^2)
    cost ≤ 2*n^3 + n^2 + n^2*(6*n^3 + 9*n^2 + 2) ∧ xᵀ = x ∧ rᵀ = r ∧ pᵀ = p ∧
    r = D - op A B c x ∧ op A B c r = 0 ∧
    (target A B D c x ∨ (r ≠ 0 ∧ ¬ ∃ y, target A B D c y)) := by
  sorry
end
end OMA.S_mo_307402_c2
