-- corrects: mo-428889
import Mathlib

/-!
取任意单粒子 Hilbert 空间的正交规范基 I。长度 n 的词对应第 n 个
Hilbert 张量幂的正交规范基，空词对应真空。按从右到左的顺序存词，
故右创建算子在列表头部添加字母。conv 逐项枚举所有分解 w = v ++ u，
每项为 a u * x v，即原张量顺序下的左卷积。

真空取值将右创建算子的交换子代数一一映到全体乘子上。
该代数在算子范数下闭合且完备，算子乘法对应符号的张量卷积。
-/
namespace OMA.S_mo_428889_c2
noncomputable section
open scoped Classical
abbrev Fock (I : Type) := lp (fun _ : List I => ℂ) 2
abbrev Op (I : Type) := Fock I →L[ℂ] Fock I
variable {I : Type}

def vacuum (I : Type) : Fock I := lp.single 2 [] 1

def shift (i : I) (x : Fock I) : List I → ℂ
  | [] => 0
  | j :: w => if j = i then x w else 0

def conv (a : Fock I) (x : List I → ℂ) : List I → ℂ
  | [] => a [] * x []
  | i :: w => a (i :: w) * x [] + conv a (fun v => x (i :: v)) w

def multipliers (I : Type) : Set (Fock I) :=
  {a | ∀ x : Fock I, Memℓp (conv a x) 2}

def commutant (R : I → Op I) : Subalgebra ℂ (Op I) :=
  Subalgebra.centralizer ℂ (Set.range R)

theorem main : ∀ I : Type, ∃ R : I → Op I,
    (∀ i x w, R i x w = shift i x w) ∧
    IsClosed (commutant R : Set (Op I)) ∧
    CompleteSpace (commutant R) ∧
    Set.BijOn (fun T : Op I => T (vacuum I)) (commutant R) (multipliers I) ∧
    (∀ T ∈ commutant R, ∀ x : Fock I, ∀ w, T x w = conv (T (vacuum I)) x w) ∧
    (∀ T ∈ commutant R, ∀ S ∈ commutant R, ∀ w,
      (T * S) (vacuum I) w = conv (T (vacuum I)) (S (vacuum I)) w) := by sorry
end
end OMA.S_mo_428889_c2
