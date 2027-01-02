-- corrects: mo-434961
import Mathlib

/-!
MathOverflow 434961. 按 Manuel Araújo 在原帖中的解释，比较余乘法给出的张量作用。
采用 Lecture 12, §2 的约定，q = exp(h)。
https://mathoverflow.net/questions/434961
https://ivanloseu.github.io/RT/RT12.pdf

代数同构给出的标量限制保留底层模及其同态。幺半结构还指定张量双函子、
单位对象及满足相容条件的结合与单位同构。这里单位是由余单位作用的基环，
结合与单位同构取通常的模同构。只要张量平方上的模自同态集合不同，
就足以排除经上述识别后两种张量积相同，无须对任意幺半等价作断言。

直接用生成元关系描述两个完备代数在有限自由 ℂ[[h]] 模上的连续表示。
这些模及其张量积已经 h 进完备，选基后张量作用由 Kronecker 积表示。
-/

namespace OMA.S_mo_434961_c2

noncomputable section
open scoped Kronecker

abbrev R := PowerSeries ℂ

structure Action (I : Type) where
  H : Matrix I I R
  E : Matrix I I R
  F : Matrix I I R

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- exp(h A) 的第 n 个系数只需 A 的前 n+1 个系数。 -/
def hExp (A : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - k) ((A ^ k) i j) * PowerSeries.coeff k (PowerSeries.exp ℂ)

def expWeight (a : ℂ) : R := PowerSeries.rescale a (PowerSeries.exp ℂ)

def CartanRelations (V : Action I) : Prop :=
  V.H * V.E - V.E * V.H = V.E + V.E ∧
  V.H * V.F - V.F * V.H = -(V.F + V.F)

/-- U(sl₂(ℂ))[[h]] 的表示。 -/
def ClassicalRep (V : Action I) : Prop :=
  CartanRelations V ∧ V.E * V.F - V.F * V.E = V.H

/-- Drinfeld–Jimbo U_h(sl₂(ℂ)) 的表示。自由模无挠，故可将非零分母
exp(h) - exp(-h) 乘到等号左侧。 -/
def QuantumRep (V : Action I) : Prop :=
  CartanRelations V ∧
  (expWeight 1 - expWeight (-1)) • (V.E * V.F - V.F * V.E) =
    hExp V.H - hExp (-V.H)

def primitive (A : Matrix I I R) (B : Matrix J J R) : Matrix (I × J) (I × J) R :=
  A ⊗ₖ (1 : Matrix J J R) + (1 : Matrix I I R) ⊗ₖ B

def classicalTensor (V : Action I) (W : Action J) : Action (I × J) where
  H := primitive V.H W.H
  E := primitive V.E W.E
  F := primitive V.F W.F

/-- Δ(H) 是本原的，Δ(E) = E ⊗ 1 + exp(hH) ⊗ E，
Δ(F) = F ⊗ exp(-hH) + 1 ⊗ F。 -/
def quantumTensor (V : Action I) (W : Action J) : Action (I × J) where
  H := primitive V.H W.H
  E := V.E ⊗ₖ (1 : Matrix J J R) + hExp V.H ⊗ₖ W.E
  F := V.F ⊗ₖ hExp (-W.H) + (1 : Matrix I I R) ⊗ₖ W.F

def Intertwines (V : Action I) (W : Action J) (T : Matrix J I R) : Prop :=
  T * V.H = W.H * T ∧ T * V.E = W.E * T ∧ T * V.F = W.F * T

/-- 纯张量 u ⊗ v ↦ v ⊗ u 的置换矩阵。 -/
def tensorFlip (I J : Type) [DecidableEq I] [DecidableEq J] :
    Matrix (J × I) (I × J) R :=
  Matrix.of fun i j => if i.swap = j then 1 else 0

def standard : Action (Fin 2) where
  H := Matrix.diagonal ![1, -1]
  E := !![0, 1; 0, 0]
  F := !![0, 0; 1, 0]

/-- 在底层模上按恒等映射识别时，标准表示的量子张量平方与任意同秩经典表示的
通常张量平方均不相同，
因为代数同构下同一底层线性映射是否为模同态保持不变。 -/
theorem main :
    expWeight 1 - expWeight (-1) ≠ 0 ∧
    ClassicalRep standard ∧ QuantumRep standard ∧
    QuantumRep (quantumTensor standard standard) ∧
    (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (V : Action I) (W : Action J), ClassicalRep V → ClassicalRep W →
      ClassicalRep (classicalTensor V W) ∧
      Intertwines (classicalTensor V W) (classicalTensor W V) (tensorFlip I J)) ∧
    ¬ Intertwines (quantumTensor standard standard) (quantumTensor standard standard)
      (tensorFlip (Fin 2) (Fin 2)) ∧
    ∀ W : Action (Fin 2), ClassicalRep W →
      {T | Intertwines (quantumTensor standard standard) (quantumTensor standard standard) T} ≠
      {T | Intertwines (classicalTensor W W) (classicalTensor W W) T} := by sorry

end
end OMA.S_mo_434961_c2
