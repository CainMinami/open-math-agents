-- corrects: mo-139793
import Mathlib

/-!
# Twisted similarity over the Gaussian integers

Source https://mathoverflow.net/questions/139793

取标准格 L = ℤ[i]⁴。正号模型是逐项共轭，负号模型是共轭后左乘 J。
对满足 A · bar P = P · model b 及 PQ = QP = 2I 的整矩阵 P、Q，
有 2L ⊆ QL ⊆ L。将 QL 模 2 约化，把实部和虚部分开，得到长度 8 的二进制码。

可实现的码恰为在乘 i 和模型作用下稳定的二元线性子空间。
每个矩阵至少有一个带符号的码。同一相似类可以有多个码，但不同类没有共同的码。
因此全部带符号码组成的集合给出完全不变量。
-/

namespace OMA.S_mo_139793_c2

abbrev M := Matrix (Fin 4) (Fin 4) GaussianInt

def bar : M →+* M := (starRingEnd GaussianInt).mapMatrix

def Omega (A : M) : Prop := IsUnit A ∧ (A * bar A = 1 ∨ A * bar A = -1)

def similar (A B : M) : Prop :=
  ∃ U : Mˣ, B = (↑(U⁻¹) : M) * A * bar ↑U

def model : Bool → M
  | false => 1
  | true => !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

def frame (A : M) (b : Bool) (P Q : M) : Prop :=
  A * bar P = P * model b ∧ P * Q = (2 : GaussianInt) • (1 : M) ∧
    Q * P = (2 : GaussianInt) • (1 : M)

abbrev Word8 := Fin 4 → ZMod 2 × ZMod 2

def bits (v : Fin 4 → GaussianInt) : Word8 :=
  fun i => ((v i).re, (v i).im)

def code (Q : M) : Set Word8 :=
  Set.range (fun v => bits (Q.mulVec v))

def labels (A : M) : Set (Bool × Set Word8) :=
  {c | ∃ P Q, frame A c.1 P Q ∧ code Q = c.2}

def swapBits (w : Word8) : Word8 := fun i => ((w i).2, (w i).1)

def permute : Bool → Word8 → Word8
  | false, w => w
  | true, w => ![w 1, w 0, w 3, w 2]

def admissible (b : Bool) (C : Set Word8) : Prop :=
  (∃ W : Submodule (ZMod 2) Word8, (W : Set Word8) = C) ∧
  ∀ w ∈ C, swapBits w ∈ C ∧ permute b w ∈ C

theorem main :
    (∀ b C, admissible b C ↔ ∃ A, Omega A ∧ (b, C) ∈ labels A) ∧
    (∀ A, Omega A → (labels A).Nonempty) ∧
    ∀ A B, Omega A → Omega B →
      (similar A B ↔ labels A = labels B) ∧
      (similar A B ↔ (labels A ∩ labels B).Nonempty) := by sorry

end OMA.S_mo_139793_c2
