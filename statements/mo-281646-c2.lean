-- corrects: mo-281646
import Mathlib

/-!
# 广义 Kronecker 代数的 τ-倾斜有限性与表示有限性
https://mathoverflow.net/questions/281646 （提问者在评论 695377 中确认询问已知代数族）。

取任意代数闭域 K 和任意 m。广义 Kronecker 箭图有两个顶点及从第一个到
第二个的 m 条平行箭头。其路代数维数为 m + 2。按顶点幂等元分解左模，
得到两个有限维向量空间及 m 个线性映射。反向构造在直和上让顶点作投影，
箭头按给定映射作用。这涵盖全部有限生成左模。

按 Demonet–Iyama–Jasso, τ-tilting finite algebras, bricks and g-vectors
(https://arxiv.org/abs/1503.00285) 的 brick 判据，τ-倾斜有限等价于
brick 同构类有限。代数闭域上有限维除代数只有基域，故用标量自同态刻画
brick。不可分解性用非零对象没有非平凡幂等自同态刻画。
更一般的局部遗传代数情形参见 https://arxiv.org/abs/2002.08534 定理 4.11。
此处直接证明广义 Kronecker 族的精确箭头数判据。
-/
namespace OMA.S_mo_281646_c2

structure Rep (K : Type) [Field K] (m : ℕ) where
  V : Type
  W : Type
  [av : AddCommGroup V]
  [aw : AddCommGroup W]
  [mv : Module K V]
  [mw : Module K W]
  [fv : FiniteDimensional K V]
  [fw : FiniteDimensional K W]
  a : Fin m → V →ₗ[K] W

variable {K : Type} [Field K] {m : ℕ}

instance addV (A : Rep K m) : AddCommGroup A.V := A.av
instance addW (A : Rep K m) : AddCommGroup A.W := A.aw
instance moduleV (A : Rep K m) : Module K A.V := A.mv
instance moduleW (A : Rep K m) : Module K A.W := A.mw

def Iso (A B : Rep K m) : Prop :=
  ∃ (p : A.V ≃ₗ[K] B.V) (q : A.W ≃ₗ[K] B.W),
    ∀ i x, q (A.a i x) = B.a i (p x)

def Brick (A : Rep K m) : Prop :=
  (Nontrivial A.V ∨ Nontrivial A.W) ∧
  ∀ (f : A.V →ₗ[K] A.V) (g : A.W →ₗ[K] A.W),
    (∀ i x, g (A.a i x) = A.a i (f x)) →
    ∃ c : K, (∀ x, f x = c • x) ∧ (∀ y, g y = c • y)

def Indec (A : Rep K m) : Prop :=
  (Nontrivial A.V ∨ Nontrivial A.W) ∧
  ∀ (f : A.V →ₗ[K] A.V) (g : A.W →ₗ[K] A.W),
    (∀ i x, g (A.a i x) = A.a i (f x)) →
    (∀ x, f (f x) = f x) → (∀ y, g (g y) = g y) →
    ((∀ x, f x = 0) ∧ (∀ y, g y = 0)) ∨
    ((∀ x, f x = x) ∧ (∀ y, g y = y))

def FinTypes (P : Rep K m → Prop) : Prop :=
  ∃ S : Set (Rep K m), S.Finite ∧ ∀ A, P A → ∃ B ∈ S, Iso A B

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (r : ℕ),
    (FinTypes (Brick (K := k) (m := r)) ↔ FinTypes (Indec (K := k) (m := r))) ∧
    (FinTypes (Indec (K := k) (m := r)) ↔ r ≤ 1) := by sorry
end OMA.S_mo_281646_c2
