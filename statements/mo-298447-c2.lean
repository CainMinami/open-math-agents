-- corrects: mo-298447
import Mathlib
namespace OMA.S_mo_298447_c2

structure Di (k V : Type) [Field k] [AddCommGroup V] [Module k V] where
  L : V →ₗ[k] V →ₗ[k] V
  R : V →ₗ[k] V →ₗ[k] V
  a : ∀ x y z, L (L x y) z = L x (L y z)
  b : ∀ x y z, L x (L y z) = L x (R y z)
  c : ∀ x y z, L (R x y) z = R x (L y z)
  d : ∀ x y z, R (L x y) z = R (R x y) z
  e : ∀ x y z, R (R x y) z = R x (R y z)

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def Der (A : Di k V) : Submodule k (V →ₗ[k] V) where
  carrier := {f | (∀ x y, f (A.L x y) = A.L (f x) y + A.L x (f y)) ∧ (∀ x y, f (A.R x y) = A.R (f x) y + A.R x (f y))}
  zero_mem' := by simp
  add_mem' := by rintro f g ⟨fl,fr⟩ ⟨gl,gr⟩; constructor <;> intro x y <;> simp [fl,fr,gl,gr,add_comm,add_left_comm]
  smul_mem' := by rintro t f ⟨fl,fr⟩; constructor <;> intro x y <;> simp [fl,fr,smul_add]

def Preserves {W : Type} [AddCommGroup W] [Module k W] (A : Di k V) (B : Di k W) (f : V →ₗ[k] W) :=
  (∀ x y, f (A.L x y) = B.L (f x) (f y)) ∧ (∀ x y, f (A.R x y) = B.R (f x) (f y))

/-!
L、R 分别为 ⊣、⊢。沿 Leib → Dias 取左 Leibniz 括号，
即通常右括号的负转置。Lie → End(Der D) 给出的交换子
只指定一个括号。严格 Dias 同态还需要目标上的两个乘法。
给定 f 的线性广义逆 s，用 f (m (s u) (s v)) 延拓商上的乘法。
这里不要求新增乘法的括号等于原有交换子。
用带标记叶子的二叉树表示由两个生成元复合得到的运算。
-/
def br (A : Di k V) (x y : V) := A.R x y - A.L y x

inductive Term (X : Type) where
  | leaf : X → Term X
  | left : Term X → Term X → Term X
  | right : Term X → Term X → Term X

def eval {X : Type} (A : Di k V) (v : X → V) : Term X → V
  | .leaf x => v x
  | .left s t => A.L (eval A v s) (eval A v t)
  | .right s t => A.R (eval A v s) (eval A v t)

theorem main : ∀ A : Di k V,
    (∀ f : V →ₗ[k] Der A, ∀ B : Di k (Der A),
      Preserves A B f ↔ ∀ t : Term V, f (eval A id t) = eval B f t) ∧
    (∀ (f : V →ₗ[k] Der A) (s : Der A →ₗ[k] V),
      (∀ x, f (s (f x)) = f x) →
      ((∃ B : Di k (Der A), Preserves A B f) ↔
        ∀ x x' y y', f x = f x' → f y = f y' →
          f (A.L x y) = f (A.L x' y') ∧ f (A.R x y) = f (A.R x' y'))) ∧
    (∀ x y z, br A x (br A y z) =
      br A (br A x y) z + br A y (br A x z)) ∧
    ∃ ad : V →ₗ[k] Der A,
      (∀ x y, (ad x).val y = br A x y) ∧
      (∀ x y, (ad (br A x y)).val =
        (ad x).val.comp (ad y).val - (ad y).val.comp (ad x).val) ∧
      ((∃ x y, A.R x y ≠ A.L y x) → ad ≠ 0) ∧
      ((∃ e, ∀ x, A.R e x = x ∧ A.L x e = x) →
        (∃ x y, A.R x y ≠ A.L y x) →
        ∀ B : Di k (Der A), ¬ Preserves A B ad) := by sorry
end OMA.S_mo_298447_c2
