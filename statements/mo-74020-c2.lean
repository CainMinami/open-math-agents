-- corrects: mo-74020
import Mathlib

namespace OMA.S_mo_74020_c2
noncomputable section
abbrev P := ℝ × ℝ

def square : Set P := Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1

def dx (z : P → ℝ) (p : P) := fderiv ℝ z p (1,0)
def dy (z : P → ℝ) (p : P) := fderiv ℝ z p (0,1)
def ratio (z : P → ℝ) (p : P) := dx z p / dy z p

def SolvesAt (a b c d z : P → ℝ) (p : P) : Prop :=
  DifferentiableAt ℝ z p ∧ c p * z p + d p ≠ 0 ∧ dy z p ≠ 0 ∧
    (a p * z p + b p) / (c p * z p + d p) = ratio z p

def edge := frontier square

def Regular (a b c d : P → ℝ) : Prop :=
  ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧ ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧
  ∀ p ∈ square, a p * d p - b p * c p ≠ 0

def Solution (a b c d z : P → ℝ) : Prop :=
  ContDiff ℝ ⊤ z ∧ ∀ p ∈ square, SolvesAt a b c d z p

/-!
在连续方程成立的情形，估计覆盖整个闭方形，因而也覆盖任意均匀网格。
特征坐标 X 以边界参数 s 和时间 t 标记点，L 取回 s。
噪声估计针对有统一一阶界、边界值不变的扰动解。
最后一项说明孤立奇点可能阻止逐点求解原商式。
-/
theorem main :
    (∀ a b c d : P → ℝ, Regular a b c d →
      (∀ (g : ℝ → ℝ) (X : P → P) (L : P → ℝ) (U : Set P),
        IsOpen U → Differentiable ℝ g →
        (∀ q ∈ U, (q.1, (0 : ℝ)) ∈ U ∧ X (q.1,0) ∈ edge ∧
          DifferentiableAt ℝ L (X q) ∧ L (X q) = q.1) →
        (∀ q ∈ U, HasDerivAt (fun t => X (q.1,t))
          (c (X q) * g q.1 + d (X q), -(a (X q) * g q.1 + b (X q))) q.2) →
        ∃ z : P → ℝ, ∀ q ∈ U, z (X (q.1,0)) = g q.1 ∧ z (X q) = g q.1 ∧
          DifferentiableAt ℝ z (X q) ∧
          (c (X q) * z (X q) + d (X q) ≠ 0 → dy z (X q) ≠ 0 →
            SolvesAt a b c d z (X q))) ∧
      (∀ z : P → ℝ, Solution a b c d z →
        (∀ p ∈ edge, z p = (b p - ratio z p * d p) / (ratio z p * c p - a p)) ∧
        (∀ w : P → ℝ, Solution a b c d w → Set.EqOn z w edge → Set.EqOn z w square) ∧
        (∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε →
          ∀ A B F D w : P → ℝ, Solution A B F D w → Set.EqOn z w edge →
          (∀ p ∈ square, |w p| + |dx w p| + |dy w p| ≤ M) →
          (∀ p ∈ square, |A p - a p| ≤ ε ∧ |B p - b p| ≤ ε ∧
            |F p - c p| ≤ ε ∧ |D p - d p| ≤ ε) →
          ∀ p ∈ square, |w p - z p| ≤ C * ε))) ∧
    (∃ a b c d z : P → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
      ContDiff ℝ ⊤ c ∧ ContDiff ℝ ⊤ d ∧ ContDiff ℝ ⊤ z ∧
      (∀ p : P, p ≠ (0,0) → a p * d p - b p * c p ≠ 0 ∧ SolvesAt a b c d z p) ∧
      ∀ w : P → ℝ, ¬ SolvesAt a b c d w (0,0)) := by sorry
end
end OMA.S_mo_74020_c2
