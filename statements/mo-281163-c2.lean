-- corrects: mo-281163
import Mathlib

/-!
# 二次矩阵不等式的凸性条件与标准 SDP 转换

原题由 fanfare 提出，见 https://mathoverflow.net/questions/281163 （CC BY-SA 3.0）。
原题未指定系数条件的形式。这里要求按维数统一给出两个实多项式。
第一个只以系数为参数，无实根恰好刻画凸性。第二个还接受候选 SDP
的系数，无实根恰好刻画逐点等价。两者的辅助实变量均为有限个。
对所有凸情形要求存在通过检验的线性矩阵束，并保留任意线性目标的取值。

为区分“非平凡”的含义，另要求每个非零真子空间都能实现，每个非零点都有
严格负方向，子空间外还有严格正方向。同时考察有下界的线性目标是否可能非常值。
-/

namespace OMA.S_mo_281163_c2

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Tensor (n q : ℕ) := Fin q → Fin q → Matrix (Fin n) (Fin n) ℝ
abbrev Idx (n : ℕ) := Fin n × Bool
abbrev Pencil (n : ℕ) := Fin n → Matrix (Idx n) (Idx n) ℝ

variable {n q : ℕ}

def SymmetricCoeff (M : Tensor n q) : Prop := ∀ a b, M a b = M b a

noncomputable def quad (M : Tensor n q) (x : Vec n) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => ∑ i, ∑ j, x i * M a b i j * x j

def feasible (M : Tensor n q) : Set (Vec n) := {x | (-(quad M x)).PosSemidef}

noncomputable def pencil (A : Pencil n) (x : Vec n) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.of fun a b => ∑ i, x i * A i a b

abbrev MC (n q : ℕ) := Fin q × Fin q × Fin n × Fin n
abbrev AC (n : ℕ) := Fin n × Idx n × Idx n

def entries (M : Tensor n q) (i : MC n q) : ℝ := M i.1 i.2.1 i.2.2.1 i.2.2.2

def coeffs (A : Pencil n) (i : AC n) : ℝ := A i.1 i.2.1 i.2.2

/-- 固定所有参数以后，检验所得多项式有无实根。 -/
def RootFree {σ τ : Type} (P : MvPolynomial (σ ⊕ τ) ℝ) (p : σ → ℝ) : Prop :=
  ∀ u : τ → ℝ, MvPolynomial.eval (Sum.elim p u) P ≠ 0

theorem main : ∀ n q : ℕ,
    (∃ (τ : Type) (_ : Finite τ)
       (P : MvPolynomial (MC n q ⊕ τ) ℝ)
       (Q : MvPolynomial ((MC n q ⊕ AC n) ⊕ τ) ℝ),
      ∀ M : Tensor n q, SymmetricCoeff M →
        (RootFree P (entries M) ↔ Convex ℝ (feasible M)) ∧
        (∀ A : Pencil n, (∀ i, (A i).IsHermitian) →
          (RootFree Q (Sum.elim (entries M) (coeffs A)) ↔
            ∀ x, x ∈ feasible M ↔ (pencil A x).PosSemidef)) ∧
        (Convex ℝ (feasible M) →
          (∃ A : Pencil n, (∀ i, (A i).IsHermitian) ∧
            RootFree Q (Sum.elim (entries M) (coeffs A)) ∧
            ∀ c : Vec n →ₗ[ℝ] ℝ,
              c '' feasible M = c '' {x | (pencil A x).PosSemidef}) ∧
          ∀ c : Vec n →ₗ[ℝ] ℝ, BddBelow (c '' feasible M) ↔
            ∀ x ∈ feasible M, c x = 0)) ∧
    (2 ≤ q → ∀ W : Submodule ℝ (Vec n), W ≠ ⊥ → W ≠ ⊤ →
      ∃ M : Tensor n q, SymmetricCoeff M ∧ feasible M = (W : Set (Vec n)) ∧
        (∀ x : Vec n, x ≠ 0 → ¬ (quad M x).PosSemidef) ∧
        ∀ x ∉ W, ¬ (-(quad M x)).PosSemidef) := by
  sorry

end OMA.S_mo_281163_c2
