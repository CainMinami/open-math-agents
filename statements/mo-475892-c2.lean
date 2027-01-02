-- corrects: mo-475892
import Mathlib

/-!
# Cayley–Hamilton 的 Zariski 稠密性证明是否循环？

原题 https://mathoverflow.net/questions/475892

采用原题的泛点表述。第一项是有争议的对角化步骤，第二项给出
整系数坐标环上的稠密性判据，第三项是对任意交换环的结论。
证明是否循环是证明依赖的问题，须检查这三步的实际推导。
-/

namespace OMA.S_mo_475892_c2

/-- 具有一组对应于互异特征值的特征基。 -/
def SimpleEigenbasis {n : ℕ} {K : Type} [Field K] (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ (b : Module.Basis (Fin n) K (Fin n → K)) (μ : Fin n → K),
    Function.Injective μ ∧ ∀ i, Module.End.HasEigenvector A.toLin' (μ i) (b i)

/-- 仿射矩阵空间在 ℤ 上的泛矩阵。 -/
noncomputable def generic (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

theorem main : ∀ n : ℕ,
    (∀ (K : Type) [Field K] (A : Matrix (Fin n) (Fin n) K),
      A.charpoly.Splits → A.charpoly.Separable → SimpleEigenbasis A) ∧
    (∀ p : MvPolynomial (Fin n × Fin n) ℤ,
      (∀ (K : Type) [Field K] (φ : MvPolynomial (Fin n × Fin n) ℤ →+* K),
        SimpleEigenbasis ((generic n).map φ) → φ p = 0) → p = 0) ∧
    (∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      Polynomial.aeval A A.charpoly = 0) := by
  sorry

end OMA.S_mo_475892_c2
