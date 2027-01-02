-- corrects: mo-340220
import Mathlib

/-!
# Young 对称子的共轭平均

原题 https://mathoverflow.net/questions/340220 询问能否不用特征标理论证明比例幂等性，
并建议使用 Reynolds 算子。本版选择直接证明这一分支。沿用 mo-340220（@agi2029）的
表与群代数约定，T 是任意填表，无需标准性。

main 要求给出逐个置换可检验的行列分解或反号消去见证，证明行列对称性把元素
限制在一条直线上，并对每个中心元素 z 给出将左乘移入共轭和、再提取系数的公式。
取 z = ω 即得到所求等式。单位元处的卷积给出正实比例常数的平方和公式。
-/

namespace OMA.S_mo_340220_c2

/-- Complex group algebra of the symmetric group on `Fin k`. -/
abbrev GroupAlg (k : ℕ) : Type :=
  MonoidAlgebra ℂ (Equiv.Perm (Fin k))

/-- Row stabilizer of a Young tableau `T : Fin k ≃ μ.cells`. -/
def rowGroup {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun p => ∀ i : Fin k, (T (p i)).1.1 = (T i).1.1

/-- Column stabilizer of a Young tableau `T : Fin k ≃ μ.cells`. -/
def colGroup {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun q => ∀ i : Fin k, (T (q i)).1.2 = (T i).1.2

/-- Row symmetrizer `a_{λ, T} = ∑_{p ∈ R_T} p` in `ℂ[S_k]`. -/
noncomputable def rowSymmetrizer {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    GroupAlg k :=
  ∑ p ∈ rowGroup T, MonoidAlgebra.single p (1 : ℂ)

/-- Column antisymmetrizer `b_{λ, T} = ∑_{q ∈ C_T} sgn(q) q` in `ℂ[S_k]`. -/
noncomputable def colAntisymmetrizer {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    GroupAlg k :=
  ∑ q ∈ colGroup T, MonoidAlgebra.single q (((Equiv.Perm.sign q : ℤ) : ℂ))

/-- Young symmetrizer `c_{λ, T} = a_{λ, T} * b_{λ, T}`. -/
noncomputable def youngSymmetrizer {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) :
    GroupAlg k :=
  rowSymmetrizer T * colAntisymmetrizer T

/-- 未除以群阶的 Reynolds 算子。 -/
noncomputable def reynolds {k : ℕ} (x : GroupAlg k) : GroupAlg k :=
  ∑ g : Equiv.Perm (Fin k),
    MonoidAlgebra.single g (1 : ℂ) * x * MonoidAlgebra.single g⁻¹ (1 : ℂ)

noncomputable def omega {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) : GroupAlg k :=
  reynolds (youngSymmetrizer T)

/-- 左行不变、右列交错。 -/
def hasYoungSymmetry {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells) (x : GroupAlg k) : Prop :=
  ∀ p ∈ rowGroup T, ∀ q ∈ colGroup T,
    MonoidAlgebra.single p (1 : ℂ) * x * MonoidAlgebra.single q (1 : ℂ) =
      ((Equiv.Perm.sign q : ℤ) : ℂ) • x

/-- 行列消去与 Reynolds 算子给出的直接证明及其正实比例常数。 -/
theorem main :
    ∀ (k : ℕ) (μ : YoungDiagram) (T : Fin k ≃ μ.cells),
      let c := youngSymmetrizer T
      let w := omega T
      (∀ g : Equiv.Perm (Fin k),
        (∃ p ∈ rowGroup T, ∃ q ∈ colGroup T, g = p * q) ∨
        ∃ p ∈ rowGroup T, ∃ q ∈ colGroup T,
          p * g * q = g ∧ ((Equiv.Perm.sign q : ℤ) : ℂ) = -1) ∧
      c.coeff 1 = 1 ∧ hasYoungSymmetry T c ∧
      (∀ x : GroupAlg k, hasYoungSymmetry T x → x = x.coeff 1 • c) ∧
      (∀ z : GroupAlg k, (∀ x : GroupAlg k, x * z = z * x) →
        hasYoungSymmetry T (z * c) ∧ z * c = (z * c).coeff 1 • c ∧
        z * w = reynolds (z * c) ∧ z * w = (z * c).coeff 1 • w) ∧
      (∀ x : GroupAlg k, x * w = w * x) ∧ w ≠ 0 ∧
      ∃ n : ℝ, 0 < n ∧
        n * (Fintype.card (Equiv.Perm (Fin k)) : ℝ) =
          ∑ g : Equiv.Perm (Fin k), Complex.normSq (w.coeff g) ∧
        (w * c).coeff 1 = (n : ℂ) ∧ w * w = (n : ℂ) • w := by sorry

end OMA.S_mo_340220_c2
