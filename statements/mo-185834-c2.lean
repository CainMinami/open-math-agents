-- corrects: mo-185834
import Mathlib

/-!
MathOverflow 185834 询问流形维数能否呈现奇周期。沿用原题中复结构和辛结构的例子，
这里考察哪些维数允许某种几何结构存在，并且要求流形闭且连通。
原题 https://mathoverflow.net/questions/185834

采用 R. S. Clark 与 D. S. Goel 的二阶殆切结构，见
Almost tangent manifolds of second order, Tôhoku Math. J. 24 (1972), §1,
https://doi.org/10.2748/tmj/1178241593 。
下述内蕴条件使每个切空间分解成长为三的 Jordan 链。它蕴含 J³ = 0，
且由秩零化度定理得秩为核维数的两倍。定义中没有预设维数同余条件。
光滑性要求作用于整个切丛。
-/

namespace OMA.S_mo_185834_c2

open scoped Manifold ContDiff
open Module TopologicalSpace

def HasSecondOrderAlmostTangent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Prop :=
  ∃ J : ∀ x : M, Module.End ℝ (TangentSpace I x),
    ContMDiff I.tangent I.tangent ∞
      (fun v : TangentBundle I M => (⟨v.1, J v.1 v.2⟩ : TangentBundle I M)) ∧
    ∀ x, LinearMap.range ((J x).comp (J x)) = LinearMap.ker (J x)

/-- 存在携带该结构的 n 维闭连通光滑实流形。 -/
def Occurs (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
    (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M),
    finrank ℝ E = n ∧ HasSecondOrderAlmostTangent I M

/-- 可以实现的正维数恰为三的倍数。第二个结论刻画全部周期，故最小正周期为三。 -/
theorem main :
    (∀ n : ℕ, 0 < n → (Occurs n ↔ 3 ∣ n)) ∧
    (∀ p : ℕ, (∀ n : ℕ, 0 < n → (Occurs (n + p) ↔ Occurs n)) ↔ 3 ∣ p) := by
  sorry

end OMA.S_mo_185834_c2
