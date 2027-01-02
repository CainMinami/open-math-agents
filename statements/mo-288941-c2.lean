-- corrects: mo-288941
import Mathlib

/-!
MathOverflow 288941，三价有向树上的移位。

用子顶点映射描述树。任意两条向前的轨道相交，且没有有向环。
取 S 生成的含幺星代数的弱算子闭包作为 W*(S)。
用一组可数无限的完整矩阵单位刻画 I∞ 型因子，即 B(ℓ²(ℕ)) 的放大。
矩阵单位的线性张成在 W*(S) 中弱算子稠密，且 E₀₀ W*(S) E₀₀ = ℂ E₀₀。
另外明确给出中心条件和超有限性的有限维逼近条件。
-/

noncomputable section
open scoped Topology InnerProductSpace lp
open Filter ContinuousLinearMapWOT

namespace OMA.S_mo_288941_c2

def vertexBasis (V : Type) : HilbertBasis V ℂ ℓ²(V, ℂ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def generated (S : H →L[ℂ] H) : Set (H →WOT[ℂ] H) :=
  closure (StarAlgebra.adjoin ℂ {ofCLM S} : Set (H →WOT[ℂ] H))

def IsFactor (M : Set (H →WOT[ℂ] H)) : Prop :=
  ∀ T ∈ M, (∀ A ∈ M, T * A = A * T) → ∃ z : ℂ, T = z • (1 : H →WOT[ℂ] H)

def IsTypeIInf (M : Set (H →WOT[ℂ] H)) : Prop :=
  ∃ E : ℕ → ℕ → (H →WOT[ℂ] H),
    (∀ i j, E i j ∈ M) ∧ E 0 0 ≠ 0 ∧
    (∀ i j, star (E i j) = E j i) ∧
    (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, E i i) atTop (𝓝 1) ∧
    M = closure (Submodule.span ℂ (Set.range (fun p : ℕ × ℕ => E p.1 p.2)) :
      Set (H →WOT[ℂ] H)) ∧
    ∀ T ∈ M, ∃ z : ℂ, E 0 0 * T * E 0 0 = z • E 0 0

def IsHyperfinite (M : Set (H →WOT[ℂ] H)) : Prop :=
  ∃ A : ℕ → StarSubalgebra ℂ (H →WOT[ℂ] H), Monotone A ∧
    (∀ n, FiniteDimensional ℂ (A n)) ∧
    closure (⋃ n, (A n : Set (H →WOT[ℂ] H))) = M

theorem main : ∀ (V : Type) [Nonempty V] (c : V → V),
    (∀ v w, ∃ i j : ℕ, c^[i] v = c^[j] w) →
    (∀ v (n : ℕ), c^[n + 1] v ≠ v) →
    (∀ w, ∃ a b, a ≠ b ∧ ∀ v, c v = w ↔ v = a ∨ v = b) →
    ∀ S : ℓ²(V, ℂ) →L[ℂ] ℓ²(V, ℂ),
    (∀ v, S (vertexBasis V v) = vertexBasis V (c v)) →
    IsFactor (generated S) ∧ IsTypeIInf (generated S) ∧ IsHyperfinite (generated S) := by
  sorry

end OMA.S_mo_288941_c2
