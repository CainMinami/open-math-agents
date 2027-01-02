-- corrects: mo-348254
import Mathlib

/-!
MathOverflow 348254，采用 Mateusz Kwaśnicki 评论中的区间反例，平移缩放至 (0, π)。
正整数频率的正弦函数是此区间的 Dirichlet 特征基。省略归一化因子不改变
常数函数的非零系数集和闭线性包。端点是零测集，所以可在闭区间上取 L²。
一维 H¹ 由绝对连续且导数平方可积的代表元描述，边界 H^(1/2) 是两点上的 ℝ²。
-/

namespace OMA.S_mo_348254_c2

open MeasureTheory Set Real

noncomputable section

abbrev μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) π)

def mode (n : ℕ) (x : ℝ) : ℝ := sin (n * x)

def modeL2 (n : ℕ) : Lp ℝ 2 μ :=
  MemLp.toLp (mode n) (MemLp.of_bound (by unfold mode; fun_prop) 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_sin_le_one _))

def X : Submodule ℝ (Lp ℝ 2 μ) :=
  (Submodule.span ℝ {v | ∃ n : ℕ, 0 < n ∧ (∫ x in (0 : ℝ)..π, mode n x) ≠ 0 ∧
    v = modeL2 n}).topologicalClosure

def H1 (f : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 π ∧ MemLp f 2 μ ∧ MemLp (deriv f) 2 μ

def traceRange : Set (ℝ × ℝ) :=
  {p | ∃ f : ℝ → ℝ, H1 f ∧ (∃ v ∈ X, v =ᵐ[μ] f) ∧ (f 0, f π) = p}

open scoped RealInnerProductSpace

/- 一般值域判据。E 表示 L²(Ω)，c 表示常数 1，e 和 λ 表示 Dirichlet 特征基和特征值。
H 是 H¹(Ω)，T 是到边界空间 B 的迹。对一般开集不默认迹定理成立。
下列前提把 ker T = H¹₀(Ω) 和 Dirichlet 二次型的谱刻画合写为一个等价式。
对每个已有 H¹ 延拓 u 的边界值，判据只检查常数展开所遗漏的频率。 -/
def rangeCriterion : Prop :=
  ∀ (E B : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [AddCommGroup B] [Module ℝ B]
    (e : HilbertBasis ℕ ℝ E) (c : E) (lam : ℕ → ℝ) (_ : ∀ i, 0 < lam i)
    (H : Submodule ℝ E) (T : H →ₗ[ℝ] B),
    (∀ z : E, (∃ w : H, (w : E) = z ∧ T w = 0) ↔
      Summable (fun i => lam i * ⟪e i, z⟫ ^ 2)) →
    ∀ u : H,
      (∃ v : H, (v : E) ∈ (Submodule.span ℝ (e '' {i | ⟪e i, c⟫ ≠ 0})).topologicalClosure ∧
        T v = T u) ↔
      Summable (fun i => if ⟪e i, c⟫ = 0 then lam i * ⟪e i, (u : E)⟫ ^ 2 else 0)

theorem main :
    (∀ n : ℕ, 0 < n → mode n 0 = 0 ∧ mode n π = 0 ∧
      (∀ x : ℝ, -deriv (deriv (mode n)) x = (n : ℝ)^2 * mode n x) ∧
      ((∫ x in (0 : ℝ)..π, mode n x) ≠ 0 ↔ Odd n)) ∧
    traceRange = {p | p.1 = p.2} ∧ traceRange ≠ Set.univ ∧ rangeCriterion := by sorry

end
end OMA.S_mo_348254_c2
