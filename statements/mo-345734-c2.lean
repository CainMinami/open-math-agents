-- corrects: mo-345734
import Mathlib

/-!
# 任意多个圆周变量的光滑完备化与 Fourier 系数

原题 https://mathoverflow.net/questions/345734

使用乘法圆周坐标 u_j = exp(i t_j)。频率和多重指标均为有限支撑。
下述系数判据使用所有有限测试向量 b。其代价是相应三角多项式的
归一化 Haar L¹ 范数，与待检验的系数族无关。无需假定 Fourier 级数绝对收敛。
-/

namespace OMA.S_mo_345734_c2

noncomputable section
open Filter Topology MeasureTheory

abbrev Freq (J : Type) := J →₀ ℤ
abbrev Poly (J : Type) := Freq J →₀ ℂ
abbrev Torus (J : Type) := J → Circle
abbrev Index (J : Type) (N : ℕ) := {α : J →₀ ℕ // α.sum (fun _ m => m) = N}

variable {J : Type}

def wave (n : Freq J) : C(Torus J, ℂ) where
  toFun u := n.prod fun j k => ↑(u j ^ k : Circle)
  continuous_toFun := by
    unfold Finsupp.prod
    apply continuous_finsetProd
    intro i _
    exact continuous_subtype_val.comp ((continuous_apply i).zpow (n i))

def symbol (α : J →₀ ℕ) (n : Freq J) : ℂ :=
  α.prod fun j m => (Complex.I * (n j : ℂ)) ^ m / (m.factorial : ℂ)

def jet (p : Poly J) (α : J →₀ ℕ) (u : Torus J) : ℂ :=
  p.sum fun n c => c * symbol α n * wave n u

/-- 原题半范数 ‖p‖_N ≤ r 的闭球。对所有 u 和所有有限子和取上界
即对整个环面取上确界。多项式只涉及有限个变量，各阶只有有限项非零，
且环面紧致，故此上确界即原题的最大值。 -/
def BallN (p : Poly J) (N : ℕ) (r : ℝ) : Prop :=
  ∀ (u : Torus J) (A : Finset (Index J N)), (∑ α ∈ A, ‖jet p α.val u‖) ≤ r

/-- 拓扑由可数族半范数生成，故用 Cauchy 序列构造完备化。 -/
def SmoothCauchy (p : ℕ → Poly J) : Prop :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K, BallN (p i - p j) N ε

abbrev Rep (J : Type) := {p : ℕ → Poly J // SmoothCauchy p}

def Same (p q : Rep J) : Prop :=
  ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, BallN (p.val i - q.val i) N ε

def Smooth (J : Type) := Quot (@Same J)

open scoped Classical in
def probe (b : Poly J) : C(Torus J, ℂ) :=
  b.sum fun n c => c • wave n

/-- 任意 J 上使用乘积拓扑的 Borel σ 代数。 -/
def cost (b : Poly J) : ℝ :=
  letI : MeasurableSpace (Torus J) := borel _
  letI : BorelSpace (Torus J) := ⟨rfl⟩
  ∫ u, ‖probe b u‖ ∂(Measure.haarMeasure ⊤)

/-- 用测试多项式 b 的频率 n 配对待测系数的频率 -n。 -/
def pairing (a : Freq J → ℂ) (α : J →₀ ℕ) (b : Poly J) : ℂ :=
  b.sum fun n c => c * (a (-n) * symbol α (-n))

def Test (a : Freq J → ℂ) (N : ℕ) (r : ℝ) : Prop :=
  ∀ (b : Poly J) (A : Finset (Index J N)),
    (∑ α ∈ A, ‖pairing a α.val b‖) ≤ r * cost b

/-- 纯系数条件。每个精度 k 可用一个有限向量修正系数，
使余项对所有有限测试满足 0 到 k 阶的统一估计。 -/
def Criterion (a : Freq J → ℂ) : Prop :=
  ∀ k : ℕ, ∃ d : Poly J, ∀ N ≤ k, Test (a - ⇑d) N (1 / ((k : ℝ) + 1))

/-- 完备化到上述系数空间的双射在每个频率上取代表序列的系数极限。 -/
theorem main : ∀ J : Type, ∃ e : Smooth J ≃ {a : Freq J → ℂ // Criterion a},
    ∀ (p : Rep J) (n : Freq J),
      Tendsto (fun i => p.val i n) atTop (𝓝 ((e (Quot.mk Same p)).val n)) := by
  sorry

end
end OMA.S_mo_345734_c2
