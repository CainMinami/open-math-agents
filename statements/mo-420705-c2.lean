-- corrects: mo-420705
import Mathlib

/-!
# 局部对称平均与微分形式的 Hodge Laplacian

在任意光滑坐标图内，以递增多指标记录微分形式的系数。图内的平移给出
不同点处系数的比较方式。这里用有限支撑的局部平均，无需选择定向或假设完备。
取正号约定 Δ = δd + dδ。坐标基下写 Eᵢ = dxⁱ ∧，Gₖ 为含体积密度的
k 次形式内积矩阵。由分部积分，d = ∑ Eᵢ ∂ᵢ 的形式伴随为
δ = -Gₖ⁻¹ ∑ Eᵢᵀ ∂ᵢ (Gₖ₊₁ ·)。这里 Gₖ 的矩阵元是逆度量的 k 阶子式乘以
√det g，Gₖ⁻¹ 的矩阵元是度量的相应子式除以 √det g。

直观上，先沿 v 取两个对称点，再从这两点沿 ±w 各走一步。比较两条对角线上的
平均，除以 2r²，极限为 ∂ᵥ(b ∂𝓌 f)。在 δd 和 dδ 中分别以相应的度量系数加权，
就得到只涉及邻点函数值的公式。有限尺度的平均依赖坐标图。
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold

namespace OMA.S_mo_420705_c2

abbrev Coord (m : ℕ) := Fin m → ℝ
abbrev Index (m k : ℕ) := {I : Fin k → Fin m // StrictMono I}
abbrev Form (m k : ℕ) := Index m k → Coord m → ℝ
abbrev Tensor (m : ℕ) := Coord m → Matrix (Fin m) (Fin m) ℝ

variable {m k : ℕ}

/-- 图内的黎曼度量。 -/
structure MetricData (U : Set (Coord m)) where
  g : Tensor m
  positive : ∀ y ∈ U, (g y).PosDef
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) U

def vol (g : Tensor m) (y : Coord m) := Real.sqrt (g y).det

def gram (g : Tensor m) (I J : Index m k) (y : Coord m) : ℝ :=
  vol g y * (((g y)⁻¹).submatrix I.val J.val).det

def gramInv (g : Tensor m) (I J : Index m k) (y : Coord m) : ℝ :=
  (vol g y)⁻¹ * ((g y).submatrix I.val J.val).det

/-- 外乘 dxⁱ 的矩阵元。 -/
def wedgeEntry (i : Fin m) (J : Index m (k+1)) (I : Index m k) : ℝ :=
  ∑ r : Fin (k+1), if J.val r = i ∧ (∀ l, J.val (r.succAbove l) = I.val l)
    then (-1 : ℝ) ^ r.val else 0

def axis (i : Fin m) : Coord m := Pi.single i 1

def diff (v : Coord m) (f : Coord m → ℝ) (x : Coord m) : ℝ :=
  fderiv ℝ f x v

abbrev Up (m k : ℕ) := Fin m × Index m k
abbrev Down (m k : ℕ) := Fin m × Index m k × Index m (k+1) × Index m (k+1)

def outer (g : Tensor m) (I : Index m k) (s : Down m k) (x : Coord m) : ℝ :=
  -gramInv g I s.2.1 x * wedgeEntry s.1 s.2.2.1 s.2.1

def innerWeight (g : Tensor m) (s : Down m k) : Coord m → ℝ :=
  gram g s.2.2.1 s.2.2.2

def exterior (a : Form m k) : Form m (k+1) :=
  fun J x => ∑ t : Up m k, wedgeEntry t.1 J t.2 * diff (axis t.1) (a t.2) x

def codiff (g : Tensor m) (a : Form m (k+1)) : Form m k :=
  fun I x => ∑ s : Down m k, outer g I s x *
    diff (axis s.1) (innerWeight g s * a s.2.2.2) x

def hodge (g : Tensor m) (a : Form m (k+1)) : Form m (k+1) :=
  codiff g (exterior a) + exterior (codiff g a)

/-- 两个对称邻点处的算术平均，形式系数 f 在端点取值，权重 b 在中间点取值。 -/
def meanPair (v w : Coord m) (b f : Coord m → ℝ) (x : Coord m) (r : ℝ) : ℝ :=
  (b (x + r • v) * f (x + r • (v + w)) +
   b (x + r • (-v)) * f (x + r • (-(v + w)))) / 2

/-- 比较平行四边形两条对角线上的平均。v = w 时第二组端点都在中心。 -/
def compareMeans (v w : Coord m) (b f : Coord m → ℝ) (x : Coord m) (r : ℝ) : ℝ :=
  (meanPair v w b f x r - meanPair v (-w) b f x r) / (2 * r^2)

/-- 只用同一尺度的局部取值。两项分别对应先外微分和先余微分。 -/
def localComparison (g : Tensor m) (a : Form m (k+1)) (J : Index m (k+1))
    (x : Coord m) (r : ℝ) : ℝ :=
  (∑ s : Down m (k+1), outer g J s x *
    ∑ t : Up m (k+1), compareMeans (axis s.1) (axis t.1)
      (fun y => innerWeight g s y * wedgeEntry t.1 s.2.2.2 t.2) (a t.2) x r) +
  (∑ t : Up m k, wedgeEntry t.1 J t.2 *
    ∑ s : Down m k, compareMeans (axis t.1) (axis s.1)
      (outer g t.2 s) (innerWeight g s * a s.2.2.2) x r)

/-- 任意流形图内，任意正次数的形式（k = 0 给出一形式）的局部平均公式。
α I 是该图坐标余标架下的系数函数，图外的取值无关。 -/
theorem main :
    ∀ (m k : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coord m) M]
    [IsManifold 𝓘(ℝ, Coord m) ∞ M]
    (p : M) (g : MetricData (chartAt (Coord m) p).target)
    (α : Index m (k+1) → M → ℝ)
    (_hα : ∀ I, ContDiffOn ℝ 2 (α I ∘ (chartAt (Coord m) p).symm)
      (chartAt (Coord m) p).target) (J : Index m (k+1)),
    let x := chartAt (Coord m) p p
    let a : Form m (k+1) := fun I => α I ∘ (chartAt (Coord m) p).symm
    Tendsto (localComparison g.g a J x) (𝓝[>] 0) (𝓝 (hodge g.g a J x)) := by sorry

end OMA.S_mo_420705_c2
