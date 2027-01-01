-- corrects: mo-510146
import Mathlib

/-!
# Eguchi–Hanson 与 Burns 度量的光滑填充
原题 https://mathoverflow.net/questions/510146

使用 ℙ¹ 的两个标准仿射图。各图上的总空间是 ℂ²，坐标 (x,z) 为底点和纤维。
在交叠区用 (1/x,x^m z) 粘合得到 O(-m)。在去掉原点的 ℂ² 上，第一张图的
商映射为 (b,c) ↦ (c/b,b^m)，第二张图交换 b 和 c。故 Hopf 相位 ψ/2
在商纤维上的角坐标为 mψ/2。这里的唯一性指保持 Hopf 纤维的循环商。

取 t² = r² - a² = W，R = r²，S = t² + n a²，F = W S / R²。
LeBrun 的度量为 dr²/F + R g_FS + R F η²，其中 η 为单位 Hopf 联络。
n = 2 时 F = 1 - a⁴/r⁴，给出 Eguchi–Hanson，n = 1 时 F = 1 - a²/r²，
给出 Burns。下式使用未归一化的纤维标架，J = (1+|x|²)^m conj(z) Dz，
其中 Dz 是协变微分。于是 Re J = t dt，Im J = m W η。
这里直接用坐标图定义度量，要求平方长度在整个切丛图上光滑，对速度为
正定实二次型，并在换图微分下相容。零截面 z = 0 保留整个 ℙ¹。

结论给出 ψ 的商周期 4π/m 和法平面锥角 2πn/m，并独立证明光滑延拓当且仅当
m = n。取 n = 2 得到周期 2π 及对径点识别。取 n = 1 则保持原周期 4π。
径向变量 t 与文献中 ρ² = r²(1 - a⁴/r⁴) 的 ρ 不同，这里保留精确的径向系数。
-/

namespace OMA.S_mo_510146_c2
open scoped ContDiff ComplexConjugate Manifold Topology
open Complex
noncomputable section

abbrev U := ℂ × ℂ

def turn (ψ : ℝ) (p : U) : U :=
  Complex.exp (((ψ / 2 : ℝ) : ℂ) * I) • p

def euler (θ φ ψ : ℝ) : U :=
  turn ψ (Real.cos (θ/2) * Complex.exp (((φ/2 : ℝ) : ℂ) * I),
          Real.sin (θ/2) * Complex.exp ((-(φ/2 : ℝ) : ℂ) * I))

def chartMap (m : ℕ) (p : U) : U := (p.2 / p.1, p.1 ^ m)

def changeChart (m : ℕ) (p : U) : U := (p.1⁻¹, p.1 ^ m * p.2)

/- 用 some x 表示第一张图上的底点，none 表示无穷远点。
   点集上的拓扑由图册给出，纤维坐标在无穷远点使用第二张图的标架。 -/
abbrev Total := Option ℂ × ℂ

def southParam (m : ℕ) (p : U) : Total :=
  if p.1 = 0 then (none, p.2) else (some p.1⁻¹, p.1 ^ m * p.2)

def project (m : ℕ) (p : U) : Total :=
  if p.1 = 0 then (none, p.2 ^ m) else (some (chartMap m p).1, (chartMap m p).2)

def LineManifold (m : ℕ) : Prop :=
  ∃ c : ChartedSpaceCore U Total,
    (∃ e f : PartialEquiv Total U, c.atlas = {e, f} ∧
      e.target = Set.univ ∧ f.target = Set.univ ∧
      (∀ p : U, e.symm p = (some p.1, p.2)) ∧ (∀ p : U, f.symm p = southParam m p)) ∧
    (letI := c.toTopologicalSpace
     letI := c.toChartedSpace
     T2Space Total ∧ IsManifold 𝓘(ℂ, U) ∞ Total ∧ IsManifold 𝓘(ℝ, U) ∞ Total)

def tangentChange (m : ℕ) (p v : U) : U :=
  (-v.1 / p.1^2, p.1 ^ m * (v.2 + m * p.2 * (v.1 / p.1)))

def A (x : ℂ) : ℝ := 1 + normSq x

def W (m : ℕ) (p : U) : ℝ := A p.1 ^ m * normSq p.2

def covD (m : ℕ) (p v : U) : ℂ :=
  v.2 + m * p.2 * (conj p.1 * v.1 / (A p.1 : ℂ))

def J (m : ℕ) (p v : U) : ℂ :=
  ((A p.1 ^ m : ℝ) : ℂ) * conj p.2 * covD m p v

def radial (n : ℕ) (a w : ℝ) : ℝ := (w + a^2) / (w + n * a^2)

def angular (n m : ℕ) (a w : ℝ) : ℝ := (w + n * a^2) / ((w + a^2) * (m : ℝ)^2)

def punctured (n m : ℕ) (a : ℝ) (p v : U) : ℝ :=
  (W m p + a^2) * normSq v.1 / A p.1 ^ 2 +
    (radial n a (W m p) * (J m p v).re ^ 2 +
     angular n m a (W m p) * (J m p v).im ^ 2) / W m p

/- R 表示 r²。profile 2 a R = 1 - a⁴/R²，profile 1 a R = 1 - a²/R。 -/
def profile (n : ℕ) (a R : ℝ) : ℝ :=
  1 + ((n : ℝ) - 2) * a^2 / R + (1 - (n : ℝ)) * a^4 / R^2

def radius (m : ℕ) (a : ℝ) (p : U) : ℝ := Real.sqrt (W m p + a^2)

def hopf (m : ℕ) (p v : U) : ℝ := (J m p v).im / (m * W m p)

def LeBrunFormula (n m : ℕ) (a : ℝ) : Prop :=
  ∀ p v : U, p.2 ≠ 0 →
    let r := radius m a p
    let F := profile n a (r^2)
    let dr := (J m p v).re / r
    HasDerivAt (fun u : ℝ => radius m a (p + u • v)) dr 0 ∧
    punctured n m a p v = dr^2 / F + r^2 * normSq v.1 / A p.1^2 + r^2 * F * hopf m p v ^ 2

/- 沿 Hopf 纤维旋转 ψ 后的相位，以及 x = 0 处法平面的极坐标及其微分。 -/
def phase (m : ℕ) (ψ : ℝ) : ℂ :=
  Complex.exp ((((m : ℝ) * ψ / 2 : ℝ) : ℂ) * I)

def polarPoint (m : ℕ) (t ψ : ℝ) : U := (0, phase m ψ * t)

def polarVelocity (m : ℕ) (t ψ dt dψ : ℝ) : U :=
  (0, phase m ψ * ((dt : ℂ) + I * ↑(t * m * dψ / 2)))

def circleLength (n m : ℕ) (a t : ℝ) : ℝ :=
  (4 * Real.pi / m) * Real.sqrt
    (punctured n m a (polarPoint m t 0) (polarVelocity m t 0 0 1))

def radialLength (n : ℕ) (a t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, Real.sqrt (radial n a (u^2))

def MetricChart (g : U → U → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun y : U × U => g y.1 y.2) ∧
  (∀ p v, v ≠ 0 → 0 < g p v) ∧
  (∀ p v (s : ℝ), g p (s • v) = s^2 * g p v) ∧
  (∀ p v u, g p (v + u) + g p (v - u) = 2 * (g p v + g p u))

def Fills (n m : ℕ) (a : ℝ) : Prop :=
  ∃ g h : U → U → ℝ, MetricChart g ∧ MetricChart h ∧
    (∀ p v, p.1 ≠ 0 → h (changeChart m p) (tangentChange m p v) = g p v) ∧
    (∀ p v, p.2 ≠ 0 → g p v = punctured n m a p v ∧ h p v = punctured n m a p v)

theorem main :
    (∀ θ φ ψ : ℝ, normSq (euler θ φ ψ).1 + normSq (euler θ φ ψ).2 = 1 ∧
      euler θ φ (ψ + 2 * Real.pi) = -euler θ φ ψ ∧
      ∀ s : ℝ, euler θ φ (ψ+s) = euler θ φ ψ ↔ ∃ k : ℤ, s = k * (4 * Real.pi)) ∧
    (∀ m : ℕ, LineManifold m) ∧
    (∀ m : ℕ, ∀ p : U, p.1 ≠ 0 →
      changeChart m (changeChart m p) = p ∧
      ContDiffAt ℂ ∞ (changeChart m) p ∧
      (∀ v : U, HasDerivAt (fun t : ℂ => changeChart m (p + t • v))
        (tangentChange m p v) 0) ∧
      (p.2 ≠ 0 → changeChart m (chartMap m p) = chartMap m p.swap)) ∧
    (∀ p q : U, p ≠ 0 → q ≠ 0 →
      (project 1 p = project 1 q ↔ p = q) ∧
      (project 2 p = project 2 q ↔ p = q ∨ p = -q)) ∧
    (∀ m : ℕ, 0 < m →
      (Set.image (project m) {p : U | p ≠ 0} = {z : Total | z.2 ≠ 0}) ∧
      (∀ (p : U) (ψ : ℝ), p.1 ≠ 0 →
        chartMap m (turn ψ p) = ((chartMap m p).1, phase m ψ * (chartMap m p).2)) ∧
      (∀ s : ℝ, phase m s = 1 ↔ ∃ k : ℤ, s = k * (4 * Real.pi / m)) ∧
      (∀ t ψ dt dψ : ℝ,
        HasDerivAt (fun u : ℝ => polarPoint m (t + u*dt) (ψ + u*dψ))
          (polarVelocity m t ψ dt dψ) 0)) ∧
    (∀ n m : ℕ, 0 < n → 0 < m → ∀ a : ℝ, 0 < a →
      LeBrunFormula n m a ∧
      (∀ t ψ dt dψ : ℝ, t ≠ 0 →
        punctured n m a (polarPoint m t ψ) (polarVelocity m t ψ dt dψ) =
          radial n a (t^2) * dt^2 + t^2 * ((t^2 + n * a^2) / (t^2 + a^2)) * (dψ / 2)^2) ∧
      Filter.Tendsto (fun t => circleLength n m a t / radialLength n a t)
        (𝓝[>] 0) (𝓝 (2 * Real.pi * n / m)) ∧
      (Fills n m a ↔ m = n)) := by sorry

end
end OMA.S_mo_510146_c2
