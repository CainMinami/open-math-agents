-- corrects: oeis-a138356
import Mathlib

/-!
# OEIS A138356 · USp(4) 特征多项式的二次项矩

https://oeis.org/A138356
采用 Kedlaya–Sutherland, Hyperelliptic curves, L-polynomials, and random matrices
(https://arxiv.org/abs/0803.4462) 公式 (4) 的 Haar 共轭类分布及猜想 3 的一般情形。
这里用 Weyl 角密度直接定义随机共轭类的期望。对角矩阵是类代表，特征多项式
在共轭下不变。Weyl 积分公式本身不在结论内。

曲线以整数模型 y² = f(x) 表示，取光滑射影完备化。按系数最大绝对值排序，
在次数 5 或 6 的无重根模型中取相对密度。每条曲线略去 2 和模型降次或
出现重根的有限多个素数。广义 Sato–Tate 假设是完整归一化多项式的
等分布，作用于连续检验函数（系数由 Weil 界一致控制）。矩公式无条件成立。
-/

noncomputable section
namespace OMA.S_oeis_a138356_c2

open Filter Polynomial Real
open scoped ComplexConjugate

def c (i : ℕ) : ℤ := if i % 2 = 0 then (catalan (i / 2) : ℤ) else 0

def a (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * 2 ^ (n - i) *
    (c i * c (i + 2) - c (i + 1) ^ 2)

def phase (x : ℝ) : ℂ := ↑(cos x) + ↑(sin x) * Complex.I

def torus (x y : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  let d : Fin 2 → ℂ := ![phase x, phase y]
  Matrix.diagonal (Sum.elim d (fun i => conj (d i)))

def spectrum (x y : ℝ) (i : Fin 5) : ℝ :=
  ((torus x y).charpoly.coeff i.val).re

def w (x : ℝ) : ℝ := 2 / π * sin x ^ 2

def weyl (F : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
    F x y * (2 * cos x - 2 * cos y) ^ 2 * w x * w y) / 2

abbrev Model := Fin 7 → ℤ

def equation (f : Model) : ℤ[X] :=
  ∑ i : Fin 7, C (f i) * X ^ i.val

def genusTwo (f : Model) : Prop :=
  ((equation f).natDegree = 5 ∨ (equation f).natDegree = 6) ∧
  ((equation f).map (Int.castRingHom ℚ)).Separable

def good (f : Model) (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧
    let g := (equation f).map (Int.castRingHom (ZMod p))
    g.natDegree = (equation f).natDegree ∧ g.Separable

/-- 无穷远点由局部坐标 Y = y/x³ 在 1/x = 0 时的方程 Y² = f₆ 给出。 -/
def points (f : Model) (K : Type) [Field K] [Finite K] : ℕ :=
  Nat.card {z : K × K // z.2 ^ 2 = (equation f).eval₂ (Int.castRingHom K) z.1} +
  Nat.card {z : K // z ^ 2 = (f 6 : K)}

/-- 由前两个点数和函数方程给出的亏格 2 zeta 分子。只在好素数处使用。 -/
def Lpoly (f : Model) (p : ℕ) : ℝ[X] :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    let b : ℝ := (points f (GaloisField p 1) : ℝ) - p - 1
    let d : ℝ := (points f (GaloisField p 2) : ℝ) - (p : ℝ)^2 - 1
    1 + C b * X + C ((b^2 + d) / 2) * X^2 +
      C (p * b) * X^3 + C ((p : ℝ)^2) * X^4
  else 0

def normalized (f : Model) (p : ℕ) (i : Fin 5) : ℝ :=
  ((Lpoly f p).comp (C (Real.sqrt p)⁻¹ * X)).coeff i.val

open Classical in
def primeMean (f : Model) (N : ℕ) (g : ℕ → ℝ) : ℝ :=
  let P := (Finset.range (N + 1)).filter (good f)
  (∑ p ∈ P, g p) / P.card

def satoTate (f : Model) : Prop :=
  ∀ F : (Fin 5 → ℝ) → ℝ, Continuous F →
    Tendsto (fun N => primeMean f N (fun p => F (normalized f p))) atTop
      (nhds (weyl (fun x y => F (spectrum x y))))

open Classical in
def densityOne (S : Set Model) : Prop :=
  Tendsto (fun H : ℕ =>
    let B := (Finset.Icc (fun _ : Fin 7 => -(H : ℤ)) (fun _ => (H : ℤ))).filter genusTwo
    ((B.filter (· ∈ S)).card : ℝ) / B.card) atTop (nhds 1)

def almostAll (P : Model → Prop) : Prop :=
  ∃ S : Set Model, densityOne S ∧ ∀ f ∈ S, genusTwo f → P f

theorem main :
    (∀ x y, torus x y ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ ∧
      torus x y ∈ Matrix.symplecticGroup (Fin 2) ℂ) ∧
    (∀ n : ℕ, weyl (fun x y => spectrum x y 2 ^ n) = (a n : ℝ)) ∧
    (almostAll satoTate → almostAll (fun f => ∀ n : ℕ,
      Tendsto (fun N => primeMean f N (fun p => normalized f p 2 ^ n))
        atTop (nhds (a n : ℝ)))) := by sorry

end OMA.S_oeis_a138356_c2
