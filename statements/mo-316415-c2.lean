-- corrects: mo-316415
import Mathlib

/-!
MathOverflow 316415, https://mathoverflow.net/questions/316415

给出适用于仿射空间的 Bernstein–Kushnirenko 型上界。取所有方程的支撑
与原点的凸包 P，使用 d 个相同多面体 P 的混合体积，即 d! 乘以其体积。
加入原点使得坐标为零的根也能计入。零维性用复坐标代数有限维表述。
允许任意复系数，因而也适用于稀疏实系数和系数间存在约束的情形。
-/

namespace OMA.S_mo_316415_c2

open MvPolynomial MeasureTheory

/-- 整数指数向量在实空间中的像。 -/
def exponent {d : ℕ} (a : Fin d →₀ ℕ) : Fin d → ℝ := fun i => a i

/-- 超定零维系统的不同复仿射根数不超过公共牛顿多面体的归一化体积。 -/
theorem main :
    ∀ (d m : ℕ), d < m → ∀ (p : Fin m → MvPolynomial (Fin d) ℂ),
      Module.Finite ℂ (MvPolynomial (Fin d) ℂ ⧸ Ideal.span (Set.range p)) →
      let A := insert (0 : Fin d →₀ ℕ) (Finset.univ.biUnion fun i => (p i).support)
      let P := convexHull ℝ (exponent '' (A : Set (Fin d →₀ ℕ)))
      let Z := {x : Fin d → ℂ | ∀ i, eval x (p i) = 0}
      Z.Finite ∧ (Z.ncard : ℝ) ≤ (d.factorial : ℝ) * volume.real P := by
  sorry

end OMA.S_mo_316415_c2
