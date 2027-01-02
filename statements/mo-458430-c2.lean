-- corrects: mo-458430
import Mathlib

/-!
# 万有 theta 除子与固定扭截面的交轨迹
https://mathoverflow.net/questions/458430

在使特征与截面都有标记的细水平结构下，取 Siegel 模簇的解析周期覆盖。
记 T = X + iY。用 Riemann 级数在 Tu + v 处的零点定义交轨迹的原像。
Y 的正定性用相对于欧氏平方范数的正下界表示。

交轨迹闭。平移后是奇半特征时，交轨迹覆盖整个基底，其余情形下交轨迹无处稠密。
特别地，阶大于 2 的截面总给出真子集。若投影至椭圆因子 E 后得到奇半特征，
则交轨迹包含相应的乘积分解子族 E × B，且 B 上的扭坐标不受限制。
这些结论在周期覆盖上表述，适用于任意进一步的水平细化。

相关文献中，Boxall 与 Grant 在《Theta Functions and Singular Torsion on Elliptic
Curves》§§3–4 研究了亏格二的 theta 常数乘积及其在乘积轨迹附近的行为。
https://math.colorado.edu/~grant/publications/singular.pdf
-/

namespace OMA.S_mo_458430_c2
noncomputable section

abbrev Vec (g : ℕ) := Fin g → ℝ
abbrev Mat (g : ℕ) := Matrix (Fin g) (Fin g) ℝ
variable {g : ℕ}

def form (M : Mat g) (x y : Vec g) : ℝ := ∑ i, ∑ j, M i j * x i * y j
def quad (M : Mat g) (x : Vec g) : ℝ := form M x x
def sqLen (x : Vec g) : ℝ := ∑ i, x i ^ 2
def dot (x y : Vec g) : ℝ := ∑ i, x i * y i

abbrev Siegel (g : ℕ) := {T : Mat g × Mat g //
  T.1.IsSymm ∧ T.2.IsSymm ∧ ∃ c : ℝ, 0 < c ∧ ∀ x, c * sqLen x ≤ quad T.2 x}

def liftVec (n : Fin g → ℤ) (a : Vec g) : Vec g := fun i => n i + a i

def wave (r s : ℝ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * (Complex.I * r - s))

/-- 截面的坐标为 (u,v)，除子的特征为 (e,d)。 -/
def locus (e d u v : Vec g) : Set (Siegel g) :=
  {T | (∑' n : Fin g → ℤ, let x := liftVec n e
      wave (quad T.val.1 x + 2 * form T.val.1 x u + 2 * dot x (d + v))
           (quad T.val.2 x + 2 * form T.val.2 x u)) = 0}

def oddHalf (a b : Vec g) : Prop :=
  (∀ i, ∃ k : ℤ, 2 * a i = k) ∧ (∀ i, ∃ l : ℤ, 2 * b i = l) ∧
  ∃ m : ℤ, 4 * dot a b = 1 + 2 * m

def splitAt (i : Fin g) : Set (Siegel g) :=
  {T | ∀ j, j ≠ i → T.val.1 i j = 0 ∧ T.val.2 i j = 0}

theorem main : ∀ (g N : ℕ) (_ : 0 < g) (_ : 0 < N) (p q e d : Fin g → ℤ),
    let u : Vec g := fun i => (p i : ℝ) / N
    let v : Vec g := fun i => (q i : ℝ) / N
    let a : Vec g := fun i => (e i : ℝ) / 2
    let b : Vec g := fun i => (d i : ℝ) / 2
    let Z := locus a b u v
    IsClosed Z ∧
    (Z = Set.univ ↔ oddHalf (a + u) (b + v)) ∧
    (¬ oddHalf (a + u) (b + v) → interior Z = ∅) ∧
    ((∃ i, ¬ (N : ℤ) ∣ 2 * p i ∨ ¬ (N : ℤ) ∣ 2 * q i) → interior Z = ∅) ∧
    ∀ i, (∃ k : ℤ, (a + u) i = k + 1 / 2) →
      (∃ l : ℤ, (b + v) i = l + 1 / 2) → Z.Nonempty ∧ splitAt i ⊆ Z := by sorry

end
end OMA.S_mo_458430_c2
