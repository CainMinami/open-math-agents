-- corrects: mo-344092
import Mathlib

/-!
# 混合判别式与超行列式
https://mathoverflow.net/questions/344092

采用两种常见约定。
* Cayley 第一超行列式固定第一指标，奇数阶也保留该公式
  （Amanov–Yeliussizov, arXiv:2107.08864, §3.5.3）。
  三阶时它是混合判别式的未归一化版本。除以 n! 即为归一化版本。
* 几何超行列式是 Segre 对偶超曲面的定义方程，允许相差非零常数
  （GKZ, Discriminants, Resultants, and Multidimensional Determinants, Ch. 14）。
  例如两个 2×2 切片给出二元二次式，混合判别式取其混合项系数，
  几何超行列式取其判别式。
  边长至少为 3 的三阶单位对角张量在三个互异的坐标点组成的射影点处
  退化，但其未归一化混合判别式为 1。

一般几何算法在所有射影坐标图上消去奇点。逐次取次数上界 b，把所有次数
不超过 b 的单项式分别代入各图，按幂次收集有理系数，求公共零空间。
每次只有有限列，每列只有有限支撑。首次出现非零解时即可代入给定张量。
下文独立证明搜索终止，并证明对于任何按消失理想生成元定义的 GKZ 方程，
搜索结果与其相伴。无需在算法中输入生成元或预知次数。
-/

namespace OMA.S_mo_344092_c2

open MvPolynomial Equiv Finset
noncomputable section

variable {n k d : ℕ}

abbrev Slices (n : ℕ) := Fin n → Matrix (Fin n) (Fin n) ℂ

def mixed (A : Slices n) : ℂ :=
  coeff (∑ i : Fin n, Finsupp.single i 1)
    (Matrix.of fun i j => ∑ l : Fin n, X l * C (A l i j)).det

/-- 共 k+2 个指标，第一指标固定，余下的指标分别交替化。 -/
abbrev Cube (k n : ℕ) := Fin n → (Fin k → Fin n) → Fin n → ℂ

def cayley (T : Cube k n) : ℂ :=
  ∑ σ : Fin k → Perm (Fin n), ∑ τ : Perm (Fin n),
    ((∏ a, ((Perm.sign (σ a) : ℤ) : ℂ)) * (Perm.sign τ : ℤ)) *
      ∏ j, T j (fun a => σ a j) (τ j)

def byDeterminants (T : Cube k n) : ℂ :=
  ∑ σ : Fin k → Perm (Fin n), (∏ a, ((Perm.sign (σ a) : ℤ) : ℂ)) *
    (Matrix.of fun i j => T j (fun a => σ a j) i).det

def asCube (A : Slices n) : Cube 1 n := fun j v i => A j i (v 0)

/-- Cayley 的 2×2×2 几何超行列式的四次多项式。 -/
def quartic (A : Slices 2) : ℂ :=
  let a := A 0 0 0
  let b := A 0 0 1
  let c := A 0 1 0
  let e := A 0 1 1
  let f := A 1 0 0
  let g := A 1 0 1
  let h := A 1 1 0
  let l := A 1 1 1
  (a*l)^2 + (b*h)^2 + (c*g)^2 + (e*f)^2 -
    2*(a*l*b*h + a*l*c*g + a*l*e*f + b*h*c*g + b*h*e*f + c*g*e*f) +
    4*(a*e*g*h + b*c*f*l)

abbrev Cell (d n : ℕ) := Fin d → Fin n
abbrev Off (p : Cell d n) := {m : Cell d n // m ≠ p}
abbrev Equation (d n : ℕ) := MvPolynomial (Cell d n) ℚ

def tensor (A : Slices n) (m : Cell 3 n) : ℂ := A (m 0) (m 1) (m 2)

def diagonalSlices (n : ℕ) : Slices n :=
  fun l => Matrix.of fun i j => if i = j ∧ l = j then 1 else 0

/-- 在每个因子中取第 p i 个坐标为 1。与 p 恰差一位的单元标记仿射坐标。 -/
def singles (p : Cell d n) : Finset (Off p) :=
  univ.filter fun j => (univ.filter fun i => j.val i ≠ p i).card = 1

/-- 单元 m 的多重仿射单项式中出现的变量。 -/
def factors (p : Cell d n) (m : Off p) : Finset (Off p) :=
  (singles p).filter fun j => ∀ i, j.val i = p i ∨ j.val i = m.val i

variable {R : Type} [CommRing R]

def nonconstant (p : Cell d n) (a x : Off p → R) : R :=
  ∑ m, a m * ∏ j ∈ factors p m, x j

/-- 二次及更高次部分对坐标 j 的偏导数。 -/
def higherPartial (p : Cell d n) (a x : Off p → R) (j : Off p) : R :=
  ∑ m ∈ univ.filter (fun m => m ∉ singles p ∧ j ∈ factors p m),
    a m * ∏ l ∈ (factors p m).erase j, x l

/-- 多重线性形式在某一射影点的值及全部仿射一阶偏导数为零。
x 在非一次项处的取值不参与计算。 -/
def Degenerate (T : Cell d n → ℂ) : Prop :=
  ∃ (p : Cell d n) (x : Off p → ℂ),
    T p + nonconstant p (fun m => T m.val) x = 0 ∧
    ∀ j ∈ singles p, T j.val + higherPartial p (fun m => T m.val) x j = 0

/-- 参数 z 的一次项位置存放奇点坐标，其他位置存放自由系数。 -/
def fill (p : Cell d n) (z : Off p → R) (j : Off p) : R :=
  if j ∈ singles p then -higherPartial p z z j else z j

def chart (p : Cell d n) (z : Off p → R) (m : Cell d n) : R :=
  if h : m ≠ p then fill p z ⟨m,h⟩ else -nonconstant p (fill p z) z

def Vanishes (P : Equation d n) : Prop :=
  ∀ T : Cell d n → ℂ, Degenerate T → aeval T P = 0

/-- 在次数有界的有理向量空间上做符号代入。 -/
def system (d n b : ℕ) :
    restrictTotalDegree (Cell d n) ℚ b →ₗ[ℚ] ((p : Cell d n) → MvPolynomial (Off p) ℚ) :=
  LinearMap.pi fun p =>
    (aeval (chart p (X : Off p → MvPolynomial (Off p) ℚ))).toLinearMap.comp
      (restrictTotalDegree (Cell d n) ℚ b).subtype

/-- 枚举总次数至多 b 的幂向量。 -/
def powers (d n b : ℕ) : Finset (Cell d n →₀ ℕ) :=
  ((univ : Finset (Cell d n → Fin (b+1))).image fun v =>
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)).filter
      fun e => e.sum (fun _ r => r) ≤ b

def coordinates (d n b : ℕ) (P : restrictTotalDegree (Cell d n) ℚ b)
    (e : powers d n b) : ℚ := coeff e.val P.val

def columnPoly (p : Cell d n) (e : Cell d n →₀ ℕ) : MvPolynomial (Off p) ℚ :=
  aeval (chart p (X : Off p → MvPolynomial (Off p) ℚ))
    (monomial e (1 : ℚ))

def rows (p : Cell d n) (b : ℕ) : Finset (Off p →₀ ℕ) :=
  (powers d n b).biUnion fun e => (columnPoly p e).support

/-- 各图按行拼接，列对应候选方程的单项式。 -/
def elimination (d n b : ℕ) :
    Matrix ((p : Cell d n) × ↥(rows p b)) ↥(powers d n b) ℚ :=
  Matrix.of fun r e => coeff r.2.val (columnPoly r.1 e.val)

def FirstKernel (b : ℕ) (P : restrictTotalDegree (Cell d n) ℚ b) : Prop :=
  P ≠ 0 ∧ system d n b P = 0 ∧ ∀ a < b, LinearMap.ker (system d n a) = ⊥

/-- 几何超行列式按退化轨迹的消失理想的生成元定义。 -/
def IsGKZ (H : Equation d n) : Prop :=
  H ≠ 0 ∧ ∀ Q : Equation d n, Vanishes Q ↔ H ∣ Q

theorem main :
    (∀ (n : ℕ) (A : Slices n), mixed A = cayley (asCube A)) ∧
    (∀ (k n : ℕ) (T : Cube k n), cayley T = byDeterminants T) ∧
    (∀ A : Slices 2, quartic A = mixed A ^ 2 - 4 * (A 0).det * (A 1).det) ∧
    (∀ n : ℕ, 3 ≤ n → mixed (diagonalSlices n) = 1 ∧
      Degenerate (tensor (diagonalSlices n))) ∧
    ∀ (d n : ℕ), 2 ≤ d → 0 < n →
      (∀ b, Function.Bijective (coordinates d n b)) ∧
      (∀ (b : ℕ) (P : restrictTotalDegree (Cell d n) ℚ b),
        (elimination d n b).mulVec (coordinates d n b P) = 0 ↔ system d n b P = 0) ∧
      (∀ (b : ℕ) (P : restrictTotalDegree (Cell d n) ℚ b),
        system d n b P = 0 ↔ Vanishes P.val) ∧
      (∃ (b : ℕ) (P : restrictTotalDegree (Cell d n) ℚ b), FirstKernel b P) ∧
      (∀ (b : ℕ) (P : restrictTotalDegree (Cell d n) ℚ b), FirstKernel b P →
        Vanishes P.val ∧
        (∀ Q : Equation d n, Q ≠ 0 → Vanishes Q → b ≤ Q.totalDegree) ∧
        ∀ H : Equation d n, IsGKZ H → ∃ c : ℚ, c ≠ 0 ∧ P.val = C c * H) := by
  sorry

end
end OMA.S_mo_344092_c2
