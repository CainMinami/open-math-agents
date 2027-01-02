-- corrects: mo-89075
import Mathlib

/-!
MathOverflow 89075，Sp(4) 中 Levi 子群为 GL(1) × Sp(2) 的例子。

取两组四维向量 x,y，令 t = xᵀJy。用辛形式把 Lie 代数与对称张量等同，
轨道参数化为 B = xyᵀ + yxᵀ。当 t ≠ 0 时，BJ 在 x,y 上的特征值为 -t,t，
在它们的辛正交补上为零。反过来，用辛特征基可以得到这样的 x,y。
用全部矩阵元作坐标，因而对称性也包含在 pull 的核中。

Jprime 取所有在非零参数轨道族上消失的多项式 H(B,u)，令 u = 0 后所得的理想。
主定理把它算为 ker(pull) + (delta)。T 是轨道族图像闭包的坐标环，
它是 ℂ[u] 上的无挠代数，其中 u 作用为 t。平坦零纤维的坐标环是 T/tT。
S 是只用 B 的矩阵元生成的子代数，Jlim 在 S 上给出 S ∩ tT。

双覆盖 Y'₀ 采用 T*ℙ³ 仿射化的秩至多一、迹为零的矩阵模型。
xyᵀ 的各项生成平衡多项式环 R，对应于 (x,y) ↦ (cx,c⁻¹y) 的不变量。
xyᵀJ 的迹为 -t，故双覆盖坐标环是 R/tR。交换 x,y 给出覆盖对合。
遗忘两因子的次序，得到 Jordan 型 (2,2) 的轨道闭包 Y₀，其坐标环是
S 在 R/tR 中的像，核由 Yrel 给出。

以下用代表元表达商空间上的线性同构。核与满射条件给出 S/Jlim ≃ R/tR，
且同构与一切辛代换相容，不要求保持分次。对合平均恢复到 Y₀ 的自然限制。
从 Z'₀ 的坐标环到 Y₀ 的坐标环的核非零，且其平方为零。
-/
namespace OMA.S_mo_89075_c2
noncomputable section
open MvPolynomial

abbrev I := Fin 4
abbrev P := MvPolynomial (Bool × I) ℂ
def m (i j : I) : P := X (false,i) * X (true,j)
def sym (i j : I) : P := m i j + m j i
def t : P := m 0 1 - m 1 0 + (m 2 3 - m 3 2)
def R : Subalgebra ℂ P := Algebra.adjoin ℂ {p | ∃ i j, p = m i j}
def S : Subalgebra ℂ P := Algebra.adjoin ℂ {p | ∃ i j, p = sym i j}
def T : Subalgebra ℂ P := Algebra.adjoin ℂ (insert t {p | ∃ i j, p = sym i j})

def Jlim (p : P) : Prop := ∃ q ∈ T, p = t * q
def Yrel (p : P) : Prop := ∃ q ∈ R, p = t * q
def flipXY : P →ₐ[ℂ] P := rename (fun a => (!a.1, a.2))

abbrev A := MvPolynomial (I × I) ℂ
abbrev Family := MvPolynomial (Option (I × I)) ℂ
def pull : A →ₐ[ℂ] P := aeval (fun ij => sym ij.1 ij.2)
def graphMap : Family →ₐ[ℂ] P :=
  aeval (fun o => match o with
    | none => t
    | some ij => sym ij.1 ij.2)
def atZero : Family →ₐ[ℂ] A :=
  aeval (fun o => match o with
    | none => 0
    | some ij => X ij)

def minor (i j k l : I) : A := X (i,l) * X (j,k) - X (i,k) * X (j,l)
def delta : A := minor 0 1 0 1 + 2 * minor 0 1 2 3 + minor 2 3 2 3

abbrev Mat := I → I → ℂ
def J (i j : I) : ℂ :=
  if (i,j) = (0,1) ∨ (i,j) = (2,3) then 1
  else if (i,j) = (1,0) ∨ (i,j) = (3,2) then -1 else 0
def symplectic (g : Mat) : Prop :=
  ∀ i j, g i 0 * g j 1 - g i 1 * g j 0 + (g i 2 * g j 3 - g i 3 * g j 2) = J i j
def act (g : Mat) : P →ₐ[ℂ] P :=
  aeval (fun a => ∑ j : I, C (g a.2 j) * X (a.1,j))

/-- g 的行是辛基。对称张量坐标下取 gᵀ · u(e₀e₁ᵀ + e₁e₀ᵀ) · g。 -/
def orbit (g : Mat) (u : ℂ) : Option (I × I) → ℂ
  | none => u
  | some (i,j) => u * (g 0 i * g 1 j + g 1 i * g 0 j)

def Jprime (f : A) : Prop :=
  ∃ H : Family, atZero H = f ∧
    ∀ g : Mat, symplectic g → ∀ u : ℂ, u ≠ 0 → eval (orbit g u) H = 0

theorem main :
    pull.range = S ∧ pull delta = t ^ 2 ∧
    (∀ f : A, (Jprime f ↔ Jlim (pull f)) ∧
      (Jprime f ↔ ∃ h : A, pull (f - delta*h) = 0)) ∧
    (∀ p ∈ S, Jlim p ↔ ∃ q ∈ S, p = t ^ 2 * q) ∧
    (∀ p ∈ T, ∃ s ∈ S, Jlim (p - s)) ∧
    (∀ p ∈ S, ∀ q ∈ S, Yrel p → Yrel q → Jlim (p*q)) ∧
    (∃ p ∈ S, Yrel p ∧ ¬ Jlim p) ∧
    (∃ F : P →ₗ[ℂ] P,
      (∀ p ∈ S, F p ∈ R ∧ F p + flipXY (F p) = p + p ∧
        (Yrel (F p) ↔ Jlim p)) ∧
      (∀ q ∈ R, ∃ p ∈ S, Yrel (F p - q)) ∧
      (∀ g : Mat, symplectic g →
        act g t = t ∧ (∀ q ∈ R, act g q ∈ R) ∧
        ∀ p ∈ S, act g p ∈ S ∧ F (act g p) = act g (F p))) := by sorry

end
end OMA.S_mo_89075_c2
