-- corrects: mo-297439
import Mathlib

/-!
# 映射度为 2 的 Hermitian 二次映射

https://mathoverflow.net/questions/297439

取 m = n - 1。原题最后一问是能否在 n ≥ 3 时实现映射度 2。
肯定答案同时否定了映射度只能是 0 或 ±1 的猜想。

这里采用映射度的正则值定义。源空间取复定向，球面取外法向量在先的边界定向。
Hermitian 二次型满足 F(λz) = |λ|² F(z)，故非零向量的像所指的方向只依赖复直线，
给出 [z] ↦ F(z)/‖F(z)‖ 从 ℂPᵐ 到 S²ᵐ 的映射。

取保定向的实线性坐标变换 R，记 G = RF。它在方向球面上诱导保定向微分同胚，
可将选定的正则值移到北极。要求该值避开超平面 z₀ = 0 的像，从而其每个原像
都有唯一代表元 (1,w)。这样的选取总是可行的，因临界值集与该超平面的像均为零测集。
在北半球坐标 Gᵢ/G₀ (i > 0) 中，北极原像处的微分矩阵等于下方的 Jacobian
除以正数 G₀。因此两者行列式的符号相同。
-/

namespace OMA.S_mo_297439_c2

noncomputable section

variable {m : ℕ}

/-- 每个实分量都是一个 Hermitian 形式在对角线上的取值。 -/
def HermitianComponents (F : (Fin (m+1) → ℂ) → Fin (2*m+1) → ℝ) : Prop :=
  ∀ k, ∃ a : Matrix (Fin (m+1)) (Fin (m+1)) ℂ,
    (∀ i j, a i j = star (a j i)) ∧
    ∀ z, (F z k : ℂ) = ∑ i, ∑ j, a i j * z i * star (z j)

def north (v : Fin (2*m+1) → ℝ) : Prop :=
  0 < v 0 ∧ ∀ i : Fin (2*m), v i.succ = 0

/-- 按复坐标依次排列的实基，每一对为 1 和 I。 -/
def direction (j : Fin (2*m)) (i : Fin m) : ℂ :=
  if j.val = 2*i.val then 1 else if j.val = 2*i.val+1 then Complex.I else 0

def jacobian (G : (Fin (m+1) → ℂ) → Fin (2*m+1) → ℝ) (w : Fin m → ℂ) :
    Matrix (Fin (2*m)) (Fin (2*m)) ℝ :=
  Matrix.of fun i j ↦ deriv (fun t : ℝ ↦
    G (Fin.cons (1 : ℂ) (fun k ↦ w k + (t : ℂ) * direction j k)) i.succ) 0

/-- 对诱导映射在一个正则值处的全部原像作带符号计数。 -/
def HasDegree (F : (Fin (m+1) → ℂ) → Fin (2*m+1) → ℝ) (d : ℤ) : Prop :=
  ∃ (R : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℝ)
    (G : (Fin (m+1) → ℂ) → Fin (2*m+1) → ℝ) (s : Finset (Fin m → ℂ)),
    0 < R.det ∧ (∀ z, G z = R.mulVec (F z)) ∧
    (∀ z, north (G z) → z 0 ≠ 0) ∧
    (∀ w, w ∈ s ↔ north (G (Fin.cons (1 : ℂ) w))) ∧
    (∀ w ∈ s, (jacobian G w).det ≠ 0) ∧
    (∑ w ∈ s, if 0 < (jacobian G w).det then (1 : ℤ) else -1) = d

theorem main : ∃ (m : ℕ) (_ : 2 ≤ m) (F : (Fin (m+1) → ℂ) → Fin (2*m+1) → ℝ),
    HermitianComponents F ∧ IsProperMap F ∧ (∀ z, z ≠ 0 → F z ≠ 0) ∧
    HasDegree F 2 := by sorry

end

end OMA.S_mo_297439_c2
