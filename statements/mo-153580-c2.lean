-- corrects: mo-153580
import Mathlib

/-!
MathOverflow 153580 的 Siegel 情形，任意 g ≥ 1，主极化，满层级 Γ = Sp(2g,ℤ)。
采用 A_g(ℂ) 的解析表示。用 Γ 饱和集表示商上的子集，用经典双陪集
Γ q Γ 给出 Hecke 对应，其中 q 是正乘子的有理辛相似变换。
对应的像可能有多个分支，故分别给出每个提升上的群。这里 H 指泛型
Mumford–Tate 群，选用 Hodge 泛点给出的最小子数据。
-/

namespace OMA.S_mo_153580_c2

noncomputable section

abbrev Idx (g : ℕ) := Fin g ⊕ Fin g
abbrev Mat (g : ℕ) := Matrix (Idx g) (Idx g) ℝ
abbrev Lin (g : ℕ) := (Mat g)ˣ

variable {g : ℕ}

/-- 标准交替形式的矩阵也给出基准复结构。 -/
def omega (g : ℕ) : Mat g := Matrix.J (Fin g) ℝ

def positiveSim (u : Lin g) : Prop :=
  ∃ c : ℝ, 0 < c ∧ u.val.transpose * omega g * u.val = c • omega g

def rationalEntries (m : Mat g) : Prop := ∀ i j, ∃ a : ℚ, m i j = (a : ℝ)

def rationalSim (u : Lin g) : Prop :=
  positiveSim u ∧ rationalEntries u.val ∧ rationalEntries (u⁻¹).val

def gamma (g : ℕ) : Set (Lin g) :=
  {u | u.val.transpose * omega g * u.val = omega g ∧
       (∀ i j, ∃ a : ℤ, u.val i j = (a : ℝ)) ∧
       (∀ i j, ∃ a : ℤ, (u⁻¹).val i j = (a : ℝ))}

/-- Siegel 域的复结构模型，取正乘子实群的轨道。 -/
def siegel (g : ℕ) : Set (Lin g) :=
  {J | ∃ u : Lin g, positiveSim u ∧ J.val = u.val * omega g * (u⁻¹).val}

/-- 矩阵坐标上有理系数多项式所给出的函数。 -/
inductive QPoly : (Lin g → ℝ) → Prop
  | const (a : ℚ) : QPoly (fun _ => (a : ℝ))
  | coord (i j : Idx g) : QPoly (fun u => u.val i j)
  | add {f h} : QPoly f → QPoly h → QPoly (fun u => f u + h u)
  | mul {f h} : QPoly f → QPoly h → QPoly (fun u => f u * h u)

/-- GL 内由有理多项式方程切出的代数子群的实点。 -/
def overQ (H : Subgroup (Lin g)) : Prop :=
  ∀ x, (∀ f, QPoly f → (∀ h ∈ H, f h = 0) → f x = 0) → x ∈ H

/-- 权一 Hodge 结构的 Deligne 环面实点像。可逆性排除了 a = b = 0。 -/
def hodge (J : Lin g) : Set (Lin g) :=
  {u | ∃ a b : ℝ, u.val = a • (1 : Mat g) + b • J.val}

/-- 包含整个族的 Hodge 环面像的最小 ℚ 代数子群。 -/
def MT (Y : Set (Lin g)) : Subgroup (Lin g) :=
  sInf {H : Subgroup (Lin g) | overQ H ∧ ∀ J ∈ Y, hodge J ⊆ H}

/-- 以 Hodge 泛点 J 为基点的连通特殊子域。 -/
def special (H : Subgroup (Lin g)) (Y : Set (Lin g)) : Prop :=
  Y ⊆ siegel g ∧ ∃ J : Lin g, H = MT {J} ∧
    Y = connectedComponentIn ((fun h => MulAut.conj h J) '' (H : Set (Lin g))) J

def translate (q : Lin g) (Y : Set (Lin g)) : Set (Lin g) :=
  MulAut.conj q '' Y

def conjugate (q : Lin g) (H : Subgroup (Lin g)) : Subgroup (Lin g) :=
  H.map (MulAut.conj q).toMonoidHom

def saturate (Y : Set (Lin g)) : Set (Lin g) :=
  ⋃ δ ∈ gamma g, translate δ Y

def hecke (q : Lin g) (Z : Set (Lin g)) : Set (Lin g) :=
  saturate (translate q Z)

/-- 每个分支仍特殊，其泛型群是 (qδ) H (qδ)⁻¹。另给出逐点公式。 -/
theorem main : ∀ (g : ℕ) (_ : 0 < g) (q : Lin g) (H : Subgroup (Lin g)) (Y : Set (Lin g)),
    rationalSim q → special H Y →
    overQ H ∧ MT Y = H ∧
    hecke q (saturate Y) = ⋃ δ ∈ gamma g, saturate (translate (q * δ) Y) ∧
    ∀ δ ∈ gamma g,
      special (conjugate (q * δ) H) (translate (q * δ) Y) ∧
      MT (translate (q * δ) Y) = conjugate (q * δ) H ∧
      ∀ J ∈ Y, MT {MulAut.conj (q * δ) J} = conjugate (q * δ) (MT {J}) := by sorry

end
end OMA.S_mo_153580_c2
