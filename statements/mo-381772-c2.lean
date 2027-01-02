-- corrects: mo-381772
import Mathlib

/-!
MathOverflow 381772，计算 CP³ 中直线类的亏格零四点 Gromov–Witten 不变量。
采用题主认可的枚举表述，在一般位置的四条直线上分别施加求值条件。

一次映射把 [z:w] 送到 [z u + w v]。利用源曲线的射影自同构，将前三个
有序标记唯一地固定为 [1:0]、[0:1]、[1:1]，第四个为 [1:t]。
系数对 (u,v) 的一维张成空间恰好消去共同的非零倍数。
两两相斥的约束排除了收缩分支，因为收缩树的末端至少带两个标记。
以下也要求线性化求值条件的核只有共同缩放方向，因而每个复交点贡献 +1。
-/
namespace OMA.S_mo_381772_c2

noncomputable section

abbrev W := ℂ × ℂ
abbrev V := W × W
abbrev Lines := Fin 4 → Submodule ℂ V
abbrev Frame := V ≃ₗ[ℂ] V

def matrixMap (a b c d : ℂ) : W →ₗ[ℂ] W where
  toFun x := (a*x.1 + b*x.2, c*x.1 + d*x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

/- 任意三条两两相斥的直线可取为两个坐标平面和对角平面的射影化。
第四条与第二条相斥，故为矩阵的图。e 允许任意整体线性换标。 -/
def lines (e : Frame) (a b c d : ℂ) : Lines :=
  let p := (LinearMap.fst ℂ W W).comp e.toLinearMap
  let q := (LinearMap.snd ℂ W W).comp e.toLinearMap
  ![q.ker, p.ker, (q - p).ker, (q - (matrixMap a b c d).comp p).ker]

/- b 非零选取一个坐标开集。另三个非退化条件分别为矩阵及其与
单位矩阵之差可逆、特征多项式无重根。 -/
def General (L : Lines) : Prop :=
  ∃ (e : Frame) (a b c d : ℂ), L = lines e a b c d ∧ b ≠ 0 ∧
    a*d - b*c ≠ 0 ∧ (a-1)*(d-1) - b*c ≠ 0 ∧ (a-d)^2 + 4*b*c ≠ 0

def DegreeOne (u v : V) : Prop :=
  ∀ z w : ℂ, z • u + w • v = 0 → z = 0 ∧ w = 0

def Incidence (L : Lines) (u v : V) (t : ℂ) : Prop :=
  u ∈ L 0 ∧ v ∈ L 1 ∧ u + v ∈ L 2 ∧ u + t • v ∈ L 3

def MarkedFiber (L : Lines) : Set (Submodule ℂ (V × V) × ℂ) :=
  {m | ∃ (u v : V) (t : ℂ), DegreeOne u v ∧ t ≠ 0 ∧ t ≠ 1 ∧
    Incidence L u v t ∧ m = (Submodule.span ℂ {(u,v)}, t)}

def Transverse (L : Lines) : Prop :=
  ∀ (u v : V) (t : ℂ), DegreeOne u v → t ≠ 0 → t ≠ 1 → Incidence L u v t →
    ∀ (du dv : V) (s : ℂ), du ∈ L 0 → dv ∈ L 1 → du + dv ∈ L 2 →
      du + t • dv + s • v ∈ L 3 →
      s = 0 ∧ ∃ r : ℂ, du = r • u ∧ dv = r • v

/- Gr(2,4) 中同时满足四个 Schubert 关联条件的点。 -/
def Transversals (L : Lines) : Set (Submodule ℂ V) :=
  {p | Module.finrank ℂ p = 2 ∧ ∀ i, ∃ z : V, z ≠ 0 ∧ z ∈ p ∧ z ∈ L i}

/- 忘掉标记后，映射的像由两列系数张成。 -/
def forgetMarks (m : Submodule ℂ (V × V) × ℂ) : Submodule ℂ V :=
  m.1.map (LinearMap.fst ℂ V V) ⊔ m.1.map (LinearMap.snd ℂ V V)

def GW₀₄ (n : ℕ) : Prop :=
  ∀ L : Lines, General L →
    Pairwise (fun i j => Disjoint (L i) (L j)) ∧ Transverse L ∧
      (MarkedFiber L).ncard = n ∧
      forgetMarks '' (MarkedFiber L) = Transversals L ∧ (Transversals L).ncard = n

theorem main :
    (∀ (e : Frame) (a b d : ℂ), b ≠ 0 →
      {c : ℂ | ¬ General (lines e a b c d)}.Finite) ∧ GW₀₄ 2 := by sorry

end
end OMA.S_mo_381772_c2
