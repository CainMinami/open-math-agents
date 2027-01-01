-- corrects: mo-440464
import Mathlib

namespace OMA.S_mo_440464_c2
noncomputable section
open Matrix
abbrev I3 := Fin 3
abbrev M := Matrix I3 I3 ℝ
abbrev V := EuclideanSpace ℝ I3
abbrev C := I3 → ℂ
abbrev CM := Matrix I3 I3 ℂ
abbrev Picture := Set (V × V)

def act (A : M) : V →ₗ[ℝ] V := Matrix.toEuclideanLin A

/-- 在单位球面 x 处画自由向量 y，箭头终点为 x + y。 -/
def globe (A : M) : Picture := {p | ‖p.1‖ = 1 ∧ p.2 = act A p.1}

/-- 将球面上的基点和箭头按同一非负比例缩放。 -/
def ray (D : Picture) (x y : V) : Prop :=
  ∃ u v : V, (u,v) ∈ D ∧ ∃ r : ℝ, 0 ≤ r ∧ x = r • u ∧ y = r • v

def lengths (D : Picture) : Set ℝ := {r | ∃ u v : V, (u,v) ∈ D ∧ ‖v‖ = r}
def gains (A : M) : Set ℝ := {r | ∃ x : V, x ≠ 0 ∧ ‖act A x‖ / ‖x‖ = r}

open Classical in
/-- 二范数条件数。有方向被压至零时取无穷大。 -/
def condition (A : M) : ENNReal :=
  if 0 ∈ gains A then ⊤ else ENNReal.ofReal (sSup (gains A) / sInf (gains A))

def reV (z : C) : V := WithLp.toLp 2 fun i => (z i).re
def imV (z : C) : V := WithLp.toLp 2 fun i => (z i).im
def paired (D : Picture) (z w : C) : Prop :=
  ray D (reV z) (reV w) ∧ ray D (imV z) (imV w)

def complexify (A : M) : CM := A.map Complex.ofReal

/-- 两个布尔值分别表示相邻位置是否属于同一 Jordan 块。 -/
def jordan (d : I3 → ℂ) (b c : Bool) : CM :=
  !![d 0, if b then 1 else 0, 0; 0, d 1, if c then 1 else 0; 0, 0, d 2]

def chains (D : Picture) (d : I3 → ℂ) (b c : Bool) : Prop :=
  ∃ P : CM, P.det ≠ 0 ∧
    paired D (P.col 0) (d 0 • P.col 0) ∧
    paired D (P.col 1) (d 1 • P.col 1 + if b then P.col 0 else 0) ∧
    paired D (P.col 2) (d 2 • P.col 2 + if c then P.col 1 else 0)

def axis (j : I3) : V := WithLp.toLp 2 (Pi.single j 1)
def projection (D : Picture) (i j : I3) (t : ℝ) : Prop :=
  ∃ v : V, (axis j,v) ∈ D ∧ v i = t

/--
MO 440464. 在单位球上画出全部箭头，保留方向、长度和基点。
径向箭头给出实特征方向及带符号的特征值。两支箭头分别表示复向量
的实部与虚部，按比例伸缩后可检验复特征向量和完整 Jordan 基。
最短与最长箭头给出二范数条件数，同时转动或反射基点与箭头给出
正交相似判据。坐标轴处的投影可检验对角、三角和对称性。
-/
theorem main : ∀ A : M,
    (∀ (x : V) (t : ℝ), x ≠ 0 →
      ((∃ u : V, (u,t • u) ∈ globe A ∧ x = ‖x‖ • u) ↔ act A x = t • x)) ∧
    (∀ t : ℂ, ∀ z : C, z ≠ 0 →
      (paired (globe A) z (t • z) ↔ complexify A *ᵥ z = t • z)) ∧
    (∀ (d : I3 → ℂ) (b c : Bool), (b = true → d 0 = d 1) →
      (c = true → d 1 = d 2) →
      (chains (globe A) d b c ↔
        ∃ P : CM, P.det ≠ 0 ∧ complexify A * P = P * jordan d b c)) ∧
    (∃ lo hi : ℝ, IsLeast (lengths (globe A)) lo ∧
      IsGreatest (lengths (globe A)) hi ∧
      condition A = if lo = 0 then ⊤ else ENNReal.ofReal (hi / lo)) ∧
    (∀ B : M, ∀ Q : V ≃ₗᵢ[ℝ] V,
      ((∀ x y : V, (x,y) ∈ globe A ↔ (Q x,Q y) ∈ globe B) ↔
        ∀ x : V, act B x = Q (act A (Q.symm x)))) ∧
    ((∀ x : V, ‖act A x‖ = ‖x‖) ↔ lengths (globe A) = {1}) ∧
    (A.IsDiag ↔ ∀ i j : I3, i ≠ j → projection (globe A) i j 0) ∧
    (A.BlockTriangular id ↔ ∀ i j : I3, j < i → projection (globe A) i j 0) ∧
    (A.transpose.BlockTriangular id ↔ ∀ i j : I3, i < j → projection (globe A) i j 0) ∧
    (A.IsSymm ↔ ∀ i j : I3, ∀ t : ℝ,
      projection (globe A) i j t ↔ projection (globe A) j i t) := by sorry
end
end OMA.S_mo_440464_c2
