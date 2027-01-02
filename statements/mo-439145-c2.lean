-- corrects: mo-439145
import Mathlib

/-!
# 广义 Pell 方程解类的平均数

https://mathoverflow.net/questions/439145

固定正的非平方整数 d。两解之比是范数一的整系数单位，当且仅当它们
在同一个单位轨道内。这里计入所有整数解，单位包括负单位。
用基本解 (a,b) 切出半开扇形 0 ≤ y 且 a y < b x。
主项系数是此扇形中 x² - d y² ≤ 1 的面积。
-/

namespace OMA.S_mo_439145_c2

open Filter MeasureTheory Topology

def act {d : ℤ} (u : Pell.Solution₁ d) (p : ℤ × ℤ) : ℤ × ℤ :=
  (u.x * p.1 + d * u.y * p.2, u.y * p.1 + u.x * p.2)

def orbit (d : ℤ) (p : ℤ × ℤ) : Set (ℤ × ℤ) :=
  Set.range (fun u : Pell.Solution₁ d => act u p)

def classes (d : ℤ) (n : ℕ) : Set (Set (ℤ × ℤ)) :=
  orbit d '' {p | p.1 ^ 2 - d * p.2 ^ 2 = (n : ℤ)}

noncomputable def F (d : ℤ) (M : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 M, Nat.card (classes d n)

def sector {d : ℤ} (e : Pell.Solution₁ d) : Set (Fin 2 → ℝ) :=
  {z | 0 ≤ z 1 ∧ (e.x : ℝ) * z 1 < (e.y : ℝ) * z 0}

def form (d : ℤ) (z : Fin 2 → ℝ) : ℝ := z 0 ^ 2 - (d : ℝ) * z 1 ^ 2

noncomputable def area {d : ℤ} (e : Pell.Solution₁ d) : ℝ :=
  volume.real {z ∈ sector e | form d z ≤ 1}

theorem main : ∀ d : ℤ, 0 < d → ¬ IsSquare d →
    (∀ n : ℕ, 0 < n → (classes d n).Finite) ∧
    ∃ e : Pell.Solution₁ d, Pell.IsFundamental e ∧ 0 < area e ∧
      Tendsto (fun M : ℕ => (F d M : ℝ) / M) atTop (𝓝 (area e)) := by
  sorry

end OMA.S_mo_439145_c2
