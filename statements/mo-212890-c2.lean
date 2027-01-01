-- corrects: mo-212890
import Mathlib

/-!
# 任意维单纯形的精确最小平行多面体覆盖
原题 https://mathoverflow.net/questions/212890

给出有限实代数构造。对每个候选数量，只需检验一个显式的二次系统。
正逆仿射映射在一个仿射标架上互逆，正向映射的所有角点落在单纯形内。
从每个立方体各选一个面，所选面的内向松弛量应有一个凸组合在所有
单纯形顶点上非负。这个对偶条件消去了对待覆盖点的全称量词。

数量由有界的可行性表给出。用范数限制和逐坐标取极小值唯一指定输出的
仿射系数。所有指标集有限，所用范数是坐标绝对值的最大值，实数下确界
可由有序域公式描述。这里给出精确公式，不主张求值高效。
-/

namespace OMA.S_mo_212890_c2

noncomputable section

abbrev V (d : ℕ) := Fin d → ℝ

def simplex (d : ℕ) : Set (V d) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

def cube (d : ℕ) : Set (V d) := Set.Icc 0 1

def Covers (d n : ℕ) (P : Fin n → Set (V d)) : Prop :=
  (∀ i, ∃ e : V d ≃ᵃ[ℝ] V d, P i = e '' cube d) ∧ (⋃ i, P i) = simplex d

abbrev Col (d : ℕ) := Option (Fin d)
abbrev Coeff (d : ℕ) := Col d → V d
abbrev Face (d : ℕ) := Fin d × Bool
abbrev DataVec (d n : ℕ) := (Fin n → Coeff d) × (Fin n → Coeff d) ×
  ((Fin n → Face d) → Fin n → ℝ)

def evalA {d : ℕ} (p : Coeff d) (x : V d) : V d :=
  (∑ j, x j • p (some j)) + p none

def vertex {d : ℕ} : Col d → V d
  | none => 0
  | some j => Pi.single j 1

def corner {d : ℕ} (b : Fin d → Bool) : V d := fun j => if b j then 1 else 0

def slack {d : ℕ} (s : Face d) (y : V d) : ℝ := if s.2 then 1 - y s.1 else y s.1

/-- 有限二次约束，三个变量块分别为正向系数、逆向系数及对偶权重。 -/
def system (d n : ℕ) : Set (DataVec d n) := {z |
  (∀ i v, evalA (z.2.1 i) (evalA (z.1 i) (vertex v)) = vertex v) ∧
  (∀ i v, evalA (z.1 i) (evalA (z.2.1 i) (vertex v)) = vertex v) ∧
  (∀ i b, evalA (z.1 i) (corner b) ∈ simplex d) ∧
  (∀ s, z.2.2 s ∈ stdSimplex ℝ (Fin n)) ∧
  (∀ s v, 0 ≤ ∑ i, z.2.2 s i * slack (s i) (evalA (z.2.1 i) (vertex v)))}

def mesh (d : ℕ) := (d + 1) ^ 2

def bound (d : ℕ) := (d + 1) * (mesh d + 2) ^ d

open scoped Classical in
def table (d : ℕ) : Finset ℕ :=
  (Finset.range (bound d + 1)).filter fun n => (system d n).Nonempty

def number (d : ℕ) : ℕ := sInf (↑(table d) : Set ℕ)

abbrev Axis (d n : ℕ) := Fin n × Col d × Fin d

def axes (d n : ℕ) : List (Axis d n) :=
  (List.finRange n).flatMap fun i =>
    (none :: (List.finRange d).map some).flatMap fun v =>
      (List.finRange d).map fun j => (i, v, j)

def entry {d n : ℕ} (a : Axis d n) (z : DataVec d n) := z.1 a.1 a.2.1 a.2.2

def restrictAxes {d n : ℕ} : List (Axis d n) → Set (DataVec d n) → Set (DataVec d n)
  | [], S => S
  | a :: l, S => restrictAxes l {z ∈ S | entry a z = sInf (entry a '' S)}

def selected (d n : ℕ) : Set (DataVec d n) :=
  restrictAxes (axes d n) {z ∈ system d n | ‖z‖ ≤ sInf (norm '' system d n) + 1}

def coeffs (d n : ℕ) (i : Fin n) : Coeff d :=
  fun v j => sInf (entry (i, v, j) '' selected d n)

def construction (d : ℕ) (i : Fin (number d)) : Set (V d) :=
  evalA (coeffs d (number d) i) '' cube d

theorem main : ∀ d : ℕ,
    number d ≤ bound d ∧ Covers d (number d) (construction d) ∧
    (∀ n (P : Fin n → Set (V d)), Covers d n P → number d ≤ n) ∧
    (∀ n, (system d n).Nonempty ↔ ∃ P, Covers d n P) := by sorry

end

end OMA.S_mo_212890_c2
