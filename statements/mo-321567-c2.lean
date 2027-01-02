-- corrects: mo-321567
import Mathlib

/-!
MathOverflow 321567, Seva, CC BY-SA 4.0
https://mathoverflow.net/questions/321567

对每个方向集 D，枚举平面点集 Z，给关联矩阵加上 Z 处取零的约束。
对满列秩的矩阵用正规方程算出唯一候选，保留非负且残差为零者。
所得有限表恰为归一化多面体的全部顶点。取凸包、缩放并对 D 取并即得原题的集合。

匹配多面体问题也考虑固定方向、每线和为一的版本。五阶的三个指定方向
已经不允许任何到二元向量凸包的仿射同构，因而也排除了图匹配多面体。
-/

namespace OMA.S_mo_321567_c2
open Finset Matrix
noncomputable section

abbrev Pt (p : ℕ) := ZMod p × ZMod p
abbrev Dir (p : ℕ) := Option (ZMod p)
abbrev Weight (p : ℕ) := Pt p → ℝ

variable {p : ℕ} [NeZero p]

def point (d : Dir p) (a t : ZMod p) : Pt p :=
  d.elim (a, t) (fun m => (t, a + m * t))

def admissible (p k : ℕ) [NeZero p] : Set (Weight p) :=
  {w | (∀ x, 0 ≤ w x) ∧ ∃ D : Finset (Dir p), D.card = k ∧
    ∀ d ∈ D, ∀ a, (∑ t, w (point d a t)) = (∑ x, w x) / (p : ℝ)}

def poly (D : Finset (Dir p)) : Set (Weight p) :=
  {w | (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = (p : ℝ) ∧
    ∀ d ∈ D, ∀ a, (∑ t, w (point d a t)) = 1}

abbrev Row (p : ℕ) := Option (Dir p × ZMod p) ⊕ Pt p

def constraints (D : Finset (Dir p)) (Z : Finset (Pt p)) :
    Weight p →ₗ[ℝ] (Row p → ℝ) :=
  LinearMap.pi fun i => match i with
    | .inl none => ∑ x : Pt p, LinearMap.proj x
    | .inl (some (d, a)) => if d ∈ D then ∑ t, LinearMap.proj (point d a t) else 0
    | .inr x => if x ∈ Z then LinearMap.proj x else 0

def rhs (D : Finset (Dir p)) : Row p → ℝ
  | .inl none => p
  | .inl (some (d, _)) => if d ∈ D then 1 else 0
  | .inr _ => 0

def incidence (D : Finset (Dir p)) (Z : Finset (Pt p)) :=
  LinearMap.toMatrix' (constraints D Z)

def candidate (D : Finset (Dir p)) (Z : Finset (Pt p)) : Weight p :=
  let A := incidence D Z
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ rhs D)

def vertices (D : Finset (Dir p)) : Set (Weight p) :=
  candidate D '' {Z | ((incidence D Z)ᵀ * incidence D Z).det ≠ 0 ∧
    constraints D Z (candidate D Z) = rhs D ∧ ∀ x, 0 ≤ candidate D Z x}

def triple : Finset (Dir 5) := {none, some 0, some 1}

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 3 ≤ k → k ≤ p →
      (∀ D : Finset (Dir p), D.card = k →
        (poly D).extremePoints ℝ = vertices D ∧
        poly D = convexHull ℝ (vertices D)) ∧
      (∀ w : Weight p, w ∈ admissible p k ↔
        w = 0 ∨ ∃ D : Finset (Dir p), D.card = k ∧
          ∃ r : ℝ, 0 < r ∧ ∃ v ∈ convexHull ℝ (vertices D), w = r • v) ∧
      ¬ Convex ℝ (admissible p k)) ∧
    (∀ n : ℕ, ¬ ∃ (f : Weight 5 →ᵃ[ℝ] (Fin n → ℝ)) (V : Set (Fin n → ℝ)),
      Set.InjOn f (poly triple) ∧ (∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) ∧
      f '' poly triple = convexHull ℝ V) := by sorry

end
end OMA.S_mo_321567_c2
