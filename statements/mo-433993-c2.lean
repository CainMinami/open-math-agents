-- corrects: mo-433993
import Mathlib

/-!
# 固定 Hamming 重量的二进制点族中，均值到最小包围球球心的最优距离界

AspiringMat, https://mathoverflow.net/questions/433993 (CC BY-SA).
按原题对坐标的说明，k 是 1 的个数，等于欧氏范数的平方。结论覆盖所有可行的正整数 n，
包括 n 远大于 d 的情形。所有界均针对距离的平方。

精确公式只涉及有限枚举、正交投影和比较。对每个大小为 n 的点族，将原点投影到各非空
子族的仿射包上。保留对每个顶点 v 都满足 ⟪p,p⟫ ≤ ⟪p,v⟫ 的投影 p，再取其中范数最大的点。
证明表明该点恰为唯一的最小包围球球心。对各点族的结果取最大值即得可取到的最优界。

枚举的代价可能随整层大小呈指数增长。另给出便于计算的二项式和估计，按与固定顶点
重合的坐标数分组，累计超出阈值 r 的部分。可在 0 到 k 之间选择使上界最小的整数 r。
-/

namespace OMA.S_mo_433993_c2
open Finset
open scoped RealInnerProductSpace
noncomputable section

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Vertex (d : ℕ) := Finset (Fin d)
abbrev Family (d : ℕ) := Finset (Vertex d)

def point {d : ℕ} (s : Vertex d) : V d :=
  WithLp.toLp 2 fun i => if i ∈ s then 1 else 0

def mean {d : ℕ} (S : Family d) : V d :=
  (S.card : ℝ)⁻¹ • ∑ s ∈ S, point s

def Center {d : ℕ} (S : Family d) (c : V d) : Prop :=
  ∃ r : ℝ, (∀ s ∈ S, ‖point s - c‖ ^ 2 ≤ r) ∧
    ∀ x : V d, ∀ t : ℝ, (∀ s ∈ S, ‖point s - x‖ ^ 2 ≤ t) → r ≤ t

def foot {d : ℕ} (a : Vertex d) (T : Family d) : V d :=
  let L := Submodule.span ℝ ((fun s => point s - point a) '' (T : Set (Vertex d)))
  point a - L.starProjection (point a)

def candidates {d : ℕ} (S : Family d) : Finset (V d) := by
  classical
  exact ((S ×ˢ S.powerset).image (fun u => foot u.1 u.2)).filter
    (fun p => ∀ s ∈ S, ⟪p,p⟫ ≤ ⟪p,point s⟫)

def scores {d : ℕ} (S : Family d) : Finset ℝ := by
  classical
  let P := candidates S
  exact (P.filter (fun p => ∀ q ∈ P, ⟪q,q⟫ ≤ ⟪p,p⟫)).image
    (fun p => ‖mean S - p‖ ^ 2)

def layer (d k : ℕ) : Family d := powersetCard k univ

def bound (d k n : ℕ) : ℝ :=
  let values := (powersetCard n (layer d k)).biUnion scores
  (insert 0 values).max' (insert_nonempty _ _)

def excess (d k r : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), ((k.choose i * (d-k).choose (k-i) : ℕ) : ℝ) *
    max ((i : ℝ) - r) 0

theorem main : ∀ (d k n : ℕ), k < d → 0 < n → n ≤ d.choose k →
    (∀ S : Family d, S.card = n → (∀ s ∈ S, s.card = k) →
      (∃! c : V d, Center S c) ∧ ∀ c : V d, Center S c → ‖mean S - c‖ ^ 2 ≤ bound d k n) ∧
    (∃ (S : Family d) (c : V d), S.card = n ∧ (∀ s ∈ S, s.card = k) ∧
      Center S c ∧ ‖mean S - c‖ ^ 2 = bound d k n) ∧
    bound d k n ≤ (k : ℝ) * (d - (k : ℝ)) / d - ((n : ℝ) - 1) / n ∧
    (∀ r : ℕ, bound d k n ≤ (r : ℝ) + excess d k r / n - (k : ℝ)^2 / d) ∧
    (n = d.choose k → bound d k n = 0) ∧
    (0 < k → bound d k n < (k : ℝ) * d / (d + 1)) := by
  sorry

end
end OMA.S_mo_433993_c2
