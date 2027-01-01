-- corrects: mo-346972
import Mathlib

/-!
# 同一个点集中的列向量能产生哪些行列式

原题 https://mathoverflow.net/questions/346972

在任意有限域上，求能遗漏至少一个行列式值的最大点数。
当 d ≥ 3 时，超平面达到最大值 q^(d-1)。二维用行列式为 1 的向量对作容斥。
归一化后，系数为正等价于该大小的点集可以漏掉某个值。
这些大小构成初始区间，且由点与直线的关联计数可给出求和上限。
公式只用到边族的大小及其端点并集的大小，项数随 q 快速增长。
-/

namespace OMA.S_mo_346972_c2

open Finset

variable (K : Type) [Field K] [Fintype K] [DecidableEq K]

/-- 列向量可重复，且全都取自 P。 -/
def values {d : ℕ} (P : Finset (Fin d → K)) : Set K :=
  {c | ∃ x : Fin d → Fin d → K, (∀ j, x j ∈ P) ∧
    (Matrix.of (fun i j => x j i)).det = c}

/-- 将单位行列式矩阵的列取成无序对，去掉重复的边。 -/
def edges : Finset (Finset (Fin 2 → K)) :=
  ((univ : Finset ((Fin 2 → K) × (Fin 2 → K))).filter
    (fun p => p.1 0 * p.2 1 - p.1 1 * p.2 0 = 1)).image (fun p => {p.1, p.2})

/-- 对边族 T 作容斥，从端点并集以外选出 q² - k 个舍弃的点。 -/
def coefficient (k : ℕ) : ℤ :=
  ∑ T ∈ (edges K).powerset,
    (-1 : ℤ) ^ T.card * (Nat.choose (Fintype.card K ^ 2 - (T.biUnion id).card)
      (Fintype.card K ^ 2 - k) : ℤ)

/-- 二维中，非零点数 m 满足 m² + qm ≤ (q² - 1)(q - 1)，另可加入原点。 -/
def planeCap (q : ℕ) : ℕ := (Nat.sqrt (q^2 + 4 * ((q^2 - 1) * (q - 1))) - q) / 2 + 1

/-- 二维时一条过原点的直线已有 q 个点，只需累加更高次的正系数个数。 -/
def answer (d : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | 1 => Fintype.card K - 1
  | 2 => Fintype.card K + ((Ioc (Fintype.card K) (planeCap (Fintype.card K))).filter
      (fun k => 0 < coefficient K k)).card
  | n + 3 => Fintype.card K ^ (n + 2)

theorem main :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ),
      IsGreatest {n : ℕ | ∃ P : Finset (Fin d → F), P.card = n ∧
        values F P ≠ Set.univ} (answer F d) := by
  sorry

end OMA.S_mo_346972_c2
