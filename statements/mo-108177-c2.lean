-- corrects: mo-108177
import Mathlib

namespace OMA.S_mo_108177_c2

/-!
以列向量列表表示基。将两组基分别嵌入直积的两个分量，
逐坐标施加两分量相等的约束。每次成功消元删除一列。
按稠密向量计费，每行预留每列一次减法和一次零测试，
成功时每个剩余列另用两次减法、一次除法和 2n 次乘减。
只计域运算及零测试，复制和索引免费，更新后的列按值存储。
-/

variable (K : Type) [Field K] {E : Type} [AddCommGroup E] [Module K E]

def cols (L : List E) := Submodule.span K {x | x ∈ L}

/-- 每列与后续列线性独立的递归判据。 -/
def independent : List E → Prop
  | [] => True
  | x :: xs => (∀ a : K, a • x ∈ cols K xs → a = 0) ∧ independent xs

variable {K} {n : ℕ}
abbrev Vec (K : Type) (n : ℕ) := Fin n → K
abbrev PairVec (K : Type) (n : ℕ) := Vec K n × Vec K n

def gap (i : Fin n) (v : PairVec K n) := v.1 i - v.2 i

def clearCol (i : Fin n) (p v : PairVec K n) :=
  v - (gap i v / gap i p) • p

variable [DecidableEq K]

def pick (i : Fin n) : List (PairVec K n) → Option (PairVec K n × List (PairVec K n))
  | [] => none
  | x :: xs => if gap i x = 0 then
      (pick i xs).map (fun q => (q.1, x :: q.2))
    else some (x, xs)

def sweep : List (Fin n) → List (PairVec K n) → List (PairVec K n) × ℕ
  | [], L => (L, 0)
  | i :: is, L =>
    match pick i L with
    | none =>
      let r := sweep is L
      (r.1, 2 * L.length + r.2)
    | some (p, xs) =>
      let r := sweep is (xs.map (clearCol i p))
      (r.1, 2 * L.length + (4 * n + 3) * xs.length + r.2)

def intersectBases (A B : List (Vec K n)) : List (Vec K n) × ℕ :=
  let r := sweep (List.finRange n)
    (A.map (fun x => (x, 0)) ++ B.map (fun y => (0, y)))
  (r.1.map Prod.fst, r.2)

theorem main : ∀ (F : Type) [Field F] [DecidableEq F] (d : ℕ)
    (A B : List (Vec F d)), independent F A → independent F B →
    let r := intersectBases A B
    let m := A.length + B.length
    independent F r.1 ∧ cols F r.1 = cols F A ⊓ cols F B ∧
      r.2 ≤ 2 * d * m + (4 * d + 3) * m ^ 2 := by sorry

end OMA.S_mo_108177_c2
