-- corrects: mo-233344
import Mathlib

namespace OMA.S_mo_233344_c2
open Matrix
noncomputable section

/-!
采用精确实数算术。每个阶段的结果存入数组，后续读取、转置视图、选取行列、
常数和下标操作不计费。每次加减乘除计一次，内积从零累加。
任意对角线均可从头计算。若迭代仅改变一个对角元，则复用上次的逆矩阵。
-/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

structure Work (α : Type) where
  val : α
  cost : ℕ

def innerWork (x y : Vec n) : Work ℝ :=
  ⟨x ⬝ᵥ y, ∑ _ : Fin n, 2⟩

def mv (A : Mat n) (x : Vec n) : Work (Vec n) :=
  ⟨A *ᵥ x, ∑ i, (innerWork (A i) x).cost⟩

def diff (x y : Vec n) : Work (Vec n) :=
  ⟨x - y, ∑ _ : Fin n, 1⟩

/-- 先缩放一列，再作外积并累加到缓存。 -/
def rankAdd (B : Mat n) (c : ℝ) (x y : Vec n) : Work (Mat n) :=
  ⟨B + vecMulVec (c • x) y, (∑ _ : Fin n, 1) + ∑ _ : Fin n, ∑ _ : Fin n, 2⟩

/-- 逐行构造逆矩阵。新方向 w 是 v 相对于已处理列的残差。
r 是将残差映射的转置作用于 w 的结果。 -/
def extend (A B : Mat n) (i : Fin n) : Work (Mat n) :=
  let v := A i
  let b := mv B v
  let a := mv A b.val
  let w := diff v a.val
  let t := mv Aᵀ w.val
  let u := mv Bᵀ t.val
  let r := diff w.val u.val
  let z := diff (Pi.single i 1) b.val
  let p := innerWork w.val w.val
  let C := rankAdd B (1 / p.val) z.val r.val
  ⟨C.val, b.cost + a.cost + w.cost + t.cost + u.cost + r.cost + z.cost + p.cost + 1 + C.cost⟩

def build (A : Mat n) : List (Fin n) → Work (Mat n)
  | [] => ⟨0, 0⟩
  | i :: is =>
    let B := build A is
    let C := extend A B.val i
    ⟨C.val, B.cost + C.cost⟩

def startCache (M : Mat n) (d : Vec n) : Work (Mat n) :=
  let B := build (M + diagonal d) (Finset.univ.toList)
  ⟨B.val, n + B.cost⟩

def readTrace (B : Mat n) (d : Vec n) : Work ℝ :=
  let s := innerWork d (fun i => B i i)
  ⟨(n : ℝ) - s.val, s.cost + 1⟩

/-- 单点增量 δ。利用对称性只读取缓存的一列。 -/
def refresh (B : Mat n) (i : Fin n) (δ : ℝ) : Work (Mat n) :=
  let C := rankAdd B ((0 - δ) / (1 + δ * B i i)) (B.col i) (B.col i)
  ⟨C.val, 4 + C.cost⟩

/-- 任意可逆输入的初始化、精确查询和可重复的单点更新。
更新后缓存满足与初始化相同的规格，允许逐次复用。 -/
theorem main :
    ∀ (n : ℕ) (M : Mat n) (d : Vec n), Mᵀ = M → (M + diagonal d).det ≠ 0 →
      let B := startCache M d
      B.val = (M + diagonal d)⁻¹ ∧
      B.cost ≤ 10*n^3 + 6*n^2 + 2*n ∧
      (readTrace B.val d).val = (M * (M + diagonal d)⁻¹).trace ∧
      (readTrace B.val d).cost ≤ 2*n + 1 ∧
      ∀ (i : Fin n) (δ : ℝ),
        let d' := d + Pi.single i δ
        (M + diagonal d').det ≠ 0 →
        let C := refresh B.val i δ
        C.val = (M + diagonal d')⁻¹ ∧
        (readTrace C.val d').val = (M * (M + diagonal d')⁻¹).trace ∧
        C.cost + (readTrace C.val d').cost ≤ 2*n^2 + 3*n + 5 := by sorry

end
end OMA.S_mo_233344_c2
