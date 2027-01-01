-- corrects: mo-53542
import Mathlib

/-!
# 未归一化 cut norm 下的精确覆盖数

https://mathoverflow.net/questions/53542
双边估计采用 Tsuyoshi Ito 在 https://cstheory.stackexchange.com/a/4636 的网格法。
为确定两界之间的精确整数，下面给出一个有限消元公式。它只需对实数做四则运算和比较，
代价很高。每次沿一个坐标轴移动，检查所有仿射测试的零点、两两中点和两端外侧。
将测试代入每一种移动，得到下一轮的测试表。先排除未被覆盖的输入，再搜索中心。
允许中心的元素超过 1。所有半径条件均包含等号。
-/

namespace OMA.S_mo_53542_c2

noncomputable section

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def cube {n : ℕ} (A : Mat n) : Prop := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

/-- 对所有矩形的约束等价于 cut norm 不超过 ε。 -/
def closeCut {n : ℕ} (ε : ℝ) (A B : Mat n) : Prop :=
  ∀ I J : Finset (Fin n), |∑ i ∈ I, ∑ j ∈ J, (A i j - B i j)| ≤ ε

def net {n : ℕ} (ε : ℝ) (S : Finset (Mat n)) : Prop :=
  (∀ B ∈ S, ∀ i j, 0 ≤ B i j) ∧ ∀ A, cube A → ∃ B ∈ S, closeCut ε A B

abbrev Form (ι : Type) := (ι → ℝ) → ℝ
abbrev Test (ι : Type) := List (Form ι) × ((ι → ℝ) → Prop)

variable {ι : Type} [DecidableEq ι]

def shift (x : ι → ℝ) (i : ι) (t : ℝ) : ι → ℝ :=
  fun j => x j + if j = i then t else 0

def slope (i : ι) (f : Form ι) : ℝ := f (shift 0 i 1) - f 0

def roots (i : ι) (L : List (Form ι)) : List (Form ι) :=
  (fun _ => 0) :: L.map (fun f x => -f x / slope i f)

def samples (i : ι) (L : List (Form ι)) : List (Form ι) :=
  let R := roots i L
  R.flatMap fun g =>
    [g, fun x => g x - 1, fun x => g x + 1] ++ R.map (fun h x => (g x + h x) / 2)

def project (i : ι) (T : Test ι) : Test ι :=
  let G := samples i T.1
  (G.flatMap (fun g => T.1.map (fun f x => f (shift x i (g x)))),
   fun x => ∃ g ∈ G, T.2 (shift x i (g x)))

def elim : List ι → Test ι → Test ι
  | [], T => T
  | i :: is, T => project i (elim is T)

def negate (T : Test ι) : Test ι := (T.1, fun x => ¬ T.2 x)

def enum (α : Type) [Fintype α] : List α := (Finset.univ : Finset α).toList

/-- none 标记输入矩阵，some b 标记第 b 个中心。 -/
abbrev Var (n k : ℕ) := Option (Fin k) × Fin n × Fin n

variable {n k : ℕ}

def block (x : Var n k → ℝ) (b : Option (Fin k)) : Mat n :=
  fun i j => x (b, i, j)

abbrev Rect (n k : ℕ) := Fin k × Finset (Fin n) × Finset (Fin n)

def rectSum (r : Rect n k) (x : Var n k → ℝ) : ℝ :=
  ∑ i ∈ r.2.1, ∑ j ∈ r.2.2, (block x none i j - block x (some r.1) i j)

def initial (n k : ℕ) (ε : ℝ) : Test (Var n k) :=
  ((enum (Var n k)).flatMap (fun v => [fun x => -x v, fun x => x v - 1]) ++
   (enum (Rect n k)).flatMap (fun r => [fun x => rectSum r x - ε, fun x => -rectSum r x - ε]),
   fun x => (∀ b i j, 0 ≤ block x (some b) i j) ∧
     (cube (block x none) → ∃ b, closeCut ε (block x none) (block x (some b))))

def passes (n k : ℕ) (ε : ℝ) : Prop :=
  let V := enum (Var n k)
  let bad := elim (V.filter fun v => v.1.isNone) (negate (initial n k ε))
  (elim (V.filter fun v => v.1.isSome) (negate bad)).2 0

def upper (n : ℕ) (ε : ℝ) : ℕ :=
  (max 1 ⌈(n : ℝ)^2 / (2 * ε)⌉₊) ^ (n^2)

open Classical in
/-- 在有限整数区间内选出首个通过消元测试的数。 -/
def answer (n : ℕ) (ε : ℝ) : ℕ :=
  sInf (↑((Finset.range (upper n ε + 1)).filter fun k => passes n k ε) : Set ℕ)

theorem main : ∀ (n : ℕ) (ε : ℝ), 0 < ε →
    IsLeast {m : ℕ | ∃ S : Finset (Mat n), net ε S ∧ S.card = m} (answer n ε) ∧
    ⌈1 / (2 * ε)⌉₊ ^ (n^2) ≤ answer n ε ∧ answer n ε ≤ upper n ε := by
  sorry

end

end OMA.S_mo_53542_c2
