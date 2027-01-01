-- corrects: mo-100350
import Mathlib

/-!
MathOverflow 100350. 每行按列号严格递减存放非零项，行号用于记录换行。
从右到左选主元，仅在同列有多个首项时做稀疏消元，回代时按相反顺序求值。
任意矩形系统都可判定。若非空行的最右非零列互异，则换行即可得到
阶梯形（包括带非零对角的下三角块）。此时无填充，域运算次数至多为
存储项数的两倍。计数包括加减乘除，不包括索引、行扫描和零测试。
-/

namespace OMA.S_mo_100350_c2

variable {K : Type} [Field K] [DecidableEq K] {m n : ℕ}

abbrev Terms (K : Type) (n : ℕ) := List (Fin n × K)

structure Row (K : Type) (m n : ℕ) where
  idx : Fin m
  terms : Terms K n
  rhs : K

def valid : ℕ → Terms K n → Prop
  | _, [] => True
  | k, (j,a) :: t => j.val < k ∧ a ≠ 0 ∧ valid j.val t

def dot (x : Fin n → K) : Terms K n → K
  | [] => 0
  | (j,a) :: t => a * x j + dot x t

def holds (rs : List (Row K m n)) (x : Fin n → K) :=
  ∀ r ∈ rs, dot x r.terms = r.rhs

def atCol (k : ℕ) (r : Row K m n) : Bool :=
  match r.terms with
  | [] => false
  | (j,_) :: _ => j.val == k

def staircase (rs : List (Row K m n)) : Prop :=
  ∀ k, (rs.filter (atCol k)).length ≤ 1

def lead (r : Row K m n) : ℕ :=
  match r.terms with
  | [] => 0
  | (j,_) :: _ => j.val + 1

def nnz (rs : List (Row K m n)) := (rs.map fun r => r.terms.length).sum

def put (j : Fin n) (a : K) (t : Terms K n) : Terms K n :=
  if a = 0 then t else (j,a) :: t

/-- 合并两个有序稀疏行，计算 u - c v，同时累计乘法和减法次数。 -/
def merge (c : K) : Terms K n → Terms K n → Terms K n × ℕ
  | u, [] => (u, 0)
  | [], (j,b) :: v =>
    let z := merge c [] v
    (put j (0 - c*b) z.1, z.2 + 2)
  | (i,a) :: u, (j,b) :: v =>
    if i < j then
      let z := merge c ((i,a) :: u) v
      (put j (0 - c*b) z.1, z.2 + 2)
    else if j < i then
      let z := merge c u ((j,b) :: v)
      ((i,a) :: z.1, z.2)
    else
      let z := merge c u v
      (put i (a - c*b) z.1, z.2 + 2)
termination_by u v => u.length + v.length

def clearRow (a b : K) (t : Terms K n) (r : Row K m n) : Row K m n × ℕ :=
  match r.terms with
  | [] => (r,0)
  | (_,d) :: u =>
    let c := d / a
    let z := merge c u t
    (⟨r.idx, z.1, r.rhs - c*b⟩, z.2 + 3)

structure Report (K : Type) (m n : ℕ) where
  order : List (Fin m)
  answer : Option (Vector K n)
  ops : ℕ

def solve : ℕ → List (Row K m n) → Report K m n
  | 0, rs =>
    ⟨rs.map Row.idx, if rs.all (fun r => decide (r.rhs = 0)) then
      some (Vector.replicate n 0) else none, 0⟩
  | k+1, rs =>
    let active := rs.filter (atCol k)
    let rest := rs.filter (fun r => !(atCol k r))
    match active with
    | [] => solve k rest
    | ⟨_,[],_⟩ :: _ => solve k rest
    | ⟨i,(j,a) :: t,b⟩ :: others =>
      let zs := others.map (clearRow a b t)
      let q := solve k (zs.map Prod.fst ++ rest)
      ⟨i :: q.order, q.answer.map (fun x => x.set j ((b - dot x.get t) / a)),
        (zs.map Prod.snd).sum + q.ops + (if q.answer.isSome then 2*t.length + 2 else 0)⟩

theorem main : ∀ {K : Type} [Field K] [DecidableEq K] (m n : ℕ)
    (A : Fin m → Terms K n) (b : Fin m → K), (∀ i, valid n (A i)) →
    let rs : List (Row K m n) := (List.finRange m).map fun i => ⟨i,A i,b i⟩
    let q := solve n rs
    q.order.Perm (List.finRange m) ∧
    (match q.answer with
     | none => ¬ ∃ x, ∀ i, dot x (A i) = b i
     | some x => ∀ i, dot x.get (A i) = b i) ∧
    q.ops ≤ n * (2*n+3) * m ∧
    (staircase rs → q.ops ≤ 2 * nnz rs ∧
      ∃ s : List (Row K m n), s.Perm rs ∧ q.order = s.map Row.idx ∧
        s.Pairwise (fun r t => lead t ≤ lead r)) := by sorry

end OMA.S_mo_100350_c2
