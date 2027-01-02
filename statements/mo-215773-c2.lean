-- corrects: mo-215773
import Mathlib

/-!
# System of congruences
https://mathoverflow.net/questions/215773/system-of-congruences

第二个交叉和按其求和下标读取为 y_j。用 Q_i = P/p_i 清去分母。
输入显式携带前 n 个素数以便执行。每行只使用编号 0 至 p_i - 2 的候选对。

把下标分成 A、B、C 三组。对每个 A 的选择，按 A 各行要求的余数向量
给 C 的选择分桶。每个 B 的选择只查一个桶。在桶内，各行按候选编号和
余数建立倒排位图，用按位交、并求出所有可行的位置，只取其中一个。

计数单位是建立索引时送入的 C 记录和查询时送入的 B 记录。若三组的
选择数为 u,v,w，总数至多为 u(v+w)，可自行平衡分组。另给出位图宽度
和余数碰撞的精确关系。这里限制的是记录数，不对总运行时间作承诺。

例如 n ≥ 6 时，可取前四行为 C，接下来两行为 B，其余为 A。
此时每个桶最多有 48 个位置，建索引与查询合计至多处理全部组合数的
1/32 条记录。这个保证不需要假设各行余数均匀分布。
-/
namespace OMA.S_mo_215773_c2

structure Problem (n : ℕ) where
  p : Fin n → ℕ
  n₁ : ℤ
  n₂ : ℤ
  rhs : Fin n → ℤ
  X : Fin n → ℕ → ℤ
  Y : Fin n → ℕ → ℤ

structure Split (n : ℕ) where
  A : List (Fin n)
  B : List (Fin n)
  C : List (Fin n)
  perm : ((A ++ B) ++ C).Perm (List.finRange n)

def blocks (n w v : ℕ) : Split n :=
  let allRows := List.finRange n
  let rest := allRows.drop w
  ⟨rest.drop v, rest.take v, allRows.take w,
    ((List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop v rest))).append_right
      (allRows.take w)).trans
      (List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop w allRows)))⟩

abbrev Pick (n : ℕ) := Fin n → ℕ

variable {n : ℕ} (d : Problem n)

def P : ℤ := ((List.finRange n).map fun i => (d.p i : ℤ)).prod

def Q (i : Fin n) : ℤ :=
  (((List.finRange n).erase i).map fun j => (d.p j : ℤ)).prod

def diagonal (i : Fin n) (t : ℕ) : ℤ :=
  Q d i ^ 2 * d.X i t * d.Y i t -
    P d * Q d i * (d.n₂ * d.X i t + d.n₁ * d.Y i t)

def cross (i : Fin n) (t : ℕ) (j : Fin n) (u : ℕ) : ℤ :=
  if i = j then 0 else
    Q d i * Q d j * (d.X j u * d.Y i t + d.X i t * d.Y j u)

def contribution (L : List (Fin n)) (i : Fin n) (t : ℕ) (s : Pick n) : ℤ :=
  (L.map fun j => cross d i t j (s j)).sum

def Solves (s : Pick n) : Prop :=
  ∀ i, s i < d.p i - 1 ∧ (d.p i : ℤ)^2 ∣
    diagonal d i (s i) + contribution d (List.finRange n) i (s i) s - d.rhs i

def volume (L : List (Fin n)) : ℕ := (L.map fun i => d.p i - 1).prod

def choices : List (Fin n) → List (Pick n)
  | [] => [fun _ => 0]
  | i :: L => (choices L).flatMap fun s =>
      (List.range (d.p i - 1)).map fun t => Function.update s i t

def glue (L : List (Fin n)) (a b : Pick n) : Pick n :=
  fun i => if i ∈ L then a i else b i

variable (g : Split n)

def need (l : Pick n) (i : Fin n) (t : ℕ) : ℤ :=
  (d.rhs i - diagonal d i t - contribution d (g.A ++ g.B) i t l) % (d.p i : ℤ)^2

def supply (c : Pick n) (i : Fin n) (t : ℕ) : ℤ :=
  contribution d g.C i t c % (d.p i : ℤ)^2

def tag (a c : Pick n) : List ℤ :=
  g.A.map fun i => supply d g c i (a i)

def request (l : Pick n) : List ℤ :=
  g.A.map fun i => need d g l i (l i)

def groupByTag (key : Pick n → List ℤ) (xs : List (Pick n)) :
    Std.TreeMap (List ℤ) (List (Pick n)) :=
  xs.foldr (fun c m => m.insert (key c) (c :: m.getD (key c) [])) {}

/- 每个余数对应一个位图。第 j 位表示桶内第 j 条记录。 -/
def postings (accept : Pick n → Bool) (res : Pick n → ℤ)
    (xs : List (Pick n × ℕ)) : Std.TreeMap ℤ ℕ :=
  xs.foldr (fun z m => if accept z.1 then
    m.insert (res z.1) (m.getD (res z.1) 0 ||| 2 ^ z.2) else m) {}

structure RowTable (n : ℕ) where
  i : Fin n
  tables : List (ℕ × Std.TreeMap ℤ ℕ)

def rowIndex (cs : List (Pick n)) (i : Fin n) : RowTable n :=
  ⟨i, (List.range (d.p i - 1)).map fun t =>
    (t, postings (fun c => decide (i ∈ g.C → c i = t))
      (fun c => supply d g c i t) cs.zipIdx)⟩

def rowMask (row : RowTable n) (l : Pick n) : ℕ :=
  row.tables.foldr (fun e mask =>
    if row.i ∈ g.C ∨ l row.i = e.1 then e.2.getD (need d g l row.i e.1) 0 ||| mask
    else mask) 0

structure Bucket (n : ℕ) where
  entries : Array (Pick n)
  rows : List (RowTable n)

def prepare (cs : List (Pick n)) : Bucket n :=
  ⟨cs.toArray, (g.B ++ g.C).map (rowIndex d g cs)⟩

def build (a : Pick n) (cs : List (Pick n)) :
    Std.TreeMap (List ℤ) (Bucket n) :=
  (groupByTag (tag d g a) cs).map fun _ ys => prepare d g ys

def hits (bucket : Bucket n) (l : Pick n) : ℕ :=
  bucket.rows.foldr (fun row mask => rowMask d g row l &&& mask) (2 ^ bucket.entries.size - 1)

def probe (index : Std.TreeMap (List ℤ) (Bucket n)) (l : Pick n) : Option (Pick n) := do
  let bucket ← index[request d g l]?
  let mask := hits d g bucket l
  if mask = 0 then none else
    let c ← bucket.entries[mask.log2]?
    some (glue (g.A ++ g.B) l c)

/- 只执行到首次成功为止，累加实际处理的记录数。 -/
def scan (f : Pick n → ℕ × Option (Pick n)) : List (Pick n) → ℕ × Option (Pick n)
  | [] => (0, none)
  | x :: xs =>
    let r := f x
    if r.2.isSome then r else
      let s := scan f xs
      (r.1 + s.1, s.2)

/- A 和 B 按需生成。每层只展开一个下标的候选，C 才需要整组保存。 -/
def visit (f : Pick n → ℕ × Option (Pick n)) (L : List (Fin n)) :
    ℕ × Option (Pick n) :=
  match L with
  | [] => f (fun _ => 0)
  | i :: is => visit (fun s => scan f
      ((List.range (d.p i - 1)).map fun t => Function.update s i t)) is

def solve : ℕ × Option (Pick n) :=
  let cs := choices d g.C
  visit d (fun a =>
    let index := build d g a cs
    let r := visit d (fun b => (1, probe d g index (glue g.A a b))) g.B
    (cs.length + r.1, r.2)) g.A

theorem main : ∀ (n : ℕ), 0 < n → ∀ (d : Problem n),
    (∀ i, d.p i = Nat.nth Nat.Prime i.val) →
    (6 ≤ n → volume d (blocks n 4 2).C = 48 ∧
      32 * (solve d (blocks n 4 2)).1 ≤ volume d (List.finRange n)) ∧
    ∀ (g : Split n),
    ((∃ s, Solves d s) → ∃ s, (solve d g).2 = some s ∧ Solves d s) ∧
    (solve d g).1 ≤ volume d g.A * (volume d g.B + volume d g.C) ∧
    (3 ≤ volume d g.B → 3 ≤ volume d g.C →
      (solve d g).1 < volume d (List.finRange n)) ∧
    ∀ (a : Pick n) (k : List ℤ) (bucket : Bucket n),
      (build d g a (choices d g.C))[k]? = some bucket →
      bucket.entries.size =
        ((choices d g.C).filter (fun c => decide (tag d g a c = k))).length ∧
      bucket.entries.size ≤ volume d g.C ∧
      (∀ row ∈ bucket.rows, ∀ e ∈ row.tables, ∀ r : ℤ,
        e.2.getD r 0 < 2 ^ bucket.entries.size) ∧
      ∀ l, hits d g bucket l < 2 ^ bucket.entries.size := by sorry

end OMA.S_mo_215773_c2
