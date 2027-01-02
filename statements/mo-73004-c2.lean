-- corrects: mo-73004
import Mathlib

/-!
原题为 Mathias 的 https://mathoverflow.net/questions/73004 。
二进制串按字典序排列。给定置换生成的群的轨道可以严格小于函数等值类。
先生成轨道代表并计算轨道大小，再合并函数值相同的轨道。
-/
namespace OMA.S_mo_73004_c2

abbrev Word (n : ℕ) := Lex (Fin n → Bool)
abbrev GroupN (n : ℕ) := Subgroup (Equiv.Perm (Fin n))

variable {n : ℕ}

def move (p : Equiv.Perm (Fin n)) (x : Word n) : Word n :=
  toLex (ofLex x ∘ p)

def bits (s : Finset (Fin n)) : Word n :=
  toLex fun i => decide (i ∈ s)

def raiseBit (x : Word n) (i : Fin n) : Word n :=
  toLex fun j => if j = i then true else ofLex x j

noncomputable section
open scoped Classical

def orbit (G : GroupN n) (x : Word n) : Finset (Word n) :=
  G.carrier.toFinset.image fun p => move p x

def canon (G : GroupN n) (x : Word n) : Word n :=
  (orbit G x).min' (by
    refine ⟨move 1 x, Finset.mem_image.mpr ⟨1, ?_, rfl⟩⟩
    exact Set.mem_toFinset.mpr G.one_mem)

def reps (G : GroupN n) : ℕ → Finset (Word n)
  | 0 => {canon G (bits ∅)}
  | k + 1 =>
      let prev := reps G k
      prev ∪ prev.biUnion fun x =>
        Finset.univ.image fun i => canon G (raiseBit x i)

def bucket (G : GroupN n) (f : Word n → ℝ) (a : ℝ) :=
  (reps G n).filter fun x => f x = a

/-- 用群阶与稳定子阶之比计算轨道大小。 -/
def weight (G : GroupN n) (x : Word n) : ℕ :=
  Nat.card G / Nat.card {p : G // move p.val x = x}

def row (G : GroupN n) (f : Word n → ℝ) (a : ℝ) (ha : a ∈ (reps G n).image f) :
    Word n × ℕ :=
  ((bucket G f a).min' (by
    obtain ⟨x, hx, h⟩ := Finset.mem_image.mp ha
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩),
   ∑ x ∈ bucket G f a, weight G x)

def table (G : GroupN n) (f : Word n → ℝ) : Finset (Word n × ℕ) :=
  ((reps G n).image f).attach.image fun a => row G f a.val a.property

/-- canon 是区分轨道的完全不变量，其不动点恰为递归生成的代表。
每轮对每个已有代表尝试 n 个坐标，候选总数至多为轨道数乘以 n²。
该界不计单次规范化的代价。轨道指示函数展开给出任意不变函数的值。
最后的等价式刻画每个等值类的最小代表与大小。 -/
theorem main :
    ∀ (n : ℕ) (P : Set (Equiv.Perm (Fin n))) (f : Word n → ℝ),
    (∀ p ∈ P, ∀ x, f (move p x) = f x) →
    let G := Subgroup.closure P
    (∀ x y, canon G x = canon G y ↔ y ∈ orbit G x) ∧
    (∀ x, canon G x ∈ orbit G x ∧ (∀ y ∈ orbit G x, canon G x ≤ y) ∧
      weight G x = (orbit G x).card) ∧
    (∀ x, x ∈ reps G n ↔ canon G x = x) ∧
    (∑ k ∈ Finset.range n, (reps G k).card * n) ≤ n * ((reps G n).card * n) ∧
    (∀ x, f x = ∑ r ∈ reps G n, if x ∈ orbit G r then f r else 0) ∧
    (∀ x m, (x,m) ∈ table G f ↔
      (∀ y, f y = f x → x ≤ y) ∧ m = (Finset.univ.filter fun y => f y = f x).card) := by
  sorry
end
end OMA.S_mo_73004_c2
