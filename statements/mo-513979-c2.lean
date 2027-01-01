-- corrects: mo-513979
import Mathlib

/-! 有序加权 Max-3SAT。按输入顺序对不满足的子句做通常的序数加法。
用互相矛盾的两个单位子句设定任意阈值，随后逐个复制 3SAT 子句并附加固定权重。
所有搜索运算都在可计算的 Cantor 标准形上进行。
https://mathoverflow.net/questions/513979
-/
namespace OMA.S_mo_513979_c2
open Ordinal

abbrev Assignment (n : ℕ) := Fin n → Bool
abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Lit n × Lit n × Lit n
abbrev Instance (n : ℕ) := List (Clause n × NONote)

variable {n : ℕ}

def holds (x : Assignment n) (c : Clause n) : Bool :=
  (x c.1.1 == c.1.2) || (x c.2.1.1 == c.2.1.2) || (x c.2.2.1 == c.2.2.2)

def loss (x : Assignment n) : Instance n → NONote
  | [] => 0
  | (c, w) :: cs => if holds x c then loss x cs else w + loss x cs

def unitClause (b : Bool) : Clause (n+1) := ((0,b), (0,b), (0,b))

def omegaCode : NONote := NONote.mk (ONote.oadd 1 1 0)

def penalty := NONote.opow omegaCode omegaCode

def encode (a : NONote) (f : List (Clause (n+1))) : Instance (n+1) :=
  (unitClause true, a) :: (unitClause false, a) :: f.map (fun c => (c, penalty))

def flipAt (x : Assignment n) (i : Fin n) : Assignment n :=
  Function.update x i (!x i)

def step (p : Instance n) (x : Assignment n) : Assignment n :=
  match (List.finRange n).find? (fun i => decide (loss (flipAt x i) p < loss x p)) with
  | some i => flipAt x i
  | none => x

def descend (p : Instance n) (x : Assignment n) : Assignment n :=
  if _h : loss (step p x) p < loss x p then descend p (step p x) else x
termination_by loss x p
decreasing_by exact _h

theorem main :
    ω ^ (ω : Ordinal.{0}) < ε₀ ∧ NONote.repr penalty = ω ^ (ω : Ordinal.{0}) ∧
    (∀ n (p : Instance n) (x : Assignment n), NONote.repr (loss x p) < ε₀) ∧
    (∀ a : Ordinal.{0}, a < ε₀ → ∃ p : Instance 1,
      ∀ x : Assignment 1, NONote.repr (loss x p) = a) ∧
    (∀ n (a : NONote) (f : List (Clause (n+1))),
      (encode a f).length = f.length + 2 ∧
      ((∃ x : Assignment (n+1), ∀ c ∈ f, holds x c = true) ↔
       ∃ x : Assignment (n+1), loss x (encode a f) ≤ a) ∧
      (∀ x : Assignment (n+1), NONote.repr (loss x (encode a f)) =
        NONote.repr a + ω ^ (ω : Ordinal.{0}) * ((f.filter (fun c => !holds x c)).length : Ordinal))) ∧
    (∃ p : Instance 1,
      penalty ≤ loss (fun _ => false) p ∧
      loss (fun _ => false) p < loss (fun _ => true) p ∧
      loss (fun _ => true) p.reverse < loss (fun _ => false) p.reverse) ∧
    (∀ n (p : Instance n) (x : Assignment n),
      loss (descend p x) p ≤ loss x p ∧
      ∀ i, loss (descend p x) p ≤ loss (flipAt (descend p x) i) p) := by sorry

end OMA.S_mo_513979_c2
