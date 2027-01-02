-- corrects: mo-392310
import Mathlib

/-!
# 稀疏非负约束下的格点奇偶性

来源 https://mathoverflow.net/questions/392310

按原题在整个整数格上计数。普通模二计数要求有一个有限的精确计数，
不为无穷集约定输出位。分别考虑每行至多八个非零项和原文直读的非负项，
并允许独立要求多面体为整数凸包、矩阵全幺模。

对任意输入表示，原题的承诺不足以保证存在多项式时间或 NC¹ 求解器。
同时刻画每个输入的有效输出，以及正维情形中哪些附加承诺能使问题可解。
-/

namespace OMA.S_mo_392310_c2

structure Instance where
  m : ℕ
  n : ℕ
  A : Matrix (Fin m) (Fin n) ℤ
  b : Fin m → ℝ

def region (I : Instance) : Set (Fin I.n → ℝ) :=
  {x | ∀ i, I.b i ≤ ∑ j, (I.A i j : ℝ) * x j}

def lattice (I : Instance) : Set (Fin I.n → ℤ) :=
  {x | (fun j => (x j : ℝ)) ∈ region I}

def integralPolyhedron (I : Instance) : Prop :=
  region I = convexHull ℝ ((fun x j => (x j : ℝ)) '' lattice I)

def inputs (p : Polynomial ℕ) (literal integral tu : Bool) : Set Instance :=
  {I | I.m ≤ p.eval I.n ∧
    (∀ i j, I.A i j = 0 ∨ I.A i j = 1) ∧
    (∀ i, 0 ≤ I.b i) ∧
    (∀ i, (Finset.univ.filter fun j =>
      if literal then 0 ≤ I.A i j else I.A i j ≠ 0).card ≤ 8) ∧
    (integral = true → integralPolyhedron I) ∧
    (tu = true → I.A.IsTotallyUnimodular)}

def blocked (I : Instance) : Prop :=
  ∃ i, (∀ j, I.A i j = 0) ∧ 0 < I.b i

def correct (I : Instance) (bit : Bool) : Prop :=
  ∃ s : Finset (Fin I.n → ℤ), (↑s : Set _) = lattice I ∧ s.card % 2 = bit.toNat

open Turing

/-- 有限状态单带机在输入长度的多项式步内停机，停机时读头下为输出位。
输入用二进制串表示，空白符为 none。只要求在承诺集上正确。 -/
def polyTime (S : Set Instance) (encode : Instance → List Bool) : Prop :=
  ∃ (q : ℕ) (M : TM0.Machine (Option Bool) (Fin (q + 1))) (t : Polynomial ℕ),
    ∀ I ∈ S, ∃ k ≤ t.eval (encode I).length, ∃ c : TM0.Cfg (Option Bool) (Fin (q + 1)),
      (fun s => Option.bind s (TM0.step M))^[k]
        (some (TM0.init ((encode I).map some))) = some c ∧
      TM0.step M c = none ∧ ∃ bit, c.Tape.head = some bit ∧ correct I bit

/-- 扇入二的 NAND 公式。对数深度已蕴含多项式大小，电路也可按输出展开成公式。 -/
inductive Formula (n : ℕ) where
  | const : Bool → Formula n
  | input : Fin n → Formula n
  | nand : Formula n → Formula n → Formula n

def Formula.depth {n : ℕ} : Formula n → ℕ
  | .const _ | .input _ => 0
  | .nand a b => max a.depth b.depth + 1

def Formula.eval {n : ℕ} (w : List Bool) (h : w.length = n) : Formula n → Bool
  | .const v => v
  | .input i => w.get (i.cast h.symm)
  | .nand a b => !(a.eval w h && b.eval w h)

/-- 非一致 NC¹，每个输入长度共用一个公式。 -/
def ncOne (S : Set Instance) (encode : Instance → List Bool) : Prop :=
  ∃ (F : ∀ n, Formula n) (C : ℕ),
    (∀ n, (F n).depth ≤ C * (Nat.log 2 n + 1)) ∧
    ∀ I ∈ S, correct I ((F (encode I).length).eval (encode I) rfl)

theorem main : ∀ (p : Polynomial ℕ) (literal integral tu : Bool)
    (encode : Instance → List Bool),
    let S := inputs p literal integral tu
    (¬ polyTime S encode) ∧ (¬ ncOne S encode) ∧
    (∀ I ∈ S, ∀ bit, correct I bit ↔
      (blocked I ∧ bit = false) ∨ (I.n = 0 ∧ ¬ blocked I ∧ bit = true)) ∧
    (∀ D ⊆ S, (∀ I ∈ D, 0 < I.n) →
      (polyTime D encode ↔ ∀ I ∈ D, blocked I) ∧
      (ncOne D encode ↔ ∀ I ∈ D, blocked I)) := by sorry

end OMA.S_mo_392310_c2
