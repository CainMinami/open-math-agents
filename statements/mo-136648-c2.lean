-- corrects: mo-136648
import Mathlib

/-!
# 指定距离分布的树与连通简单图
原题 https://mathoverflow.net/questions/136648

k 是整张图的直径，允许指定根的末几层为空。前两问固定根，第三问
仅要求存在合适的顶点，同构时不标记它。

计数公式使用置换的无序点对轨道。每个轨道对应一个幂等变量。
单项式由变量支集 S 表示，在 m 个变量上求和的值是 2^(m-|S|)。
插入变量、相减和复合实现容斥运算。距离由逐步延长的游走递推，
树用边数筛选。公式只对置换求平均，无须列出图或计算图的自同构群。
-/

namespace OMA.S_mo_136648_c2
noncomputable section

variable {V : Type} {k : ℕ}

def profile (d : Fin k → ℕ) (G : SimpleGraph V) (r : V) : Prop :=
  ∀ i : Fin k, {v | G.dist r v = i.val + 1}.ncard = d i

def valid (d : Fin k → ℕ) (o : V) (rooted : Bool) (cap : Option ℕ)
    (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.diam = k ∧ (rooted = true → G.IsTree) ∧
  (∀ c, cap = some c → ∀ v, (G.neighborSet v).ncard ≤ c) ∧
  ∃ r, (rooted = true → r = o) ∧ profile d G r

def isoRel (d : Fin k → ℕ) (o : V) (b : Bool) (c : Option ℕ)
    (G J : {G // valid d o b c G}) : Prop :=
  ∃ e : G.val ≃g J.val, b = true → e o = o

def classCount (d : Fin k → ℕ) (o : V) (b : Bool) (c : Option ℕ) : ℕ :=
  Nat.card (Quot (isoRel d o b c))

abbrev Op (E : Type) := (Finset E → ℤ) → Finset E → ℤ

variable {E I : Type}

open Classical in
def bit (e : E) : Op E := fun w s => w (insert e s)
open Classical in
def test (P : Prop) : Op E := if P then id else fun _ _ => 0
def neg (a : Op E) : Op E := fun w s => w s - a w s
def both (a b : Op E) : Op E := a ∘ b
def either (a b : Op E) : Op E := neg (both (neg a) (neg b))

def every [Fintype I] (f : I → Op E) : Op E :=
  (Finset.univ : Finset I).toList.foldr (fun i t => both (f i) t) id

def someOf [Fintype I] (f : I → Op E) : Op E := neg (every fun i => neg (f i))

/-- L 是各指示变量的和。在整数点 0,…,m 上用 Lagrange 插值提取 L = n。
先作用分子多项式，再除以常数分母，求值时每一步除法都整除。 -/
def selectCount (L : Op E) (m n : ℕ) : Op E :=
  let js := (Finset.range (m+1)).erase n
  let step := fun (j : ℕ) (t : Op E) (w : Finset E → ℤ) (s : Finset E) =>
    L (t w) s - (j : ℤ) * t w s
  fun w s => js.toList.foldr step id w s / (∏ j ∈ js, ((n : ℤ) - j))

def addOps (s : Finset I) (f : I → Op E) : Op E := fun w t => ∑ i ∈ s, f i w t

open Classical in
def number [Fintype I] (f : I → Op E) (B : ℕ → Prop) : Op E :=
  let m := Fintype.card I
  addOps ((Finset.range (m+1)).filter B) (selectCount (addOps Finset.univ f) m)

variable [Fintype V]

def within (a : V → V → Op E) : ℕ → V → V → Op E
  | 0, u, v => test (u = v)
  | i+1, u, v => either (test (u = v))
      (someOf fun z => both (a u z) (within a i z v))

def shell (a : V → V → Op E) (i : ℕ) (u v : V) : Op E :=
  both (within a (i+1) u v) (neg (within a i u v))

def spanRule (a : V → V → Op E) (k : ℕ) : Op E :=
  both (every fun u => every fun v => within a k u v)
    (either (test (k = 0)) (someOf fun u => someOf fun v => neg (within a (k-1) u v)))

def layers (a : V → V → Op E) (d : Fin k → ℕ) (o : V) (b : Bool) : Op E :=
  someOf fun r => both (test (b = true → r = o))
    (every fun i : Fin k => number (shell a i.val r) (· = d i))

def bounds (a : V → V → Op E) (cap : Option ℕ) : Op E :=
  every fun v => number (a v) (fun n => ∀ c, cap = some c → n ≤ c)

/-- 同一置换循环中的点对共用一个变量，包含对角线，随后排除自环。 -/
abbrev CycleVar (p : Equiv.Perm V) := Quot (fun x y : Sym2 V => Sym2.map p x = y)

def varOf (p : Equiv.Perm V) (e : Sym2 V) : CycleVar p :=
  Quot.mk (fun x y : Sym2 V => Sym2.map p x = y) e

def rules (p : Equiv.Perm V) (d : Fin k → ℕ) (o : V) (b : Bool)
    (cap : Option ℕ) : Op (CycleVar p) :=
  let x := fun e => bit (varOf p e)
  let a := fun u v => both (x s(u, v)) (test (u ≠ v))
  both (every fun v => neg (x s(v, v))) <|
  both (spanRule a k) <|
  both (either (test (b ≠ true)) (number x (fun n => n + 1 = Nat.card V))) <|
  both (bounds a cap) (layers a d o b)

def moment [Finite E] (s : Finset E) : ℤ := 2 ^ (Nat.card E - s.card)

def perms (o : V) (b : Bool) : Subgroup (Equiv.Perm V) :=
  if b then MulAction.stabilizer (Equiv.Perm V) o else ⊤

open Classical in
def formula (d : Fin k → ℕ) (o : V) (b : Bool) (c : Option ℕ) : ℕ :=
  (∑ p : perms o b, rules p.val d o b c moment ∅).toNat / Nat.card (perms o b)

theorem main : ∀ (k : ℕ) (d : Fin k → ℕ) (c : ℕ),
    let o : Fin ((∑ i, d i) + 1) := 0
    classCount d o true none = formula d o true none ∧
    classCount d o true (some c) = formula d o true (some c) ∧
    classCount d o false none = formula d o false none := by
  sorry

end
end OMA.S_mo_136648_c2
