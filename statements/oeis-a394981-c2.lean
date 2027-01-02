-- corrects: oeis-a394981
import Mathlib

/-!
改编自 Swapnil Thapaliya 的 Four tilings from one: a bijection for OEIS A394981
及其 Lean 源码，https://aixiv.online/abs/2612.11866v1
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
本版合并模块，拆分题面与证明，并调整命名空间与入口。
-/
/-!
https://oeis.org/A394981 的前两项均为 1，故从奇数 3 开始。
高为 m，奇数与偶数情形的宽分别为 2m−1 和 2m+1。
短砖长度为 1 到 m−1，长砖长度为 m+e 到 2m−1+e，偶数情形另有长度 m 的砖。
所有砖面积之和等于矩形面积，故界内互不重叠即保证覆盖。按两轴反射取商。
-/

namespace OMA.S_oeis_a394981_c2
abbrev Flip := Bool × Bool
namespace Grid
variable {m e : ℕ}

def span (m e : ℕ) := 2 * m + 2 * e - 1

structure Rect where
  x : ℕ
  w : ℕ
  top : ℕ
  bot : ℕ

def Rect.Valid (b : Rect) (m e k : ℕ) : Prop :=
  b.x + b.w ≤ span m e ∧
  ((b.w = k ∧ b.top + b.bot + 1 = m) ∨
   (b.w = 1 ∧ b.top + b.bot + k = m))

def Rect.hits (b : Rect) (r : Fin m) := b.top ≤ r.val ∧ b.bot ≤ r.rev.val

def Rect.Clear (m : ℕ) (b c : Rect) : Prop :=
  ∀ r : Fin m, b.hits r → c.hits r → b.x + b.w ≤ c.x ∨ c.x + c.w ≤ b.x

def length (e : ℕ) (i : Fin m) := span m e - (i.val + e)

structure Long (e : ℕ) (f : Fin m → Rect) : Prop where
  valid (i) : (f i).Valid m e (length e i)
  apart (i j) : i ≠ j → Rect.Clear m (f i) (f j)

def Space (e : ℕ) (f : Fin m → Rect) (q : Rect) (k : ℕ) :=
  q.Valid m e k ∧ ∀ i, Rect.Clear m q (f i)

structure Layout (m : ℕ) where
  long : Fin m → Rect
  short : Fin (m-1) → Rect

/-- Ordinary placements by length. The long pieces may have either orientation. -/
structure Legal (e : ℕ) (l : Layout m) : Prop where
  long : Long e l.long
  short (i) : Space e l.long (l.short i) (i.val+1)
  apart (i j) : i ≠ j → Rect.Clear m (l.short i) (l.short j)

structure Last (l : Layout m) (q : Rect) : Prop where
  space : Space 1 l.long q m
  apart (i) : Rect.Clear m (l.short i) q

abbrev OddGrid (m : ℕ) := {l : Layout m // Legal 0 l}
abbrev EvenGrid (m : ℕ) := {p : Layout m × Rect // Legal 1 p.1 ∧ Last p.1 p.2}

def flipRect (m e : ℕ) (p : Flip) (q : Rect) : Rect :=
  ⟨if p.2 then span m e - (q.x + q.w) else q.x, q.w,
   if p.1 then q.bot else q.top, if p.1 then q.top else q.bot⟩

def flipLayout (e : ℕ) (p : Flip) (l : Layout m) : Layout m :=
  ⟨fun i => flipRect m e p (l.long i), fun i => flipRect m e p (l.short i)⟩

def sameOdd (x y : OddGrid m) : Prop :=
  ∃ p, flipLayout 0 p x.val = y.val

def sameEven (x y : EvenGrid m) : Prop :=
  ∃ p, (flipLayout 1 p x.val.1, flipRect m 1 p x.val.2) = y.val

end Grid
open Grid

/-- Count noncongruent tilings. The empty index has value zero by convention. -/
noncomputable def count (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 2 = 1 then
    Nat.card (Quot (@sameOdd ((n+1)/2))) else Nat.card (Quot (@sameEven (n/2)))

theorem main : ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → count (n+1) = 4 * count n := by sorry

end OMA.S_oeis_a394981_c2
