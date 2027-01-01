-- corrects: mo-393670
import Mathlib

/-!
# 无标号点与互不相交的圈
https://mathoverflow.net/questions/393670

采用原图的嵌套拓扑。一个区域内可以并置任意多个点和子圆盘，每个子圆盘内
递归放置同样的图。并置的各部分占据互不相交的小盘，因而每个表达式都可画出。
保留空圈和重复嵌套。球面可跨过任意一个邻接圈更换外部区域。
-/

namespace OMA.S_mo_393670_c2

inductive Diagram where
  | empty
  | dot
  | ring (inside : Diagram)
  | join (a b : Diagram)

open Diagram

inductive Plane : Diagram → Diagram → Prop where
  | refl (a) : Plane a a
  | symm {a b} : Plane a b → Plane b a
  | trans {a b c} : Plane a b → Plane b c → Plane a c
  | unit (a) : Plane (join a empty) a
  | comm (a b) : Plane (join a b) (join b a)
  | assoc (a b c) : Plane (join (join a b) c) (join a (join b c))
  | add {a b c d} : Plane a b → Plane c d → Plane (join a c) (join b d)
  | wrap {a b} : Plane a b → Plane (ring a) (ring b)

inductive Same (sphere : Bool) : Diagram → Diagram → Prop where
  | flat {a b} : Plane a b → Same sphere a b
  | infinity (a b) : sphere = true → Same sphere (join (ring a) b) (join (ring b) a)
  | symm {a b} : Same sphere a b → Same sphere b a
  | trans {a b c} : Same sphere a b → Same sphere b c → Same sphere a c

def size : Diagram → ℕ
  | empty => 0
  | dot => 1
  | ring a => size a + 2
  | join a b => size a + size b

abbrev Region := Multiset (List ℕ)

def pack (xs : List (List ℕ)) : List ℕ :=
  xs.flatMap fun w => w.length :: w

def word (u : Region) := pack (u.sort (· ≤ ·))

def circle (u : Region) : Region := {0 :: word u}

def code : Diagram → Region
  | empty => 0
  | dot => {[]}
  | ring a => circle (code a)
  | join a b => code a + code b

/-- 在 a 内各圈的内侧取根，k 表示当前区域内其余部分。 -/
def below : Diagram → Region → Finset (List ℕ)
  | empty, _ => ∅
  | dot, _ => ∅
  | ring a, k => insert (word (code a + circle k)) (below a (circle k))
  | join a b, k => below a (code b + k) ∪ below b (code a + k)

def canonicalWord (sphere : Bool) (a : Diagram) : List ℕ :=
  if sphere then
    (insert (word (code a)) (below a 0)).min' (Finset.insert_nonempty _ _)
  else word (code a)

/-- 每个点用一个整数，每个圈用两个整数。两种情形下，词都恰好区分等价类。 -/
theorem main : ∀ (sphere : Bool) (a b : Diagram),
    (canonicalWord sphere a).length = size a ∧
    (canonicalWord sphere a = canonicalWord sphere b ↔ Same sphere a b) := by sorry

end OMA.S_mo_393670_c2
