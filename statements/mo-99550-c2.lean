-- corrects: mo-99550
import Mathlib

/-! MathOverflow 99550. 在题中比较 14 和 10 的秩二情形，按张量顺序
先读右格。字母依次为 1, 2, 0, barred 2, barred 1，颜色 true 为短根。
单列高度为一时，配置所需的同列严格有序位置对已不存在。 -/
namespace OMA.S_mo_99550_c2

abbrev Letter := Fin 5
abbrev Word := Letter × Letter

def wt (x : Letter) : ℤ × ℤ :=
  ![(1,0), (0,1), (0,0), (0,-1), (-1,0)] x

def weight (w : Word) := wt w.1 + wt w.2

/-- 向量晶体的各色字符串中，向下、向上剩余的步数。 -/
def phi (i : Bool) (x : Letter) : ℕ :=
  if i then ![0,2,1,0,0] x else ![1,0,0,1,0] x

def eps (i : Bool) (x : Letter) : ℕ :=
  if i then ![0,0,1,2,0] x else ![0,1,0,0,1] x

def lower (i : Bool) (x : Letter) : Option Letter :=
  if phi i x > 0 then some (x+1) else none

def tensorF (i : Bool) (w : Word) : Option Word :=
  if phi i w.1 > eps i w.2 then
    (lower i w.1).map (fun x => (x,w.2))
  else (lower i w.2).map (fun y => (w.1,y))

def Edge (u v : Word) : Prop := ∃ i, tensorF i u = some v

def Highest (v : Word) : Prop := ¬ ∃ u, Edge u v

def component (u : Word) : Set Word := {v | Relation.ReflTransGen Edge u v}

def row (w : Word) : Prop := w.2 ≤ w.1 ∧ w ≠ (2,2)

def dimB2 (p : ℤ × ℤ) : ℚ :=
  let a := (p.1 : ℚ) + 3/2
  let b := (p.2 : ℚ) + 1/2
  ((a^2 - b^2) / ((3/2 : ℚ)^2 - (1/2)^2)) * (a / (3/2)) * (b / (1/2))

theorem main :
    (∀ p q : Fin 1, ¬ p < q) ∧
    (∀ w, Highest w ↔ w = (0,0) ∨ w = (0,1) ∨ w = (0,4)) ∧
    component (0,0) = {w | row w} ∧
    component (0,1) = {w | ¬ row w ∧ w ≠ (0,4)} ∧
    component (0,4) = {(0,4)} ∧
    weight (0,0) = 2 • wt 0 ∧ weight (0,0) = (2,0) ∧
    weight (0,1) = (1,1) ∧
    (component (0,0)).ncard = 14 ∧ (component (0,1)).ncard = 10 ∧
    (∀ w, Highest w → ((component w).ncard : ℚ) = dimB2 (weight w)) := by sorry

end OMA.S_mo_99550_c2
