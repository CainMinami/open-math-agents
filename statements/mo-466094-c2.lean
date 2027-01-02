-- corrects: mo-466094
import Mathlib

namespace OMA.S_mo_466094_c2
open Polynomial
noncomputable section

/-! H_{2d+1}(ℤ/n) 的球面增长。按从右到左的顺序记录步，
水平路径只需保留终点和每个轴上访问过的坐标集合。
竖直贡献取这些集合给出的带符号向量的重复和集，无须枚举交错顺序。
源题 https://mathoverflow.net/questions/466094 -/

variable {n d : ℕ}
abbrev V (n d : ℕ) := Fin d → ZMod n
abbrev H (n d : ℕ) := V n d × V n d × ZMod n
abbrev Axis (d : ℕ) := Fin d × Bool
def signZ (n : ℕ) (b : Bool) : ZMod n := if b then 1 else -1
def unitV (n : ℕ) (a : Axis d) : V n d :=
  Pi.single a.1 (signZ n a.2)

/-- 标准生成元及其逆元右乘。 -/
def step (a : Axis d) (vertical : Bool) (g : H n d) : H n d :=
  if vertical then
    (g.1, g.2.1 + unitV n a, g.2.2 + g.1 a.1 * signZ n a.2)
  else (g.1 + unitV n a, g.2)

inductive Ball (n d : ℕ) : ℕ → H n d → Prop
  | origin (k) : Ball n d k 0
  | move {k g} (a : Axis d) (b : Bool) : Ball n d k g →
      Ball n d (k+1) (step a b g)

def sphere (n d k : ℕ) : Set (H n d) :=
  {g | Ball n d k g ∧ ¬ ∃ j < k, Ball n d j g}

def endpoint (n : ℕ) (w : List (Axis d)) : V n d := (w.map (unitV n)).sum

def visits (n : ℕ) (w : List (Axis d)) (i : Fin d) : Finset (ZMod n) :=
  (w.tails.map fun u => endpoint n u i).toFinset

def atoms (n : ℕ) (w : List (Axis d)) : Set (V n d × ZMod n) :=
  {p | ∃ a : Axis d, ∃ t ∈ visits n w a.1, p = (unitV n a, t * signZ n a.2)}

/-- 水平步数为 r 时，剩余预算用于竖直贡献的和集。 -/
def region (n d k : ℕ) : Set (H n d) :=
  {g | ∃ w : List (Axis d), ∃ l : List (V n d × ZMod n),
    w.length + l.length ≤ k ∧ (∀ p ∈ l, p ∈ atoms n w) ∧
    g = (endpoint n w, l.sum)}

def volume (n d k : ℕ) := (region n d k).ncard

def growth (n d : ℕ) [NeZero n] : ℕ[X] :=
  ∑ r ∈ Finset.range (Fintype.card (H n d)),
    C (volume n d r - (if r = 0 then 0 else volume n d (r-1))) * X ^ r

theorem main : ∀ (n d : ℕ) [NeZero n], 0 < d → ∀ k : ℕ,
    (sphere n d k).ncard = (growth n d).coeff k := by sorry

end
end OMA.S_mo_466094_c2
