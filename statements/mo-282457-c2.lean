-- corrects: mo-282457
import Mathlib

/-!
MathOverflow 282457 的两个问题。对每个允许的 p 和 r 给出失败判据，
因此对 p 和 r 取存在量词即刻画所有失败的多项式，也适用于不可约情形。
若代数闭包中至多有一个起点，则引理在任意高次成立。

因 p 不整除首项系数，模 p 后次数不变。将首一化多项式的根在 p 上方
约化，按重数恰得约化多项式的根。因此直接在代数闭包计算原题的
根差乘积。erase 仅删除一次出现，对应排除对角线 i = j。
-/

namespace OMA.S_mo_282457_c2
open Polynomial
noncomputable section

abbrev K (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

variable (f : ℤ[X]) (p : ℕ) [Fact p.Prime] (r : ℤ)

def reduction : (K p)[X] := f.map (Int.castRingHom (K p))

def tildeMod : K p := by
  classical
  let s := (reduction f p).roots
  exact (f.leadingCoeff : K p) ^ (2 * f.natDegree - 2) *
    (s.map fun x => ((s.erase x).map fun y => (r : K p) - (y - x)).prod).prod

def starts (x : K p) : Prop :=
  (reduction f p).IsRoot x ∧ (reduction f p).IsRoot (x + r)

def soluble : Prop :=
  ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ f.eval (n + r)

open Classical in
theorem main :
    ∀ (f : ℤ[X]) (p : ℕ) [Fact p.Prime] (r : ℤ),
    4 ≤ f.natDegree → ¬ (p : ℤ) ∣ 6 * f.leadingCoeff → 0 < r →
    ((tildeMod f p r = 0 ∧ ¬ soluble f p r) ↔
      ((∃ x : K p, starts f p r x ∧
        (x + r : K p) ∈ (reduction f p).roots.erase x) ∧
        ∀ x : K p, starts f p r x → x ^ p ≠ x)) ∧
    (tildeMod f p r = 0 → Set.Subsingleton {x | starts f p r x} → soluble f p r) := by
  sorry

end
end OMA.S_mo_282457_c2
