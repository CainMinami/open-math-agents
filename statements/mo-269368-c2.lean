-- corrects: mo-269368
import Mathlib

/-!
# 模素数指数映射的不动点
https://mathoverflow.net/questions/269368

固定 p 和 a 后，分解一次 profile 即可同时得到所有生成元的解数。
每个生成元 g 对应线性因子 X - C g 的重数，未出现的因子对应零解。
取 a = 0 即为原题的两个问题。另给出与生成元无关的平方根量级上界。
-/

namespace OMA.S_mo_269368_c2
open Polynomial

def fixCount (p : ℕ) (a g : ZMod p) : ℕ :=
  ((Finset.Icc 2 (p - 2)).filter fun (x : ℕ) => (x : ZMod p) = a + g ^ x).card

noncomputable def profile (p : ℕ) (a : ZMod p) : (ZMod p)[X] :=
  ∏ x ∈ Finset.Icc 2 (p - 2), (X ^ x - C ((x : ZMod p) - a))

theorem main : ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ a : ZMod p,
    ∀ g : ZMod p, IsPrimitiveRoot g (p - 1) →
      fixCount p a g = (profile p a).rootMultiplicity g ∧
      fixCount p a g * (fixCount p a g - 1) ≤ 2 * p := by sorry

end OMA.S_mo_269368_c2
