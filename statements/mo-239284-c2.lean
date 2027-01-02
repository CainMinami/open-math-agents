-- corrects: mo-239284
import Mathlib

/-!
# 系数同余与数域中素数的分歧

原题 https://mathoverflow.net/questions/239284 询问能否用简单的系数同余条件
判定所有分歧指数都至少为二。这里给出固定模数意义下的否定答案。

允许模数依赖于素数和次数，允许对全部系数的剩余类作任意判定。
这包括任何有限组预先给定的同余条件，因为可取模数的公倍数。
即使只要求判据对首一不可约整系数多项式正确，也不存在这样的判据。
结论包括四次情形，不排除根据输入逐步增加精度的算法。
-/

namespace OMA.S_mo_239284_c2

open Polynomial NumberField

/-- 在整数环中，位于 (p) 上方的每个素理想的分歧指数都至少为二。 -/
def Powerful (p : ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver (Ideal.span {(p : ℤ)}) →
    2 ≤ P.ramificationIdx ℤ

theorem main :
    ∀ p n : ℕ, p.Prime → 3 ≤ n →
      ¬ ∃ (m : ℕ), 0 < m ∧ ∃ test : Polynomial (ZMod m) → Prop,
        ∀ (f : ℤ[X]), f.Monic → Irreducible f → f.natDegree = n →
          ∀ (K : Type) [Field K] [NumberField K] (α : K),
            aeval α f = 0 → Algebra.adjoin ℚ ({α} : Set K) = ⊤ →
            (test (f.map (Int.castRingHom (ZMod m))) ↔ Powerful p K) := by sorry

end OMA.S_mo_239284_c2
