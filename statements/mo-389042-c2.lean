-- corrects: mo-389042
import Mathlib

/-!
# CM 域的单位上同调与 Hilbert 90

原题 https://mathoverflow.net/questions/389042 提问如何推广分圆域的计算。
取任意 CM 数域 L 及其最大实子域，包含奇素数阶分圆域的情形。
共轭生成二阶 Galois 群。用生成元处的值表示一阶余循环，先证明
范数核恰为单位根群，再以此群模去单位余边界来计算 H¹。
零次 Tate 群按定义为不动单位群模范数像。两个阶数都由 Hasse 单位指数控制。

最后两项给出 Hilbert 90 的解释。每个余循环在域乘法群中都是余边界，
两个生成元给出同一单位上同调类当且仅当它们相差一个单位与一个实因子。
因此 H¹ 分类的是共轭不变的主分式理想模实子域主分式理想的扩张。
-/

namespace OMA.S_mo_389042_c2
open NumberField NumberField.IsCMField NumberField.Units
noncomputable section
variable (L : Type) [Field L] [NumberField L] [IsCMField L]

def unitNorm : (𝓞 L)ˣ →* realUnits L where
  toFun u := ⟨u * unitsComplexConj L u, by
    apply (unitsComplexConj_eq_self_iff L _).mp
    rw [map_mul, mul_comm]
    congr 1
    apply NumberField.Units.coe_injective
    change complexConj L (complexConj L (u : L)) = _
    exact complexConj_apply_apply L _⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp [mul_mul_mul_comm])

abbrev unitH1 := torsion L ⧸ (unitsMulComplexConjInv L).range
abbrev tateH0 := realUnits L ⧸ (unitNorm L).range

def represents (x : Lˣ) (z : torsion L) : Prop :=
  (x : L) / complexConj L (x : L) = (z.val : L)

theorem main : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L],
    (unitNorm L).ker = torsion L ∧
    indexRealUnits L * Nat.card (unitH1 L) = 2 ∧
    indexRealUnits L * Nat.card (tateH0 L) = 2 ^ (rank (maximalRealSubfield L) + 1) ∧
    (∀ z : torsion L, ∃ x : Lˣ, represents L x z) ∧
    ∀ (x y : Lˣ) (z w : torsion L), represents L x z → represents L y w →
      ((QuotientGroup.mk z : unitH1 L) = QuotientGroup.mk w ↔
        ∃ (u : (𝓞 L)ˣ) (a : Lˣ), complexConj L (a : L) = (a : L) ∧
          (y : L) = (x : L) * (u : L) * (a : L)) := by sorry

end
end OMA.S_mo_389042_c2
