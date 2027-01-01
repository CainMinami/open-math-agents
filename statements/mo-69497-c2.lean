-- corrects: mo-69497
import Mathlib

/-!
MathOverflow 69497  ·  有限群概形上的积分

用有限维交换 Hopf 代数 A 表示 G = Spec A，余单位 ε 给出单位截面 e。
主理想 (b) 对应结构层中由 b 生成的子层。其零化子定义概形论支撑，
因而零化子等于 ker ε 表示该支撑恰为单位截面，连同其闭子概形结构。
即使 b 在所有点上取值为零，这个描述仍能检测出非零积分。
-/

namespace OMA.S_mo_69497_c2

theorem main : ∀ (k A : Type) [Field k] [CommRing A] [HopfAlgebra k A]
    [FiniteDimensional k A],
    let ε := Bialgebra.counitAlgHom k A
    let e : PrimeSpectrum A := ⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩
    let integral := fun b : A => b ≠ 0 ∧ ∀ a : A, a * b = ε a • b
    (∃ b, integral b) ∧
    ∀ b : A, integral b ↔
      (Ideal.span {b}).annihilator = e.asIdeal ∧
      Module.support A (Ideal.span {b}) = {e} ∧
      (ε b = 0 ↔ b ^ 2 = 0) := by sorry

end OMA.S_mo_69497_c2
