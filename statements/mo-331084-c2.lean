-- corrects: mo-331084
import Mathlib

/-!
# 有限素点的 Frobenius 在无穷处有极限吗？

https://mathoverflow.net/questions/331084

反例取光滑整零维 ℚ-簇 X = Spec ℚ[t]/(t²+1)。判别式为 -4，
故所有奇素数均非分歧。几何基变换后 X 是两个点的无交并，
其零次 étale 上同调按截面直接写成几何点上的 ℚ_ℓ 值函数。
同一组点也给出 Betti 零次上同调的基，故可在此直接比较复共轭。

奇素数 p 处两个根约化后仍互异，算术 Frobenius 将根送到其 p 次幂。
几何 Frobenius 是其逆，在函数上的作用因逆拉回而恰为预合成 p 次幂。
沿通常大小趋于无穷、去掉 ℓ 和分歧素数时，任意 Hausdorff 算子拓扑
都不存在极限，特别不能收敛到复共轭。此处讨论普通极限。
-/

namespace OMA.S_mo_331084_c2

abbrev Points := {z : ℂ // z ^ 2 = -1}

abbrev H0 (ℓ : ℕ) [Fact ℓ.Prime] := Points → ℚ_[ℓ]

def powerPoint (p : ℕ) (hp : Odd p) (z : Points) : Points :=
  ⟨z.val ^ p, by rw [← pow_mul, Nat.mul_comm, pow_mul, z.property, hp.neg_one_pow]⟩

abbrev Operators (ℓ : ℕ) [Fact ℓ.Prime] := Module.End ℚ_[ℓ] (H0 ℓ)

def frobenius (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) (hp : Odd p) : Operators ℓ where
  toFun f z := f (powerPoint p hp z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Good (ℓ : ℕ) := {p : ℕ // p.Prime ∧ Odd p ∧ p ≠ ℓ}

theorem main :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] [TopologicalSpace (Operators ℓ)] [T2Space (Operators ℓ)],
      ¬ ∃ L : Operators ℓ, Filter.Tendsto
        (fun p : Good ℓ => frobenius ℓ p.val p.property.2.1)
        (Filter.comap (fun p : Good ℓ => p.val) Filter.atTop) (nhds L) := by sorry

end OMA.S_mo_331084_c2
