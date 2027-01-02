-- corrects: oeis-a018925
import Mathlib

/-!
# OEIS A018925 的极大全迷向子空间计数

https://oeis.org/A018925 的标题写作 unitary，但其所引 Bachoc 与 Nebe 的论文
*Classification of two genera of 32-dimensional lattices of rank 8 over the Hurwitz order*
（1997，命题 2.4 及第 154 页的表）将 5、85、5525、1419925 列在 c₂ 行。
该行统计 GF(4) 上偶数维辛空间的极大全迷向子空间。Hermitian 空间对应 c₁ 行，
在二维时只有 3 个。这里按 c₂ 的定义和 A018925 的数值陈述 Kotesovec 的猜想。

用任意非退化交替双线性型表示辛空间。L ≤ Lᗮ 表示型在 L × L 上恒为零，
Maximal 表示按子空间包含关系取极大元。
-/

namespace OMA.S_oeis_a018925_c2

/-- 在给定形式下，直接计数按包含关系极大的全迷向子空间。 -/
noncomputable def a {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) : ℕ :=
  Nat.card {L : Submodule K V // Maximal (fun W => W ≤ B.orthogonal W) L}

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∀ (K : Type) [Field K] [Finite K], Nat.card K = 4 →
    ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V = 2 * n →
    ∀ B : LinearMap.BilinForm K V, B.IsAlt → B.Nondegenerate →
    a B = ∏ k ∈ Finset.Icc 1 n, (4 ^ k + 1) := by sorry

end OMA.S_oeis_a018925_c2
