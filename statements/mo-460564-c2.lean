-- corrects: mo-460564
import Mathlib

/-!
# 无限变量的经典代数几何

原题 https://mathoverflow.net/questions/460564 征集定理推广、文献和应用。
这里回答其中有关无限方程组的部分。文献见 S. Lang,
*Hilbert's Nullstellensatz in infinite-dimensional space* (1952),
https://doi.org/10.1090/S0002-9939-1952-0047019-0 。

无限维仿射空间的原点是所有坐标同时为零的解集，任何有限方程组都无法定义它。
对代数闭域 K，下面分别给出强零点定理、从有限子系统可解推得整体可解的充要条件。
最后将此用于非空仿射代数集组成的可数逆系统。第 n 个过渡映射由坐标多项式
F n 给出，从第 n+1 层映到第 n 层，无须满射。结论是存在一列相容的 K 点。
-/

namespace OMA.S_mo_460564_c2

open Cardinal MvPolynomial

theorem main : ∀ (K σ : Type) [Field K] [IsAlgClosed K] [Infinite σ],
    (∀ T : Finset (MvPolynomial σ K),
      zeroLocus K (Ideal.span (T : Set (MvPolynomial σ K))) ≠ {0}) ∧
    ((∀ I : Ideal (MvPolynomial σ K),
      vanishingIdeal K (zeroLocus K I) = I.radical) ↔ #σ < #K) ∧
    ((∀ (ι : Type) (P : ι → MvPolynomial σ K),
      (∀ t : Finset ι, ∃ x : σ → K, ∀ i ∈ t, aeval x (P i) = 0) →
      ∃ x : σ → K, ∀ i, aeval x (P i) = 0) ↔ #σ < #K) ∧
    (#σ < #K → ∀ (I : ℕ → Ideal (MvPolynomial σ K)) (F : ℕ → σ → MvPolynomial σ K),
      (∀ n, (zeroLocus K (I n)).Nonempty) →
      (∀ n, ∀ y ∈ zeroLocus K (I (n + 1)),
        (fun i => aeval y (F n i)) ∈ zeroLocus K (I n)) →
      ∃ x : ℕ → σ → K, ∀ n, x n ∈ zeroLocus K (I n) ∧
        ∀ i, x n i = aeval (x (n + 1)) (F n i)) := by sorry

end OMA.S_mo_460564_c2
